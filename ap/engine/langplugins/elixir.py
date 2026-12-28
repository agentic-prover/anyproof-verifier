"""Elixir, tested against its contract (no proof method here).

Tested are `def` functions of a top-level `defmodule` that have a `@spec`:

    # requires: n >= 0
    # ensures: result >= 1
    @spec fact(non_neg_integer()) :: pos_integer()
    def fact(0), do: 1
    def fact(n), do: n * fact(n - 1)

The run, the exact evaluation of the clauses in Python, the parameter names, the declared result
type, the limits and the list of calls that may be made are those of `erlang.py`; read its
description first. What is particular to Elixir:

- `String.t()` and `binary()` are strings, passed as UTF-8. In a clause `len(s)` and `s[k]` count
  code points (`String.length` counts graphemes, `byte_size` bytes; on the generated inputs, which
  are ASCII, the three agree). `charlist()` is a list of code points, read as a string.
- If the file has several top-level modules, a function is reported as `Module.name`. Two public
  functions with one name and different numbers of parameters are reported as `name/1`, `name/2`.
- The body of a module runs while it is compiled, so the syntax tree is examined before anything
  is compiled (`tree` in RUNNER), and the compiled code again before the function is called.
  `use`, `quote`, `defmacro`, `defguard`, `defimpl`, `defprotocol`, `defdelegate`, `apply`, `reraise`, code outside
  a module, and calls to a module known only when they run are refused. `IO.puts`, `IO.write`
  and `IO.inspect` write nothing. A definition with a default argument is not tested.
- `raise` in the file is the function declining the input, whichever exception it names, as are
  `throw` and `exit`. The rule: the top frame of the stack trace is in the file and the reason is
  an exception struct, which only `raise` makes there; the runtime raises plain terms
  (`FunctionClauseError`, `MatchError`, `KeyError` of `map.key`, `ArithmeticError`, ...), and those are
  failures, as is every exception raised inside a library module (`Enum.EmptyError`,
  `ArgumentError` of `String.to_integer`).
"""
import os
import re
import subprocess

from .erlang import Beam, between, blank, closing, contract_line, split_top
from .. import procs

NAME = r"[a-z_]\w*[?!]?"
TOKEN = re.compile(r"(?<![\w:.@&])(do|fn|end|defmodule|defp|def)\b(?![?!:\w])|(@spec)\b")
CLOSER = {"(": ")", "[": "]", "{": "}", "<": ">"}


def literal_end(text, at, close, escapes):
    """The index after a literal whose content starts at `at` and ends with `close`."""
    while at < len(text):
        if text.startswith(close, at):
            return at + len(close)
        if escapes and text[at] == "\\":
            at += 2
        elif escapes and text.startswith("#{", at):
            at, depth = at + 2, 1
            while at < len(text) and depth:
                end = skip(text, at)
                if end:
                    at = end
                    continue
                depth += {"{": 1, "}": -1}.get(text[at], 0)
                at += 1
        else:
            at += 1
    return len(text)


def skip(text, at):
    """The index after the comment, string, sigil or character that starts at `at`, or None."""
    c = text[at]
    if c == "#":
        end = text.find("\n", at)
        return len(text) if end < 0 else end
    if c in "\"'":
        close = c * 3 if text.startswith(c * 3, at) else c
        return literal_end(text, at + len(close), close, True)
    if c == "?" and at + 1 < len(text) and not re.match(r"[\w)\]]", text[at - 1:at] or " ") and not text[at + 1].isspace():
        return min(len(text), at + (3 if text[at + 1] == "\\" else 2))
    if c == "~":
        m = re.compile(r"~([a-z]|[A-Z][A-Z0-9]*)(\"\"\"|'''|[\"'/|(\[{<])").match(text, at)
        if m:
            return literal_end(text, m.end(), CLOSER.get(m.group(2), m.group(2)), m.group(1).islower())
    return None


def mask(text):
    """The text with comments and the content of literals made blank, same length."""
    out, at = [], 0
    while at < len(text):
        end = skip(text, at)
        if end is None:
            out.append(text[at])
            at += 1
            continue
        s = text[at:end]
        out.append(blank(s) if s[0] == "#" else "0" + blank(s[1:]))
        at = end
    return "".join(out)


class Elixir(Beam):
    name = "elixir"
    suffixes = (".ex", ".exs")
    needs = ("erl", "elixir")
    refuse = (
        r"\b(?:File|System|Process|Agent|Task|GenServer|Supervisor|DynamicSupervisor|Registry|Node|Port|Path|Code|Module|"
        r"Application|Logger|DateTime|NaiveDateTime|Date|Time|Mix|Config|Macro|StringIO|ExUnit)\.(?=[a-z{])\w*",
        r"\bIO\.(?!puts\b|write\b|inspect\b)[a-z]\w*", r"(?<![\w:]):(?:os|file|rand|random|crypto|ets|dets|gen_tcp|gen_udp|inet|ssl|"
        r"httpc|timer|persistent_term|counters|atomics|code|init|rpc|erl_eval)\.\w+",
        r"\bEnum\.(?:random|shuffle|take_random)\b", r"\b(?:spawn|spawn_link|spawn_monitor)\s*\(", r"\breceive\s+do\b",
    )

    # --- reading the source ------------------------------------------------------------
    @staticmethod
    def variable(pattern):
        sides = [x.strip() for x in split_top(pattern, "=")]
        names = [x for x in sides if re.match(r"^[a-z]\w*$", x)]
        return names[0] if len(names) == 1 else None

    def functions(self, text):
        code = mask(text)
        stack, waiting, top = [], None, []
        specs, twice, order, found = {}, set(), [], {}
        for m in TOKEN.finditer(code):
            word, at = m.group(1) or m.group(2), m.start()
            inside = bool(stack) and all(stack)         # directly in a module
            if word == "defmodule":
                d = re.compile(r"defmodule\s*\(?\s*([A-Z][\w.]*)\s*\)?\s+do\b").match(code, at)
                waiting = d.group(1) if d and (inside or not stack) else None
            elif word == "do":
                stack.append(waiting)
                if waiting and len(stack) == 1:
                    top.append(waiting)
                waiting = None
            elif word == "fn":
                stack.append(None)
            elif word == "end":
                if stack:
                    stack.pop()
            elif inside and word == "@spec":
                s = self.specification(code, m.end())
                if s:
                    key = (".".join(stack), s["name"], len(s["types"]))
                    if key in specs:
                        twice.add(key)
                    specs[key] = dict(s, at=at)
            elif inside and word in ("def", "defp"):
                h = re.compile(r"\s+(%s)(\()?" % NAME).match(code, m.end())
                if not h or h.group(1) == "unquote":
                    continue
                heads, why = [], None
                if h.group(2):
                    end = closing(code, h.end() - 1)
                    if end is None:
                        continue
                    listed = code[h.end():end]
                    heads = [p.strip() for p in split_top(listed, ",")] if listed.strip() else []
                    if any(len(split_top(p, "\\\\")) > 1 for p in heads):
                        why = "a default argument"
                elif not re.match(r"[ \t]*(?:,\s*do:|do\b|when\b|\n|$)", code[h.end():]):
                    why = "a definition without parentheses around its parameters"
                key = (".".join(stack), h.group(1), len(heads))
                if key not in found:
                    order.append(key)
                    found[key] = {"at": at, "heads": [], "why": None, "public": word == "def", "nested": len(stack) > 1}
                found[key]["heads"].append([self.variable(p) for p in heads])
                found[key]["why"] = found[key]["why"] or why
        count = {}
        for module, name, arity in order:
            count.setdefault((module, name), []).append(arity)
        out = []
        for key in order:
            module, name, arity = key
            f, spec = found[key], specs.get(key)
            shown = name
            same = [found[(module, name, n)]["public"] for n in count[(module, name)]]
            if len(same) > 1 and not (f["public"] and sum(same) == 1):
                shown = "%s/%d" % (name, arity)
            if len(top) > 1 or f["nested"]:
                shown = "%s.%s" % (module, shown)
            starts = line = text.count("\n", 0, f["at"]) + 1
            why = f["why"]
            if spec and "\n" in code[spec["at"]:spec["end"]].strip() and spec["at"] < f["at"] and between(text, spec["end"], f["at"]):
                line = contract_line(text, spec["at"], spec["end"], f["at"])
                if line is None:
                    line, why = starts, "contract lines stand both above and below the @spec; put them in one place"
            if f["nested"]:
                why = "the function is in a module inside another module"
            elif not f["public"]:
                why = "the function is private (defp)"
            elif not why and not spec:
                why = "the function has no type specification (write `@spec %s(%s) :: integer()` directly above it)" % (
                    name, ", ".join(["integer()"] * arity))
            elif not why and (key in twice or spec["why"]):
                why = spec["why"] or "the function has two specifications"
            elif not why and re.search(r"\balias\b[^\n]*\bString\b", code) and "String" in " ".join(spec["types"] + [spec["ret"]]):
                why = "the file gives the name String to another module"
            params = [("its parameters: " + why, None)] if why else self.typed(
                self.names(f["heads"], spec["names"], arity), spec["types"])
            out.append({"name": shown, "line": line, "params": params, "ret": spec["ret"] if spec else None,
                        "function": name, "starts": starts, "module": module})
        return out

    @staticmethod
    def specification(code, at):
        """The text after `@spec`, read: {"name", "types", "names", "ret", "why", "end"}."""
        m = re.compile(r"\s*\(?\s*(%s)\s*(\()?" % NAME).match(code, at)
        if not m:
            return None
        inner, end = "", m.end() - 1
        if m.group(2):
            end = closing(code, m.end() - 1)
            if end is None:
                return None
            inner = code[m.end():end]
        stop = end + 1
        while True:                 # to the end of the line, and on while the type is not complete
            stop = code.find("\n", stop)
            stop = len(code) if stop < 0 else stop
            row = code[end + 1:stop]
            if stop == len(code) or not (re.search(r"(?:::|\||,|->|\bwhen)\s*$", row) or not row.strip()
                                         or sum(row.count(c) for c in "([{") > sum(row.count(c) for c in ")]}")
                                         or re.match(r"\s*(?:\||::|when\b)", code[stop:])):
                break
            stop += 1
        sep = re.match(r"\s*::", row)
        why = None if sep else "the specification could not be read"
        if re.search(r"\bwhen\b", row):
            why = "the specification has type variables"
        types = [" ".join(p.split()) for p in split_top(inner, ",")] if inner.strip() else []
        names = [(re.match(r"([a-z]\w*)\s*::", t) or [None, None])[1] for t in types]
        return {"name": m.group(1), "types": types, "names": names, "ret": " ".join(row[sep.end():].split()) if sep else "",
                "why": why, "end": stop}

    def libraries(self):
        """The folder of Elixir's own compiled modules."""
        from ..backends import find_tool
        tool = find_tool("elixir") or "elixir"
        beams = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(tool))), "lib", "elixir", "ebin")
        if not os.path.isdir(beams):
            try:
                beams = procs.call([tool, "-e", "IO.write(:code.lib_dir(:elixir))"], capture_output=True, text=True,
                                       timeout=30, stdin=subprocess.DEVNULL).stdout.strip() + "/ebin"
            except (OSError, subprocess.TimeoutExpired):
                pass
        return [beams]


LANGUAGE = Elixir()
