"""C++: testing for what the traced method (the part of C++ that is also C) leaves open.

The harness is built with the address and undefined-behaviour sanitizers, and each case runs in
its own child process: a case that dies (out-of-bounds access, signed overflow, a failed
assertion) is a failure of the function on that input, and the other cases still run."""
import json
import os
import re
import shutil

from ..langtest import Language, Unreadable

ALLOWED = ("vector", "string", "algorithm", "numeric", "cstdint", "cstdlib", "cmath", "climits", "utility", "array",
           "stdexcept", "cassert", "cstddef", "limits", "map", "set", "unordered_map", "unordered_set", "optional",
           "functional", "iterator", "tuple", "string_view", "cctype", "cstring", "stdint.h", "stdlib.h", "limits.h",
           "stdbool.h", "stddef.h", "string.h", "assert.h", "math.h", "ctype.h")


class Cpp(Language):
    name = "cpp"
    proof_elsewhere = True
    suffixes = (".cpp", ".cc", ".cxx")
    needs = ("clang++",)
    file = "unit.cpp"
    refuse = (r"#\s*include\s*[<\"](?!(?:%s)[>\"])[^>\"]*[>\"]" % "|".join(re.escape(a) for a in ALLOWED),
              r"\bmain\s*\(", r"\bsystem\s*\(", r"\bfopen\b", r"\bstd::cin\b", r"\brand\s*\(", r"\bgetenv\b",
              r"\bfork\s*\(", r"\bexec[lv]p?\s*\(", r"\bpopen\b", r"\bsocket\s*\(", r"\b__asm\b", r"\basm\s*\(",
              r"\btime\s*\(", r"\bextern\b")
    SIGNATURE = re.compile(r"^(?!\s)(?:static\s+|inline\s+|constexpr\s+)*([A-Za-z_][\w:<>, ]*?[\w>&*])\s+"
                           r"([A-Za-z_]\w*)\s*\(([^()]*)\)\s*(?:noexcept\s*)?\{", re.M)
    SCALAR = {"int": "int", "long": "int", "long long": "int", "int32_t": "int", "int64_t": "int",
              "std::int32_t": "int", "std::int64_t": "int", "bool": "bool", "double": "float",
              "std::string": "str", "string": "str"}
    WIDE = ("long", "long long", "int64_t", "std::int64_t")

    def functions(self, text):
        out = []
        for m in self.SIGNATURE.finditer(text):
            before = text[:m.start()].rstrip().split("\n")[-1] if text[:m.start()].strip() else ""
            generic = before.lstrip().startswith("template") or m.group(1).lstrip().startswith("template")
            params = []
            for part in [p.strip() for p in self.split(m.group(3)) if p.strip() and p.strip() != "void"]:
                pm = re.match(r"^(.*?)([A-Za-z_]\w*)$", part)
                if not pm or "=" in part or generic:
                    params.append((part.split()[-1].strip("&*") if part.split() else part, None))
                else:
                    params.append((pm.group(2), pm.group(1).strip()))
            out.append({"name": m.group(2), "line": text.count("\n", 0, m.start()) + 1, "params": params,
                        "ret": m.group(1).strip()})
        return out

    @staticmethod
    def split(text):
        parts, depth, cur = [], 0, ""
        for ch in text:
            depth += ch == "<"
            depth -= ch == ">"
            if ch == "," and depth == 0:
                parts.append(cur)
                cur = ""
            else:
                cur += ch
        return parts + [cur]

    @staticmethod
    def bare(t):
        t = re.sub(r"\bconst\b", "", t).replace("&", "").strip()
        return re.sub(r"\s+", " ", t)

    def kind(self, t):
        if "*" in t or "&&" in t:
            return None
        b = self.bare(t)
        if b in self.SCALAR:
            return self.SCALAR[b]
        m = re.match(r"^(?:std::)?vector<\s*(.+?)\s*>$", b)
        if m:
            inner = self.kind(m.group(1))
            return "list:" + inner if inner and inner != "bool" else None      # vector<bool> is not a container of bool
        return None

    def ctype(self, t):
        return self.bare(t)

    # --- clauses: integers are widened, so arithmetic in a clause cannot overflow where the code's did not
    def literal(self, v, kind):
        if kind == "int":
            return "%dLL" % v if v >= 0 else "(%dLL)" % v
        if kind == "str":
            return "std::string(%s)" % json.dumps(v)
        if kind == "float":
            return repr(float(v)) if v >= 0 else "(%r)" % float(v)
        return Language.literal(self, v, kind)

    def value(self, v, kind, ctype):
        """A literal of exactly the declared type, for the case table."""
        if kind == "int":
            return "(%s)%s" % (ctype, "(%dLL)" % v)
        if kind.startswith("list:"):
            inner = re.match(r"^(?:std::)?vector<\s*(.+?)\s*>$", ctype).group(1)
            return "%s{%s}" % (ctype, ", ".join(self.value(x, kind[5:], self.bare(inner)) for x in v))
        return self.literal(v, kind)

    def expr(self, n, params, bound=(), old=False):
        import ast
        text = Language.expr(self, n, params, bound, old)
        if isinstance(n, ast.Name) and n.id not in bound:
            return "ap_v(%s)" % text
        return text

    def length(self, x):
        return "((long long)(%s).size())" % x

    def index(self, x, i):
        return "ap_at(%s, %s)" % (x, i)

    def forall(self, var, lo, hi, body, every=True):
        return "ap_%s(%s, %s, [&](long long %s) { return (bool)(%s); })" % ("all" if every else "any", lo, hi, var, body)

    def each(self, var, xs, body, every=True):
        return "ap_each(%s, %s, [&](const auto& ap_e) { auto %s = ap_v(ap_e); return (bool)(%s); })" % (
            "true" if every else "false", xs, var, body)

    def call(self, f, args):
        return "ap_%s(%s)" % (f, ", ".join("(long long)(%s)" % a for a in args))

    PRELUDE = r"""
#include <cstdio>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>
#include <unistd.h>
#include <sys/wait.h>
struct ap_noclause {};
template <class T> auto ap_v(const T& x) {
    if constexpr (std::is_integral_v<T> && !std::is_same_v<T, bool>) return (long long)x; else return x; }
template <class C> auto ap_at(const C& c, long long i) {
    if (i < 0 || i >= (long long)c.size()) throw ap_noclause();
    return ap_v(c[(size_t)i]); }
template <class F> bool ap_all(long long lo, long long hi, F f) { for (long long k = lo; k < hi; k++) if (!f(k)) return false; return true; }
template <class F> bool ap_any(long long lo, long long hi, F f) { for (long long k = lo; k < hi; k++) if (f(k)) return true; return false; }
template <class C, class F> bool ap_each(bool every, const C& c, F f) {
    for (const auto& e : c) { if (f(e) != every) return !every; } return every; }
static long long ap_abs(long long a) { return a < 0 ? -a : a; }
static long long ap_min(long long a, long long b) { return a < b ? a : b; }
static long long ap_max(long long a, long long b) { return a > b ? a : b; }
static long long ap_tdiv(long long a, long long b) { if (b == 0) throw ap_noclause(); return a / b; }
static long long ap_rem(long long a, long long b) { if (b == 0) throw ap_noclause(); return a % b; }
static long long ap_fdiv(long long a, long long b) { if (b == 0) throw ap_noclause(); long long q = a / b; return (a % b != 0 && ((a < 0) != (b < 0))) ? q - 1 : q; }
static long long ap_fmod(long long a, long long b) { return a - b * ap_fdiv(a, b); }
static std::string ap_show(long long x) { return std::to_string(x); }
static std::string ap_show(int x) { return std::to_string(x); }
static std::string ap_show(long x) { return std::to_string(x); }
static std::string ap_show(bool x) { return x ? "true" : "false"; }
static std::string ap_show(double x) { return std::to_string(x); }
static std::string ap_show(const std::string& x) { return "\\\"" + x + "\\\""; }
template <class T> std::string ap_show(const std::vector<T>& v) {
    std::string s = "["; for (size_t i = 0; i < v.size(); i++) { if (i) s += ", "; s += ap_show(v[i]); } return s + "]"; }
"""

    def harness(self, source, fn, cases, kinds, requires, ensures):
        if fn["ret"] is None or (self.bare(fn["ret"]) != "void" and self.kind(fn["ret"]) is None):
            raise Unreadable("the result type %s cannot be shown" % fn["ret"])
        void = self.bare(fn["ret"]) == "void"
        params = [p for p, _ in fn["params"]]
        types = [self.ctype(t) for _, t in fn["params"]]
        rows = []
        for i, case in enumerate(cases):
            rows.append("        case %d: %s break;" % (i, " ".join(
                "%s = %s;" % (p, self.value(v, k, t)) for p, v, k, t in zip(params, case, kinds, types))))
        decl = "".join("    %s %s{};\n" % (t, p) for p, t in zip(params, types))
        olds = "".join("    auto %s = %s;\n" % (self.old_name(p), p) for p in params)
        checks = "".join(
            "    try { if (%s) held[%d] = 1; else if (bad < 0) bad = %d; } catch (const ap_noclause&) { }\n" % (c, j, j)
            for j, c in enumerate(ensures))
        n = len(ensures)
        return """%s
%s
// one case, in a child process: writes what happened to the pipe
static void ap_case(int ap_i, int ap_out) {
%s    switch (ap_i) {
%s
        default: break;
    }
    bool ok = false;
    try { ok = (%s); } catch (const ap_noclause&) { ok = false; }
    if (!ok) { dprintf(ap_out, "S\\n"); return; }
%s    dprintf(ap_out, "F\\n");                       // the function is about to run
    int held[%d] = {0}; int bad = -1; (void)held;
    std::string shown = "nothing";
    bool returned = false;
    try {
        %s%s(%s);
        %s
        returned = true;
        dprintf(ap_out, "C\\n");                   // the function returned; clauses are next
%s    } catch (const std::invalid_argument&) { if (!returned) dprintf(ap_out, "D\\n"); return;   // the function declined
    } catch (const std::domain_error&) { if (!returned) dprintf(ap_out, "D\\n"); return;
    } catch (const std::runtime_error&) { if (!returned) dprintf(ap_out, "D\\n"); return;
    } catch (const std::exception& e) { if (!returned) dprintf(ap_out, "X %%s\\n", e.what()); return; }
    dprintf(ap_out, "R %%d", bad);
    for (int j = 0; j < %d; j++) dprintf(ap_out, " %%d", held[j]);
    dprintf(ap_out, " |%%s\\n", shown.c_str());
}

// the case alone in a fresh process: 'b' a clause is broken, 'x' a library exception, 'f' died in
// the function, '-' none of these. A failure is reported only if it happens again here.
static char ap_alone(int i) {
    int fd[2]; if (pipe(fd) != 0) return '-';
    pid_t pid = fork();
    if (pid == 0) { close(fd[0]); ap_case(i, fd[1]); _exit(0); }
    close(fd[1]);
    std::string got; char buf[4096]; ssize_t k;
    while ((k = read(fd[0], buf, sizeof buf)) > 0) got.append(buf, (size_t)k);
    close(fd[0]);
    int st = 0; waitpid(pid, &st, 0);
    size_t r = got.find("\\nR ");
    if (r != std::string::npos) return atoi(got.c_str() + r + 3) >= 0 ? 'b' : '-';
    if (got.find("\\nX ") != std::string::npos) return 'x';
    if (got.rfind("F", 0) == 0 && got.find("\\nC\\n") == std::string::npos && got.find("\\nD\\n") == std::string::npos) return 'f';
    return '-';
}

int main() {
    int ran = 0, held[%d] = {0}; (void)held;
    int start = 0;
    const int total = %d;
    while (start < total) {
        // one child runs the cases in order and logs each; if it dies, the log says in which case and where
        int fd[2]; if (pipe(fd) != 0) return 2;
        pid_t pid = fork();
        if (pid == 0) {
            close(fd[0]);
            for (int i = start; i < total; i++) { dprintf(fd[1], "#%%d\\n", i); ap_case(i, fd[1]); }
            _exit(0);
        }
        close(fd[1]);
        std::string log; char buf[65536]; ssize_t k;
        while ((k = read(fd[0], buf, sizeof buf)) > 0) log.append(buf, (size_t)k);
        close(fd[0]);
        int st = 0; waitpid(pid, &st, 0);
        size_t at = 0; int last = start - 1;
        while (at < log.size() && log[at] == '#') {
            size_t next = log.find("\\n#", at);
            std::string got = log.substr(at, next == std::string::npos ? std::string::npos : next + 1 - at);
            bool final = next == std::string::npos;
            at = final ? log.size() : next + 1;
            int i = atoi(got.c_str() + 1); last = i;
            got = got.substr(got.find('\\n') + 1);
            if (got.rfind("S", 0) == 0) continue;
            if (got.empty()) continue;                      // died while the requires clauses were evaluated
            ran++;
            size_t r = got.find("\\nR ");
            if (r != std::string::npos) {
                const char* p = got.c_str() + r + 3; char* e;
                int bad = (int)strtol(p, &e, 10); p = e;
                for (int j = 0; j < %d; j++) { held[j] += (int)strtol(p, &e, 10); p = e; }
                if (bad >= 0 && ap_alone(i) == 'b') {
                    std::string shown = got.substr(got.find("|", r) + 1);
                    if (!shown.empty() && shown.back() == '\\n') shown.pop_back();
                    printf("{\\"ran\\": %%d, \\"failure\\": {\\"case\\": %%d, \\"clause\\": %%d, \\"outcome\\": \\"%%s\\"}}\\n", ran, i, bad, shown.c_str());
                    return 0;
                }
                continue;
            }
            if (got.find("\\nD\\n") != std::string::npos) continue;
            if (got.find("\\nX ") != std::string::npos && ap_alone(i) == 'x') {
                printf("{\\"ran\\": %%d, \\"failure\\": {\\"case\\": %%d, \\"clause\\": -1, \\"outcome\\": \\"throws an exception of the standard library (out of range, bad allocation or similar)\\"}}\\n", ran, i);
                return 0;
            }
            if (final && got.find("\\nC\\n") == std::string::npos && got.rfind("F", 0) == 0 && ap_alone(i) == 'f') {
                // the child died inside the function: the sanitizers stopped it, or it crashed
                printf("{\\"ran\\": %%d, \\"failure\\": {\\"case\\": %%d, \\"clause\\": -1, \\"outcome\\": \\"stops with undefined behaviour or a crash (out-of-bounds access, signed overflow, division by zero or a failed assertion)\\"}}\\n", ran, i);
                return 0;
            }
            // died while a clause was evaluated: nothing is concluded from this case
        }
        start = last + 1 > start ? last + 1 : start + 1;
    }
    printf("{\\"ran\\": %%d, \\"failure\\": null, \\"held\\": [", ran);
    for (int j = 0; j < %d; j++) printf("%%s%%d", j ? ", " : "", held[j]);
    printf("]}\\n");
    return 0;
}
""" % (source, self.PRELUDE, decl, "\n".join(rows), " && ".join(requires) or "true", olds, max(n, 1),
       "" if void else "auto result = ", fn["name"], ", ".join(params),
       "" if void else "shown = ap_show(result);", checks, n, max(n, 1), len(cases), n, n)

    def command(self, path, work):
        exe = os.path.join(work, "unit")
        return [(["clang++", "-std=c++17", "-O1", "-g0", "-w", "-fsanitize=address,undefined",
                  "-fno-sanitize-recover=all", path, "-o", exe], 120), ([exe], 90)]

    def environment(self, work):
        env = dict(os.environ)
        env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=0:exitcode=77"
        env["UBSAN_OPTIONS"] = "halt_on_error=1:exitcode=77"
        return env


LANGUAGE = Cpp()
