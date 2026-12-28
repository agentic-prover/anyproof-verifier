"""Objective-C, tested against its contracts (no proof method here).

    // requires: len(xs) > 0
    // ensures: forall(k, 0, len(xs), xs[k] <= result)
    + (NSInteger)largest:(NSArray<NSNumber *> *)xs { ... }

Names. A C function has its own name. A class method is "Class.selector", with the colons:
`+ (int)add:(int)a to:(int)b` of `@implementation Calc` is "Calc.add:to:". Its parameters are a
and b. An instance method needs an object; it is reported as "-Class.selector" with that reason.

Types. The C integers (char to long long, signed and unsigned, size_t, intN_t, NSInteger, ...),
BOOL and bool (a truth value in a clause), float, double, CGFloat, NSString *, NSArray<T> * and
their mutable kinds with T one of NSNumber *, NSString * or such an array. A clause may write YES,
NO, `s.length` and `xs.count`. len of a string counts UTF-16 units, as NSString does; a text with
characters outside the basic plane has no value in a clause. Array elements of type NSNumber are
made with numberWithLongLong. nil is never passed.

C arrays. `T *a` and `T a[]` with T an integer type other than plain char, or float or double, is an
array of a length the caller chose, as in AnyProof's reading of C: `len(a)` is that length, and
`requires` must tie it to the length parameter (`n >= 0 && n <= len(a)`); without that the function is
run with a length that does not fit, and the bad access is reported. The memory is exactly that long.
In a third of the generated cases one integer argument is the length of an array argument.

A run. The file is compiled unchanged with -O0, the address and undefined-behaviour sanitizers and
float-cast-overflow; the caller is added after it in the same unit, so static functions can be
called. Python reads back arguments, result and arrays, and evaluates the clauses with exact integers
and fractions (the evaluator of lua.py, the bookkeeping of fsharp.py). So wraparound of unsigned
arithmetic and a value cut by a conversion show as a violated clause.

- Undefined behaviour the sanitizers report (signed overflow, a bad shift, an access outside an
  array, division by zero, ...), a crash, a failed assertion and an exhausted stack are failures.
- An exception raised by library code (objectAtIndex: beyond the end, an unknown selector, NSAssert)
  is a failure. One that code of the file raises itself (@throw, [NSException raise:...], [e raise]) is
  the function declining the input. Which it is, is read from the frame that raised it. A new exception
  the file throws after it caught one of the library therefore counts as declining.
- A failure is run a second time, alone, before it is reported.
- Reading a variable that was never set is NOT noticed (it needs the memory sanitizer).

Foundation. A file that imports Foundation, or has classes, is compiled on macOS with /usr/bin/clang,
ARC and the Foundation framework. Elsewhere it is reported as "needs Foundation"; a file of C
functions that imports neither is compiled there with clang.

Refused, as not run on generated inputs: files that reach files, the network, processes, the clock,
randomness, threads or the runtime's reflection, that include other files, that keep state in a
variable outside or `static` inside a function, that switch off a sanitizer, or that redefine a
word of the language with a macro.
"""
import json
import os
import re
import signal
import struct
import subprocess
import sys

from ..langtest import Language, Unreadable
from .fsharp import WANTED, admitted, as_json, bits, read_rows, settle, step
from .lua import check
from .wasm import spread
from .. import procs

BUILD_SECONDS, SECONDS = 120, 15
MAC = sys.platform == "darwin"
SOURCE = "source.m"


def signed(n):
    return -(2 ** (n - 1)), 2 ** (n - 1) - 1


def unsigned(n):
    return 0, 2 ** n - 1


# plain char is signed on x86 and on Apple's ARM, unsigned on other ARM: only what both hold is made
INTEGERS = {"char": (0, 127) if not MAC and os.uname().machine in ("aarch64", "arm64") else signed(8),
            "signed char": signed(8), "unsigned char": unsigned(8),
            "short": signed(16), "unsigned short": unsigned(16), "int": signed(32), "unsigned int": unsigned(32),
            "long": signed(64), "unsigned long": unsigned(64), "long long": signed(64), "unsigned long long": unsigned(64),
            "NSInteger": signed(64), "NSUInteger": unsigned(64), "size_t": unsigned(64), "ssize_t": signed(64),
            "ptrdiff_t": signed(64), "intptr_t": signed(64), "uintptr_t": unsigned(64)}
INTEGERS.update({"%sint%d_t" % (u, n): (unsigned if u else signed)(n) for u in ("", "u") for n in (8, 16, 32, 64)})
FLOATS = ("float", "double", "CGFloat")
BOOLS = ("BOOL", "bool", "_Bool")
NOISE = re.compile(r"\b(?:const|volatile|register|restrict|nullable|nonnull|null_unspecified|_Nullable|_Nonnull|_Null_unspecified|"
                   r"__nullable|__nonnull|__strong|__kindof|__unused|extern|static|inline|__inline__|__inline|NS_INLINE|NS_RETURNS_RETAINED)\b")
CHANGING = re.compile(r"\bNS(?:Mutable\w*|Cache|CountedSet|HashTable|MapTable|PointerArray)\b|\bid\b")     # objects a const pointer does not freeze


# ------------------------------------------------------------------ reading types

def scalar(words):
    """The canonical name of a C scalar type, or None: `long unsigned int` is unsigned long."""
    if len(words) == 1 and (words[0] in INTEGERS or words[0] in FLOATS or words[0] in BOOLS):
        return words[0]
    if not words or any(w not in ("signed", "unsigned", "char", "short", "int", "long") for w in words):
        return None
    n = {w: words.count(w) for w in set(words)}
    sign = "unsigned " if "unsigned" in n else ""
    if n.get("signed", 0) + n.get("unsigned", 0) > 1 or n.get("char", 0) + n.get("int", 0) + n.get("short", 0) > 2:
        return None
    if "char" in n:
        return ("signed char" if "signed" in n else sign + "char") if len(words) == 1 + bool(sign or "signed" in n) else None
    if "short" in n:
        return sign + "short" if n["short"] == 1 and "long" not in n else None
    if n.get("long", 0) > 2 or n.get("int", 0) > 1:
        return None
    return sign + " ".join(["long"] * n.get("long", 0) or ["int"])


def parse_type(t):
    """("scalar", name) | ("carray", name) | ("string", mutable) | ("nsarray", mutable, element) | ("number",)
    | ("void",) | None"""
    t = NOISE.sub(" ", t or "").strip()
    m = re.match(r"^(NSMutableArray|NSArray)\s*<(.*)>\s*\*$", t, re.S)
    if m:
        inner = parse_type(m.group(2))
        return ("nsarray", m.group(1) == "NSMutableArray", inner) if inner and inner[0] in ("number", "string", "nsarray") else None
    m = re.match(r"^(\w+)\s*\*$", t)
    if m and m.group(1) in ("NSString", "NSMutableString"):
        return ("string", m.group(1) == "NSMutableString")
    if m and m.group(1) == "NSNumber":
        return ("number",)
    if t == "void":
        return ("void",)
    star = t.endswith("*")
    name = scalar(t.rstrip("*").split()) if t.count("*") <= 1 else None
    if name is None or star and (name == "char" or name in BOOLS):
        return None
    return ("carray" if star else "scalar", name)


def kind_of(t):
    if t is None or t[0] in ("void", "number"):
        return None
    if t[0] == "string":
        return "str"
    if t[0] == "nsarray":
        return "list:" + ("int" if t[2][0] == "number" else kind_of(t[2]))
    k = "int" if t[1] in INTEGERS else "float" if t[1] in FLOATS else "bool"
    return "list:" + k if t[0] == "carray" else k


def limits_of(t):
    """The range of the integers in a value of the type, or None."""
    if t[0] == "nsarray":
        return signed(64) if t[2][0] == "number" else limits_of(t[2])
    return INTEGERS.get(t[1]) if t[0] in ("scalar", "carray") else None


# ------------------------------------------------------------------ reading the source

def mask(text):
    """`text` with comments, strings, character literals and preprocessor lines blanked, positions kept."""
    blank = lambda m: re.sub(r"[^\n]", " ", m.group(0))
    out = re.sub(r'//(?:[^\n\\]|\\\n|\\.)*|/\*.*?\*/|@?"(?:[^"\\\n]|\\.)*"|\'(?:[^\'\\\n]|\\.)*\'', blank, text, flags=re.S)
    return re.sub(r"^[ \t]*#(?:[^\n\\]|\\\n|\\.)*", blank, out, flags=re.M)


def closing(text, at):
    """The position of the bracket that closes the one at `at`, or -1."""
    pairs, stack = {"(": ")", "[": "]", "{": "}"}, []
    for i in range(at, len(text)):
        if text[i] in pairs:
            stack.append(pairs[text[i]])
        elif stack and text[i] == stack[-1]:
            stack.pop()
            if not stack:
                return i
    return -1


def split(text):
    parts, depth, cur = [], 0, ""
    for ch in text:
        depth += ch in "(<[{"
        depth -= ch in ")>]}"
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    return parts + [cur]


def pieces(text):
    """The top level of the file: [("block" | "statement", start, end of the head, class or None)],
    where a block's head is followed by its braces. Interfaces and protocols are left out."""
    code = mask(text)
    code = re.sub(r"@(?:interface|protocol)\b(?![^;{}@]*;).*?@end\b", lambda m: re.sub(r"[^\n]", " ", m.group(0)), code, flags=re.S)
    code = re.sub(r"\bNS_ASSUME_NONNULL_(?:BEGIN|END)\b|@import\s+[\w.]+\s*;|@class\b[^;]*;|\bNS_INLINE\b",
                  lambda m: " " * len(m.group(0)), code)
    out, owner, start, i = [], None, 0, 0
    while i < len(code):
        ch = code[i]
        if ch == "@":
            m = re.match(r"@implementation\s+(\w+)(?:\s*\(\s*\w*\s*\)|\s*:\s*\w+)?", code[i:])
            if m:
                owner, start, i = m.group(1), i + m.end(), i + m.end()
                j = i + len(code[i:]) - len(code[i:].lstrip())
                if code[j:j + 1] == "{":        # instance variables
                    i = start = closing(code, j) + 1 or len(code)
                continue
            m = re.match(r"@end\b", code[i:])
            if m:
                owner, start, i = None, i + m.end(), i + m.end()
                continue
        if ch == "(" or ch == "[":
            i = closing(code, i) + 1 or len(code)
            continue
        if ch == "{":
            end = closing(code, i) + 1 or len(code)
            head = code[start:i]
            if "=" in re.sub(r"\(.*?\)", "", head, flags=re.S) or not re.search(r"\(|^\s*[-+]", head):
                i = end             # an initialiser, or a struct, union or enum body: the statement goes on
                continue
            out.append(("block", start, i, owner))
            start = i = end
            continue
        if ch == ";":
            out.append(("statement", start, i, owner))
            start = i + 1
        i += 1
    return code, out


def method(head):
    """(selector, [(name, type text)]) of a method head after its + or -, or None."""
    i, sel, params = 0, "", []
    m = re.match(r"\s*\(", head)
    if not m:
        return None
    end = closing(head, m.end() - 1)
    ret, i = head[m.end():end], end + 1
    while i < len(head) and head[i:].strip():
        m = re.match(r"\s*(\w*)\s*(:)?\s*", head[i:])
        if not m or not (m.group(1) or m.group(2)):
            return None
        i += m.end()
        sel += m.group(1) + (m.group(2) or "")
        if not m.group(2):
            return (sel, params, ret) if not head[i:].strip() and not params else None
        if head[i:i + 1] != "(":
            return None
        end = closing(head, i)
        m = re.match(r"\s*(?:__unused\s+)?(\w+)", head[end + 1:])
        if end < 0 or not m:
            return None
        params.append((m.group(1), head[i + 1:end]))
        i = end + 1 + m.end()
    return (sel, params, ret) if sel else None


KEYWORDS = r"(?:int|char|short|long|unsigned|signed|float|double|void|bool|_Bool|BOOL|YES|NO|nil|NULL|if|else|for|while|do|switch|" \
           r"case|return|static|const|sizeof|struct|union|enum|typedef|break|continue|goto|id|self|super|NS\w+|u?int\d+_t|size_t|ap_\w*)"
HEADERS = ("Foundation/Foundation.h", "Foundation/NSString.h", "Foundation/NSArray.h", "stdint.h", "stdbool.h", "stddef.h",
           "limits.h", "float.h", "math.h", "string.h", "stdlib.h", "assert.h", "ctype.h", "inttypes.h", "stdio.h",
           "CoreGraphics/CGBase.h", "objc/objc.h", "objc/NSObjCRuntime.h", "tgmath.h", "iso646.h", "Availability.h",
           "TargetConditionals.h")


class ObjectiveC(Language):
    name = "objc"
    suffixes = (".m",)
    needs = ("clang",)
    # words, also in a comment or a string
    refuse = (
        r"#\s*(?:include|import)\s*(?!\s*<(?:%s)>)[^\n]*" % "|".join(re.escape(h) for h in HEADERS),
        r"#\s*include_next\b", r"@import\s+(?!Foundation\s*;)[^\n;]*", r"#\s*(?:define|undef)\s+%s\b" % KEYWORDS,
        # files, network, processes, environment
        r"\bNSFileManager\b", r"\bNSFileHandle\b", r"\bNS(?:Mutable)?URL\w*", r"\bNS(?:Input|Output)?Stream\b", r"\bNSTask\b",
        r"\bNSPipe\b", r"\bNSProcessInfo\b", r"\bNSBundle\b", r"\bNSUserDefaults\b", r"\bNSHost\b", r"\bNSXPC\w+", r"\bNSPort\w*",
        r"\w*[cC]ontentsOf(?:File|URL|Directory)\w*", r"\bwriteTo(?:File|URL)\w*", r"\bNSHomeDirectory\w*", r"\bNSTemporaryDirectory\b",
        r"\bNSUserName\b", r"\bNSSearchPath\w+", r"\bNSCoordinat\w+", r"\bNSFileCoordinator\b", r"\bNSData(?:base)?Asset\b",
        r"\b(?:fopen|freopen|fdopen|open|openat|creat|read|write|pread|pwrite|close|unlink|remove|rename|mkdir|rmdir|opendir|chdir|"
        r"scanf|fscanf|getchar|gets|fgets|fread|fwrite|tmpfile|tmpnam|mkstemp|socket|connect|accept|bind|listen|send|recv|select|poll|"
        r"mmap|munmap|mprotect|syscall|ioctl|system|popen|fork|vfork|exec[lv]p?e?|posix_spawnp?|kill|raise|signal|sigaction|getenv|setenv|"
        r"putenv|unsetenv|exit|_exit|_Exit|quick_exit|atexit|setjmp|longjmp|sigsetjmp|siglongjmp|dlopen|dlsym)\s*\(",
        # clock, randomness, threads
        r"\bNS(?:Date|Calendar|Timer|TimeZone|Locale|UUID|RunLoop|Thread|Lock|RecursiveLock|Condition\w*|Operation\w*|BlockOperation|"
        r"NotificationCenter|DistributedNotificationCenter)\b", r"\bCFAbsoluteTime\w*", r"\b(?:time|clock|clock_gettime|gettimeofday|"
        r"localtime|gmtime|sleep|usleep|nanosleep|mach_absolute_time|rand|rand_r|srand|random|srandom|drand48|arc4random\w*|SecRandom\w*)\s*\(",
        r"\bGK\w*Random\w*", r"\bdispatch_\w+", r"\bpthread_\w+", r"\bperformSelector\w*", r"\bshuffled\w*",
        # reflection, foreign code, evaluation of text
        r"\bobjc_\w+", r"\b(?:class|method|object|sel|ivar|protocol|property|imp)_[a-zA-Z]\w*\s*\(", r"\bNS(?:Class|Selector|Protocol)FromString\b",
        r"\bNSInvocation\b", r"\bNSMethodSignature\b", r"\bNSProxy\b", r"\bNSExpression\b", r"\bNSPredicate\b", r"\bNSAppleScript\b",
        r"\bJSContext\b", r"\bmethodForSelector\b", r"\bsetValue\s*:[^\n]*\bforKey", r"\b(?:__)?asm(?:__)?\b", r"^\s*\+\s*\([^)]*\)\s*(?:load|initialize)\b",
        r"@implementation\s+NS\w*", r"@synchronized\b", r"\bNSSetUncaughtExceptionHandler\b", r"\bNSAssertionHandler\b",
        # switching off what notices a failure, or the harness's own names
        r"\bno_sanitize\w*", r"\b__(?:asan|ubsan|sanitizer|lsan|interceptor)\w*", r"\bdisable_sanitizer\w*", r"#\s*pragma\s+(?:clang\s+attribute|weak|redefine_extname)\b",
        r"\b_Pragma\b", r"__attribute__\s*\(\(\s*(?:__)?(?:constructor|destructor|alias|weak|naked)\w*", r"\bap_\w*",
        r"#\s*line\b",
    )

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        code, found = pieces(text)
        out, seen = [], {}
        for what, a, b, owner in found:
            if what != "block":
                continue
            head = code[a:b]
            a += len(head) - len(head.lstrip())
            head = code[a:b]
            line, why = text.count("\n", 0, a) + 1, None
            if text[text.rfind("\n", 0, a) + 1:a].strip():
                why = "the function (it starts on a line with other code, so its contract cannot be told)"
            head = re.sub(r"__attribute__\s*\(\(.*?\)\)", lambda m: " " * len(m.group(0)), head, flags=re.S)
            overloaded = "overloadable" in code[a:b]
            if head[:1] in "+-":
                got = method(head[1:])
                if not owner:
                    continue
                if got is None:
                    name, params, ret, why = "%s.method at line %d" % (owner, line), [], None, why or "the method (its head was not read)"
                else:
                    name, params, ret = "%s.%s" % (owner, got[0]), got[1], got[2]
                call = "[%s %s]" % (owner, got[0]) if got else None
                if head[0] == "-":
                    name, why = "-" + name, why or "self (an instance method needs an object)"
                params = [(p, t.strip()) for p, t in params]
            else:
                m = re.search(r"(\w+)\s*\(", head)
                end = closing(head, m.end() - 1) if m else -1
                if not m or end < 0 or head[end + 1:].strip():
                    name = m.group(1) if m else "function at line %d" % line
                    params, ret, why = [], None, why or "the function (its head was not read)"
                else:
                    name, ret, params = m.group(1), head[:m.start()].strip(), []
                    listed = [p.strip() for p in split(head[m.end():end])]
                    for k, p in enumerate([] if listed in (["void"], [""]) else listed):
                        pm = re.match(r"^(.*?[\s*])(\w+)\s*(\[\s*(?:\w+\s*)?\])?$", p, re.S)
                        if p == "...":
                            params.append(("... (variadic arguments)", None))
                        elif not pm or "(" in p:
                            params.append((("parameter %d" % (k + 1)), None))
                        else:
                            params.append((pm.group(2), pm.group(1).strip() + (" *" if pm.group(3) else "")))
                call = name
            if overloaded:
                why = why or "the function (it is overloaded)"
            if any(p in ("result", "old", "len", "YES", "NO") for p, _ in params) or len({p for p, _ in params}) != len(params):
                why = why or "the function (a clause cannot use the name of one of its parameters)"
            entry = {"name": name, "line": line, "params": ([(why, None)] if why else []) + params, "ret": ret, "call": call,
                     "class": bool(owner and head[:1] in "+-")}
            if name in seen:
                seen[name]["params"] = entry["params"] = [("the function (it is defined twice)", None)]
            seen[name] = entry
            out.append(entry)
        return out

    def kind(self, t):
        return kind_of(parse_type(t))

    # --- clauses: checked here, evaluated in Python --------------------------------------
    def expr(self, n, params, bound=(), old=False):
        import ast

        class Words(ast.NodeTransformer):
            def visit_Name(self, x):
                return ast.Constant(x.id == "YES") if x.id in ("YES", "NO") else x

            def visit_Attribute(self, x):
                self.generic_visit(x)
                return ast.Call(ast.Name("len", ast.Load()), [x.value], []) if x.attr in ("count", "length") else x
        n = Words().visit(ast.parse(ast.unparse(n), mode="eval")).body
        check(n, params, tuple(bound))
        return ast.unparse(n)

    # --- the harness -------------------------------------------------------------------
    @staticmethod
    def state(text):
        """What keeps a value between calls, or None."""
        code, found = pieces(text)
        for what, a, b, _ in found:
            head = re.sub(r"__attribute__ ?\(\(.*?\)\)", "", " ".join(code[a:b].split())).strip()
            if what == "block" or not head or re.match(
                    r"^(?:typedef\b|(?:struct|union|enum)\b(?: \w+)?(?: ?: ?[\w ]+)?(?: ?\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\})?$|@|_Static_assert\b|static_assert\b|[-+] ?\()", head):
                continue
            if re.match(r"^[\w\s*]+\((?! ?[*^])[^={]*\)$", head):
                continue            # a declaration of a function
            before = head.split("=")[0]
            if re.search(r"\bconst\b", before.rsplit("*", 1)[-1]) and not CHANGING.search(head):
                continue            # the variable itself is const, and so is what it holds
            return "the variable at line %d" % (text.count("\n", 0, a + len(code[a:b]) - len(code[a:b].lstrip())) + 1)
        for m in re.finditer(r"\bstatic\b([^;={(]*)([;=({])", code):
            depth = code.count("{", 0, m.start()) - code.count("}", 0, m.start())
            if depth > 0 and (CHANGING.search(m.group(1)) or not re.search(r"\bconst\b", m.group(1).rsplit("*", 1)[-1])):
                return "the static variable at line %d" % (text.count("\n", 0, m.start()) + 1)
        return None

    @staticmethod
    def foundation(text):
        return bool(re.search(r"#\s*(?:import|include)\s*<Foundation/|@import\s+Foundation|@implementation\b|@interface\b|\bNS[A-Z]\w+|@\"|@\[|@autoreleasepool|@try\b",
                              re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.S)))

    def reader(self, t, name, k):
        """Statements that read argument k into `name`, and that name its length."""
        if t[0] == "scalar":
            c = t[1]
            get = "ap_double()" if c in FLOATS else "ap_uint()" if INTEGERS.get(c, (0,))[0] == 0 and c not in BOOLS else "ap_int()"
            return "    %s %s = (%s)%s;" % (c, name, c, get if c not in BOOLS else "(ap_int() != 0)")
        if t[0] == "carray":
            get = "ap_double()" if t[1] in FLOATS else "ap_uint()" if INTEGERS[t[1]][0] == 0 else "ap_int()"
            return ("    long ap_n%d = (long)ap_int(); %s *%s = (%s *)ap_memory(ap_n%d, sizeof(%s));\n"
                    "    for (long i = 0; i < ap_n%d; i++) %s[i] = (%s)%s;" % (k, t[1], name, t[1], k, t[1], k, name, t[1], get))
        return "    %s = %s;" % (self.declare(t, name), self.build(t))

    def declare(self, t, name):
        if t[0] == "string":
            return "%s *%s" % ("NSMutableString" if t[1] else "NSString", name)
        if t[0] == "number":
            return "NSNumber *%s" % name
        return "%s *%s" % ("NSMutableArray" if t[1] else "NSArray", name)

    def build(self, t):
        if t[0] == "number":
            return "[NSNumber numberWithLongLong:ap_int()]"
        if t[0] == "string":
            return "[ap_string() mutableCopy]" if t[1] else "ap_string()"
        return "ap_list(%s, ^id { return %s; })" % ("YES" if t[1] else "NO", self.build(t[2]))

    @staticmethod
    def shower(t, name, k):
        """A statement that writes the value of `name`."""
        if t[0] == "scalar":
            if t[1] in FLOATS:
                return "ap_put_double((double)%s);" % name
            if t[1] in BOOLS:
                return "ap_put_text(%s ? \"true\" : \"false\");" % name
            return ("ap_put_uint((unsigned long long)%s);" if INTEGERS[t[1]][0] == 0 else "ap_put_int((long long)%s);") % name
        if t[0] == "carray":
            put = "ap_put_double((double)" if t[1] in FLOATS else (
                "ap_put_uint((unsigned long long)" if INTEGERS[t[1]][0] == 0 else "ap_put_int((long long)")
            return ('ap_put_text("["); for (long i = 0; i < ap_n%d; i++) { if (i) ap_put_text(","); %s%s[i]); } ap_put_text("]");'
                    % (k, put, name))
        return "ap_put_object(%s, 0);" % name

    def unit(self, source, fn, params, types, ret, objects):
        names = ["ap_a%d" % k for k in range(len(params))]
        rows = [self.reader(t, n, k) for k, (t, n) in enumerate(zip(types, names))]
        shown = ' ap_put_text(","); '.join(self.shower(t, n, k) for k, (t, n) in enumerate(zip(types, names)))
        if fn["class"]:
            owner, sel = fn["call"][1:-1].split(" ", 1)
            parts = sel.split(":")
            call = "[%s %s]" % (owner, " ".join("%s:%s" % (p, a) for p, a in zip(parts, names)) if names else sel)
        else:
            call = "(%s)(%s)" % (fn["call"], ", ".join(names))      # in brackets: never a macro of that name
        void = ret[0] == "void"
        if void:
            run = "%s;" % call
        else:
            run = "ap_r = %s;" % call
            if ret[0] == "scalar":
                rows.append("    %s ap_r = 0;" % ret[1])
            else:
                rows.append("    id ap_r = nil;")
        result = 'ap_put_text("null");' if void else self.shower(ret if ret[0] == "scalar" else ("object",), "ap_r", 0)
        body = """%s
    ap_begin();
    %s
    ap_middle();
    %s
    ap_returned();
    %s
    ap_put_text(",\\"out\\":[");
    %s
    ap_end();""" % ("\n".join(rows), shown, run, result, shown)
        if objects:
            body = "    @autoreleasepool { @try {\n%s\n    } @catch (id e) { ap_caught(e); } }" % body
        return "#line 1 \"%s\"\n%s\n#line 1 \"caller.m\"\n#undef main\n%s%s\nvoid ap_case(void) {\n%s\n}\n" % (
            SOURCE, source, BRIDGE, OBJECTS if objects else "", body)

    def harness(self, source, fn, cases, kinds, requires, ensures):
        changing = self.state(source)
        if changing:
            raise Unreadable("not run on generated inputs: the file keeps state between calls in %s" % changing)
        objects = self.foundation(source)
        if objects and not MAC:
            raise Unreadable("it needs Foundation (or the Objective-C runtime), which is found on macOS only")
        params, types, ret = [p for p, _ in fn["params"]], [parse_type(t) for _, t in fn["params"]], parse_type(fn["ret"])
        if ret is None or ret[0] == "carray":
            raise Unreadable("the result type %s is not read" % (fn["ret"] or "").strip())
        if ret[0] == "void" and any(re.search(r"\bresult\b", c) for c in ensures):
            raise Unreadable("a clause speaks of the result of a function that has none")
        limits = [limits_of(t) for t in types]
        if len(cases) >= 1000:
            spread(cases, limits)
            arrays = [k for k, t in enumerate(types) if t[0] == "carray"]
            ints = [k for k, t in enumerate(types) if t[0] == "scalar" and t[1] in INTEGERS]
            for i in range(0, len(cases), 3) if arrays and ints else ():
                cases[i][ints[i // 3 % len(ints)]] = min(len(cases[i][arrays[0]]), limits[ints[i // 3 % len(ints)]][1])
        kept = admitted(params, cases, kinds, limits, requires)
        for i in list(kept):        # a float argument is a number a float holds exactly
            for v, t in zip(kept[i], types):
                if t[0] in ("scalar", "carray") and t[1] == "float" and not all(map(single, v if isinstance(v, list) else [v])):
                    kept.pop(i, None)
        return json.dumps({"params": params, "ensures": list(ensures), "objects": objects,
                           "modules": bool(re.search(r"@import\b", source)),
                           "unit": self.unit(source, fn, params, types, ret, objects), "helpers": HELPERS,
                           "cases": {str(i): as_json(c) for i, c in kept.items()},
                           "tokens": {str(i): " ".join(tokens(v) for v in c) for i, c in kept.items()}})

    def command(self, path, work):
        from ..backends import find_tool
        clang = "/usr/bin/clang" if MAC and os.path.exists("/usr/bin/clang") else find_tool("clang") or ""
        return [(step("objc", path, clang), BUILD_SECONDS + 2 * SECONDS + 20)]


def single(v):
    try:
        return struct.unpack(">f", struct.pack(">f", v))[0] == v
    except OverflowError:
        return False


def tokens(v):
    """A value as the numbers `ap_int` and the others read, one after another."""
    if isinstance(v, bool):
        return str(int(v))
    if isinstance(v, float):
        return bits(v)
    if isinstance(v, str):
        data = v.encode("utf-16-le")
        return " ".join([str(len(data) // 2)] + [str(x) for x in struct.unpack("<%dH" % (len(data) // 2), data)])
    if isinstance(v, list):
        return " ".join([str(len(v))] + [tokens(x) for x in v])
    return str(v)


# what the caller, compiled after the user's source, needs from the helpers; only words of the language
BRIDGE = """
extern long long ap_int(void); extern unsigned long long ap_uint(void); extern double ap_double(void);
extern void *ap_memory(long, unsigned long);
extern void ap_put_text(const char *); extern void ap_put_int(long long); extern void ap_put_uint(unsigned long long);
extern void ap_put_double(double); extern void ap_begin(void); extern void ap_middle(void); extern void ap_returned(void);
extern void ap_end(void); extern void ap_raised(int, const unsigned short *, unsigned long);
extern int ap_own(const void *const *, int);
"""

OBJECTS = r"""
static NSString *ap_string(void) {
    long n = (long)ap_int();
    NSMutableData *d = [NSMutableData dataWithLength:(NSUInteger)n * 2];
    unichar *c = (unichar *)d.mutableBytes;
    for (long i = 0; i < n; i++) c[i] = (unichar)ap_int();
    return [NSString stringWithCharacters:c length:(NSUInteger)n];
}
static id ap_list(BOOL changing, id (^one)(void)) {
    long n = (long)ap_int();
    NSMutableArray *a = [NSMutableArray array];
    for (long i = 0; i < n; i++) [a addObject:one()];
    return changing ? a : [NSArray arrayWithArray:a];
}
static void ap_put_object(id x, int depth) {
    if (x == nil) { ap_put_text("null"); return; }
    if ([x isKindOfClass:[NSString class]]) {
        NSString *s = x;
        ap_put_text("\"");
        for (NSUInteger i = 0; i < s.length; i++) {
            char b[8]; snprintf(b, sizeof b, "\\u%04x", (unsigned)[s characterAtIndex:i]); ap_put_text(b);
        }
        ap_put_text("\"");
        return;
    }
    if ([x isKindOfClass:[NSNumber class]]) {
        const char *t = [x objCType];
        if (CFGetTypeID((__bridge CFTypeRef)x) == CFBooleanGetTypeID()) ap_put_text([x boolValue] ? "true" : "false");
        else if (*t == 'd' || *t == 'f') ap_put_double([x doubleValue]);
        else if (*t == 'Q') ap_put_uint([x unsignedLongLongValue]);
        else ap_put_int([x longLongValue]);
        return;
    }
    if ([x isKindOfClass:[NSArray class]] && depth < 6) {
        BOOL first = YES;
        ap_put_text("[");
        for (id e in (NSArray *)x) { if (!first) ap_put_text(","); first = NO; ap_put_object(e, depth + 1); }
        ap_put_text("]");
        return;
    }
    ap_put_text("{\"x\":\"an object of another kind\"}");
}
static void ap_caught(id e) {
    int own = 1;
    NSString *s = @"an object that is not an NSException";
    if ([e isKindOfClass:[NSException class]]) {
        NSException *x = e;
        NSArray<NSNumber *> *back = x.callStackReturnAddresses;
        const void *at[64]; int n = 0;
        for (NSNumber *a in back) if (n < 64) at[n++] = (const void *)a.unsignedLongValue;
        own = ap_own(at, n);
        s = [NSString stringWithFormat:@"%@: %@", x.name, x.reason];
    }
    if (s.length > 200) s = [s substringToIndex:200];
    unichar c[200];
    [s getCharacters:c range:NSMakeRange(0, s.length)];
    ap_raised(own, c, s.length);
}
"""

# a C file of its own: nothing the user's file defines reaches it
HELPERS = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sanitizer/asan_interface.h>
static FILE *ap_in; static int ap_out = -1; static long ap_number; static int ap_state;
static char *ap_buf; static size_t ap_len, ap_cap;
static void ap_quit(const char *why) { fprintf(stderr, "not tested: %s\n", why); _exit(3); }
void ap_put_text(const char *s) {
    size_t n = strlen(s);
    if (ap_len + n + 1 > (64u << 20)) ap_quit("a value too large to be read back");
    if (ap_len + n + 1 > ap_cap) { ap_cap = 2 * (ap_len + n + 1); ap_buf = realloc(ap_buf, ap_cap); if (!ap_buf) ap_quit("no memory"); }
    memcpy(ap_buf + ap_len, s, n + 1); ap_len += n;
}
static void ap_flush(void) {
    size_t at = 0;
    while (at < ap_len) { ssize_t k = write(ap_out, ap_buf + at, ap_len - at); if (k <= 0) ap_quit("the log could not be written"); at += (size_t)k; }
    ap_len = 0;
}
long long ap_int(void) { long long v; if (fscanf(ap_in, "%lld", &v) != 1) ap_quit("the case file was not read"); return v; }
unsigned long long ap_uint(void) { unsigned long long v; if (fscanf(ap_in, "%llu", &v) != 1) ap_quit("the case file was not read"); return v; }
double ap_double(void) { long long v = ap_int(); double d; memcpy(&d, &v, 8); return d; }
void *ap_memory(long n, unsigned long size) {       /* exactly n elements; with none, nothing may be read */
    size_t bytes = (size_t)n * size;
    char *p = malloc(bytes ? bytes : 16);
    if (!p) ap_quit("no memory");
    if (!bytes) ASAN_POISON_MEMORY_REGION(p, 16);
    return p;
}
void ap_put_int(long long v) { char b[32]; snprintf(b, sizeof b, "%lld", v); ap_put_text(b); }
void ap_put_uint(unsigned long long v) { char b[32]; snprintf(b, sizeof b, "%llu", v); ap_put_text(b); }
void ap_put_double(double d) { long long v; char b[48]; memcpy(&v, &d, 8); snprintf(b, sizeof b, "{\"d\":\"%lld\"}", v); ap_put_text(b); }
static void ap_head(void) { ap_put_text("{\"i\":"); ap_put_int(ap_number); }
void ap_begin(void) { ap_head(); ap_put_text(",\"in\":["); }
void ap_middle(void) { ap_put_text("]}\n"); ap_flush(); ap_state = 1; }
void ap_returned(void) { ap_put_text("{\"mark\":\"returned\"}\n"); ap_flush(); ap_state = 2; ap_head(); ap_put_text(",\"st\":\"ok\",\"r\":"); }
void ap_end(void) { ap_put_text("]}\n"); ap_flush(); ap_state = 0; }
void ap_raised(int own, const unsigned short *c, unsigned long n) {
    if (ap_state != 1) ap_quit("an exception outside the call");
    ap_len = 0;
    ap_head(); ap_put_text(own ? ",\"st\":\"declined\",\"msg\":\"" : ",\"st\":\"err\",\"msg\":\"raises ");
    for (unsigned long i = 0; i < n; i++) { char b[8]; snprintf(b, sizeof b, "\\u%04x", c[i]); ap_put_text(b); }
    ap_put_text("\"}\n"); ap_flush(); ap_state = 0;
}
/* Whether the code of this program raised the exception itself. The frames from the raise outwards:
   the runtime's own, then possibly a raise method of NSException, then the code that asked for it. */
int ap_own(const void *const *at, int n) {
    Dl_info me, d;
    if (!dladdr((const void *)ap_own, &me)) return 0;
    for (int i = 0; i < n; i++) {
        if (!dladdr((const char *)at[i] - 1, &d)) return 0;
        if (d.dli_fbase == me.dli_fbase) return 1;
        const char *s = d.dli_sname ? d.dli_sname : "";
        if (strcmp(s, "__exceptionPreprocess") && !strstr(s, "objc_exception_throw") && !strstr(s, "cxa_throw")
            && strncmp(s, "+[NSException raise", 19) && strncmp(s, "-[NSException raise", 19)) return 0;
    }
    return 0;
}
extern void ap_case(void);
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    ap_in = fopen(argv[1], "r"); ap_out = open(argv[2], O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (!ap_in || ap_out < 0) ap_quit("the case file could not be opened");
    alarm(SECONDS_LIMIT);
    while (fscanf(ap_in, "%ld", &ap_number) == 1) ap_case();
    return 0;
}
"""


# ------------------------------------------------------------------ the step that runs it

def death(code, said):
    """What ended the process inside the function, in words."""
    m = re.search(r"^(?:.*?/)?(source\.m|caller\.m):(\d+):\d+: runtime error: (.*)$", said, re.M)
    if m:
        return "stops with undefined behaviour: %s%s" % (m.group(3).strip()[:200],
                                                         " (line %s)" % m.group(2) if m.group(1) == SOURCE else "")
    m = re.search(r"ERROR: AddressSanitizer:? ([\w-]+)", said)
    if m:
        what = {"SEGV": "invalid memory access", "BUS": "invalid memory access", "FPE": "arithmetic error"}.get(m.group(1), m.group(1))
        return "stops with a memory error: %s" % what if m.group(1) != "stack-overflow" else "stops: the stack is exhausted"
    m = re.search(r"Assertion failed: .*|.*Assertion `.*' failed.*", said)
    if m:
        return "stops: %s" % m.group(0).strip()[:200]
    if code < 0:
        try:
            return "is stopped by %s" % signal.Signals(-code).name
        except ValueError:
            pass
    return "stops with status %d" % code


def run(path, clang):
    """The step that `command` starts: compiles, runs all cases, judges, prints the JSON line."""
    work = os.path.dirname(os.path.abspath(path))
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)

    def stop(why):
        sys.stderr.write("not tested: %s\n" % " ".join(why.split())[:280])
        return 3
    for name, text in (("unit.m", meta["unit"]), ("helpers.c", meta["helpers"].replace("SECONDS_LIMIT", str(SECONDS)))):
        with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
            fh.write(text)
    checks = ["-O0", "-g0", "-w", "-fno-sanitize-recover=all", "-fsanitize=undefined,address,float-cast-overflow"]
    language = ["-fobjc-arc"] if meta["objects"] else []
    steps = [[clang, "-c", "-O0", "-w", "-fsanitize=address", "helpers.c", "-o", "helpers.o"],
             [clang, "-c", "-x", "objective-c", "-Dmain=ap_user_main"] + checks + language + (["-fmodules"] if meta["modules"] else []) +
             ["unit.m", "-o", "unit.o"],
             [clang] + checks + ["unit.o", "helpers.o", "-o", "unit", "-lm"] + (["-framework", "Foundation"] if meta["objects"] else ["-ldl"] if not MAC else [])]
    for argv in steps:
        try:
            r = procs.call(argv, capture_output=True, text=True, errors="replace", timeout=BUILD_SECONDS, cwd=work, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            return stop("the file did not compile in %d seconds" % BUILD_SECONDS)
        if r.returncode != 0:
            wrong = [x for x in r.stderr.split("\n") if "error:" in x] or r.stderr.strip().split("\n")[-1:]
            return stop("the file does not compile: %s" % wrong[0])
    env = {k: v for k, v in os.environ.items() if not k.startswith(("DYLD_", "LD_", "ASAN_", "UBSAN_", "MallocS"))}
    env.update(ASAN_OPTIONS="detect_leaks=0:abort_on_error=0:exitcode=77:symbolize=0:redzone=256:detect_stack_use_after_return=1:"
                            "allocator_may_return_null=1:max_allocation_size_mb=2048",
               UBSAN_OPTIONS="halt_on_error=1:exitcode=77:symbolize=0:print_stacktrace=0")

    def execute(only):
        log, given = os.path.join(work, "log"), os.path.join(work, "cases")
        with open(given, "w") as fh:
            fh.write("".join("%s %s\n" % (i, t) for i, t in meta["tokens"].items() if only is None or i == str(only)))
        if os.path.exists(log):
            os.remove(log)
        try:
            r = procs.call([os.path.join(work, "unit"), given, log], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                               timeout=SECONDS + 15, cwd=work, stdin=subprocess.DEVNULL, env=env)
            code, said = r.returncode, r.stderr.decode("utf-8", "replace")
        except subprocess.TimeoutExpired:
            code, said = -signal.SIGALRM, ""
        told = [x for x in said.split("\n") if x.startswith("not tested:")]
        if code == 3 and told:
            return None, told[-1][len("not tested:"):].strip()
        rows, last = [], None
        for x in read_rows(log):
            last = "returned" if "mark" in x else "row"
            if "mark" not in x:
                rows.append(x)
        if code != 0:
            if len(rows) % 2 == 0:
                return None, "the test program ended outside the function: %s" % death(code, said)
            end = {"i": rows[-1]["i"], "st": "err", "msg": death(code, said)}
            if code == -signal.SIGALRM:
                end = {"i": rows[-1]["i"], "st": "stop", "msg": "a call did not finish in %d seconds" % SECONDS}
            elif last == "returned":
                end = {"i": rows[-1]["i"], "st": "stop", "msg": "the result could not be read: %s" % death(code, said)}
            rows.append(end)
        elif len(rows) != 2 * (1 if only is not None else len(meta["tokens"])):
            return None, "the test program ended before its last case"
        return rows, None
    return settle(meta, execute)


LANGUAGE = ObjectiveC()
