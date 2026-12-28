"""Ruby: contracts are tested, not proved.

Ruby has no type annotations, so the types of the parameters are read from YARD comments above
the function (`# @param xs [Array<Integer>]`). Only a top-level `def name(a, b)` with plain
required parameters is tested. The harness is written for Ruby 2.6 and later and uses nothing
outside the core library.

What a result means here:

- a case counts as run only when the real function returned and every `ensures` clause was
  evaluated and was exactly `true`;
- a clause whose evaluation raises (an index out of range, nil in arithmetic, a value that is
  not a boolean) is neither held nor failed. If a clause could not be evaluated on any case the
  whole run ends as not tested;
- a failure is run a second time, alone, in a fresh Ruby process before it is reported, so that
  a function that keeps state between calls cannot produce a failure its reported input does
  not have.
"""
import ast
import re

from ..langtest import Language, Unreadable

CORE = ("Integer|Float|Numeric|Rational|Complex|Array|String|Symbol|Hash|Range|Object|BasicObject|Module|Class|"
        "NilClass|TrueClass|FalseClass|Comparable|Enumerable|Enumerator|Proc|Method|Exception|StandardError|Marshal|"
        "Math|Struct|Kernel")
IDENT = re.compile(r"^[a-z_][A-Za-z0-9_]*$")
DEF = re.compile(r"^def[ \t]+([A-Za-z_]\w*[?!]?)(?=[ \t(;#]|$)", re.M)


def ruby_string(s):
    out = []
    for ch in s:
        if ch in '\\"#':
            out.append("\\" + ch)       # "#" escaped: no interpolation
        elif " " <= ch <= "~":
            out.append(ch)
        elif 0xD800 <= ord(ch) <= 0xDFFF:
            raise Unreadable("a string that is not text")
        else:
            out.append("\\u{%X}" % ord(ch))
    return '"%s"' % "".join(out)


def split_top(text):
    """The parts of a parameter list between commas that are not inside brackets."""
    parts, depth, cur = [], 0, ""
    for ch in text:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    return [p.strip() for p in parts if p.strip()]


class Ruby(Language):
    name = "ruby"
    suffixes = (".rb",)
    needs = ("ruby",)
    file = "unit.rb"
    int_range = (-(2 ** 31), 2 ** 31 - 1)
    # Nothing that reaches outside the function, that is random or timed, that replaces methods
    # while running, or that could collide with the harness, is run on generated inputs. The
    # patterns are words: one in a comment or a string refuses the file too.
    refuse = (
        r"\brequire(?:_relative)?\b", r"\bload\b", r"\bautoload\b", r"\bFile\b", r"\bIO\b", r"\bDir\b", r"\bKernel\b",
        r"`", r"%x\s*[\(\[\{<!/|]", r"\bsystem\b", r"\bexec\b", r"\bspawn\b", r"\bopen\b", r"\b\w*eval\b",
        r"\b(?:public_send|__send__|send)\b", r"\bObjectSpace\b", r"\bENV\b", r"\bARG[VF]\b", r"\bTime\b",
        r"\bDate(?:Time)?\b", r"\bs?rand\b", r"\bRandom\b", r"\b(?:shuffle|sample)\b", r"\bobject_id\b", r"\bThread\b",
        r"\bfork\b", r"\bProcess\b", r"\bSignal\b", r"\btrap\b", r"\bsleep\b", r"\bgets\b", r"\breadlines?\b",
        r"\$std(?:in|out|err)\b", r"\bSTD(?:IN|OUT|ERR)\b", r"\w*Socket\b", r"\bNet::", r"\bat_exit\b", r"\bexit!?",
        r"\babort\b", r"\bbinding\b", r"\b__END__\b", r"\bDATA\b", r"\bsyscall\b",
        r"\b(?:define_method|define_singleton_method|method_missing|alias_method|remove_method|undef_method|undef|alias)\b",
        r"\b(?:const_set|remove_const|instance_variable_set|class_variable_set|refine|prepend)\b",
        r"^\s*(?:class|module)\s+(?:::)?(?:%s)\b" % CORE,
        r"\b[Aa][Pp]_\w*", r"\bApH\b",
    )
    KINDS = {"Integer": "int", "Boolean": "bool", "true": "bool", "false": "bool", "String": "str", "Float": "float"}

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        """Every `def` that starts in the first column. Whether it really is a method of the
        top level, at that line, with exactly these parameters, is checked again by the harness
        with Ruby's own reflection."""
        out = []
        for m in DEF.finditer(text):
            rest = text[m.end():]
            head = rest.lstrip(" \t")
            if head.startswith("("):
                depth, end = 0, None
                for i, ch in enumerate(head):
                    if ch == "(":
                        depth += 1
                    elif ch == ")":
                        depth -= 1
                        if depth == 0:
                            end = i
                            break
                listed = head[1:end] if end is not None else head[1:].split("\n", 1)[0] + " ?"
            else:
                listed = head.split("\n", 1)[0]
                if listed.startswith(("=", "#", ";")):
                    listed = ""
                listed = listed.split(";", 1)[0]
            params = []
            for k, part in enumerate(split_top(listed)):
                if IDENT.match(part):
                    params.append((part, self.yard(text, m.start(), part)))
                else:           # a default value, a splat, a keyword or block parameter, a pattern
                    found = re.search(r"[A-Za-z_]\w*", part)
                    params.append((found.group(0) if found else "parameter %d" % (k + 1), None))
            out.append({"name": m.group(1), "line": text.count("\n", 0, m.start()) + 1, "params": params, "ret": None})
        return out

    @staticmethod
    def yard(text, at, param):
        """The type from `@param name [Type]` (or `@param [Type] name`) in the comment above."""
        lead = text[:at].split("\n")[:-1]
        found = None
        while lead and re.match(r"^\s*#", lead[-1]):
            row = lead.pop()
            m = (re.search(r"@param\s+%s\s+\[([^\]]*)\]" % re.escape(param), row)
                 or re.search(r"@param\s+\[([^\]]*)\]\s+%s(?![\w?!])" % re.escape(param), row))
            if m:
                if found is not None:
                    return None         # declared twice: not guessed
                found = m.group(1).strip()
        return found

    def kind(self, t):
        t = t.strip()
        if t in self.KINDS:
            return self.KINDS[t]
        m = re.match(r"^Array<(.+)>$", t)
        if m:
            inner = self.kind(m.group(1))
            return "list:" + inner if inner else None
        return None

    # --- printing values and clauses ---------------------------------------------------
    def literal(self, v, kind):
        if kind == "str":
            return ruby_string(v)
        if kind == "float" and (v != v or v in (float("inf"), float("-inf"))):
            raise Unreadable("a float that is not a number")
        return Language.literal(self, v, kind)

    def length(self, x):
        return "ApH.len(%s)" % x

    def index(self, x, i):
        # Ruby gives nil for an index out of range and counts a negative one from the end
        return "ApH.idx(%s, %s)" % (x, i)

    def forall(self, var, lo, hi, body, every=True):
        return "ApH.range(%s, %s).%s { |ap_q_%s| ApH.b(%s) }" % (lo, hi, "all?" if every else "any?", var, body)

    def each(self, var, xs, body, every=True):
        return "ApH.seq(%s).%s { |ap_q_%s| ApH.b(%s) }" % (xs, "all?" if every else "any?", var, body)

    def call(self, f, args):
        if f in ("fdiv", "fmod", "tdiv", "rem") and len(args) != 2 or f == "abs" and len(args) != 1 or not args:
            raise Unreadable("%s with %d arguments" % (f, len(args)))
        return "ApH.%s(%s)" % (f, ", ".join(args))

    def ternary(self, c, a, b):
        return "(ApH.b(%s) ? %s : %s)" % (c, a, b)

    def expr(self, n, params, bound=(), old=False):
        """Names are printed as the harness's own variables, so no name of the contract can meet
        a name of the program; a condition must be exactly true or false (in Ruby 0 and "" are
        true, in the clause language they are false)."""
        go = lambda x: self.expr(x, params, bound, old)
        if isinstance(n, ast.Name):
            if n.id in bound:
                return "ap_q_" + n.id
            if n.id == "result":
                return "ap_result"
            if n.id in params:
                return "ap_%s_%d" % ("o" if old else "v", params.index(n.id))
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join("ApH.b(%s)" % go(v) for v in n.values)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            return "(!ApH.b(%s))" % go(n.operand)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "implies" and len(n.args) == 2:
            return "(!ApH.b(%s) || ApH.b(%s))" % (go(n.args[0]), go(n.args[1]))
        return Language.expr(self, n, params, bound, old)

    # --- the harness -------------------------------------------------------------------
    PRELUDE = r"""
require 'rbconfig'
module ApH
  def self.b(v)
    return true if true.equal?(v)
    return false if false.equal?(v)
    raise TypeError, "a condition that is not true or false"
  end
  def self.len(x)
    raise TypeError, "no length" unless x.is_a?(Array) || x.is_a?(String)
    x.length
  end
  def self.idx(x, i)
    raise TypeError, "not indexable" unless (x.is_a?(Array) || x.is_a?(String)) && i.is_a?(Integer)
    raise IndexError, "index #{i} out of range" if i < 0 || i >= x.length
    x[i]
  end
  def self.range(lo, hi)
    raise TypeError, "range bounds" unless lo.is_a?(Integer) && hi.is_a?(Integer)
    (lo...hi)
  end
  def self.seq(x)
    return x if x.is_a?(Array)
    return x.chars if x.is_a?(String)
    raise TypeError, "not a sequence"
  end
  def self.num(a, b)
    raise TypeError, "not numbers" unless (a.is_a?(Integer) || a.is_a?(Float)) && (b.is_a?(Integer) || b.is_a?(Float))
    raise ZeroDivisionError, "divided by 0" if b == 0
    a.is_a?(Integer) && b.is_a?(Integer)
  end
  def self.fdiv(a, b)
    num(a, b) ? a / b : (a / b).floor.to_f
  end
  def self.fmod(a, b)
    num(a, b)
    a % b
  end
  def self.tdiv(a, b)
    raise TypeError, "not integers" unless num(a, b)
    (a - a.remainder(b)) / b
  end
  def self.rem(a, b)
    raise TypeError, "not integers" unless num(a, b)
    a.remainder(b)
  end
  def self.abs(a)
    raise TypeError, "not a number" unless a.is_a?(Integer) || a.is_a?(Float)
    a.abs
  end
  def self.pick(a)
    a = a[0] if a.length == 1 && a[0].is_a?(Array)
    raise ArgumentError, "of nothing" if a.empty?
    r = yield a
    raise ArgumentError, "not comparable" if r.nil?
    r
  end
  def self.min(*a)
    pick(a) { |x| x.min }
  end
  def self.max(*a)
    pick(a) { |x| x.max }
  end
  def self.show(v)
    s = begin; v.inspect; rescue StandardError; "a value that cannot be shown"; end
    s.length > 300 ? s[0, 300] + "..." : s
  end
  def self.js(s)
    s = s.to_s.dup.force_encoding("UTF-8").scrub("?")
    '"' + s.gsub(/[\\"\u0000-\u001f]/) { |c| c == "\\" ? "\\\\" : (c == '"' ? "\\\"" : format("\\u%04x", c.ord)) } + '"'
  end
  def self.stop(code, why)
    STDERR.puts("not tested: " + why)
    Kernel.exit!(code)
  end
end
"""

    BODY = r"""
ap_fn = begin; method(@NAME@.to_sym); rescue NameError; nil; end
ap_at = ap_fn ? ap_fn.source_location : nil
unless ap_fn && ap_fn.owner == Object && ap_at && ap_at[0] == __FILE__ && ap_at[1] == @LINE@ && ap_fn.parameters == [@PARAMS@]
  ApH.stop(3, "the method defined at line @LINE@ is not a top-level method with exactly the parameters read")
end
ap_seen = Array.new(@NE@, false)
ap_why = Array.new(@NE@, nil)
ap_one = lambda do |ap_i|
  ap_case = ap_cases[ap_i]
@TAKE@  begin
    next [:skip] unless ApH.b(@REQUIRES@)
  rescue StandardError, SystemStackError
    next [:skip]
  end
  ap_result = nil
  begin
    ap_result = ap_fn.call(@ARGS@)
  rescue NameError, TypeError, ZeroDivisionError, IndexError, FloatDomainError, SystemStackError => ap_e
    # raised by the interpreter on a fault of the function: a failure
    next [:fail, -1, ("raises #{ap_e.class}: #{ap_e.message}")[0, 300]]
  rescue StandardError => ap_e
    # ArgumentError and what the function raises itself: it declined this input
    next [:declined, ap_e.class.to_s]
  end
  ap_all = true
@CHECKS@  [ap_all ? :ok : :partial]
end

if ARGV[0]
  # the second run of one failing case, alone, in a fresh process
  ap_r = ap_one.call(ARGV[0].to_i)
  STDOUT.puts "AP_AGAIN #{ap_r[0]} #{ap_r[1]}"
  STDOUT.flush
  Kernel.exit!(0)
end

ap_ran = 0
ap_called = 0
ap_declined = 0
ap_last = nil
ap_fail = nil
ap_i = 0
while ap_i < ap_cases.length && ap_ran < @WANTED@
  ap_r = ap_one.call(ap_i)
  if ap_r[0] == :fail
    ap_fail = [ap_i, ap_r[1], ap_r[2]]
    break
  elsif ap_r[0] == :ok
    ap_ran += 1
    ap_called += 1
  elsif ap_r[0] == :partial
    ap_called += 1
  elsif ap_r[0] == :declined
    ap_declined += 1
    ap_last = ap_r[1]
  end
  ap_i += 1
end

if ap_fail
  ap_again = begin
    IO.popen([RbConfig.ruby, "--disable=gems", __FILE__, ap_fail[0].to_s], "r") { |io| io.read }
  rescue StandardError
    ""
  end
  ap_line = ap_again.to_s.split("\n").select { |l| l.start_with?("AP_AGAIN ") }.last
  unless ap_line == "AP_AGAIN fail #{ap_fail[1]}"
    ApH.stop(7, "a failure was not repeated when its input was run alone; the function keeps state between calls")
  end
  STDOUT.puts "{\"ran\": #{ap_ran + 1}, \"failure\": {\"case\": #{ap_fail[0]}, \"clause\": #{ap_fail[1]}, \"outcome\": #{ApH.js(ap_fail[2])}}}"
  STDOUT.flush
  Kernel.exit!(0)
end
if ap_called > 0 && ap_seen.include?(false)
  ap_j = ap_seen.index(false)
  ApH.stop(4, "ensures clause #{ap_j + 1} could not be evaluated on any input (#{ap_why[ap_j]})"[0, 126])
end
if ap_called == 0 && ap_declined > 0
  ApH.stop(5, "the function raised #{ap_last} on every input that satisfies the requires clauses")
end
if ap_called > 0 && ap_ran == 0
  ApH.stop(6, "on no input could every ensures clause be evaluated")
end
STDOUT.puts "{\"ran\": #{ap_ran}, \"failure\": null}"
STDOUT.flush
Kernel.exit!(0)
"""

    CHECK = r"""  begin
    ap_c = ApH.b(@CLAUSE@)
    ap_seen[@J@] = true
    next [:fail, @J@, ApH.show(ap_result)] unless ap_c
  rescue StandardError, SystemStackError => ap_e
    # not evaluable on this input: neither held nor failed
    ap_all = false
    ap_why[@J@] ||= "#{ap_e.class}: #{ap_e.message}"
  end
"""

    def harness(self, source, fn, cases, kinds, requires, ensures):
        params = [p for p, _ in fn["params"]]
        rows = ",\n".join("[%s]" % ", ".join(self.literal(v, k) for v, k in zip(case, kinds)) for case in cases)
        take = "".join("  ap_v_%d = Marshal.load(Marshal.dump(ap_case[%d])); ap_o_%d = Marshal.load(Marshal.dump(ap_case[%d]))\n"
                       % (i, i, i, i) for i in range(len(params)))
        checks = "".join(re.sub(r"@([A-Z]+)@", lambda m, t={"CLAUSE": c, "J": str(j)}: t[m.group(1)], self.CHECK)
                         for j, c in enumerate(ensures))
        table = {"NAME": ruby_string(fn["name"]), "LINE": str(fn["line"]),
                 "PARAMS": ", ".join("[:req, :%s]" % p for p in params), "NE": str(len(ensures)), "WANTED": "200",
                 "ARGS": ", ".join("ap_v_%d" % i for i in range(len(params))), "TAKE": take,
                 "REQUIRES": " && ".join("ApH.b(%s)" % r for r in requires) or "true", "CHECKS": checks}
        body = re.sub(r"@([A-Z]+)@", lambda m: table[m.group(1)], self.BODY)      # one pass: clause text is never rescanned
        # the source first and unchanged, so that its line numbers are those of the file
        return "%s\n%s\nap_cases = [\n%s\n]\n%s" % (source, self.PRELUDE, rows, body)

    def command(self, path, work):
        return [(["ruby", "--disable=gems", path], 30)]

    def environment(self, work):
        env = Language.environment(self, work)
        for key in ("RUBYOPT", "RUBYLIB", "GEM_HOME", "GEM_PATH", "BUNDLE_GEMFILE"):
            env.pop(key, None)
        return env


LANGUAGE = Ruby()
