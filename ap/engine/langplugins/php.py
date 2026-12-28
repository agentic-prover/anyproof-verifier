"""PHP 8, tested against its contract (no proof method here).

What is run. Two files: the user's file unchanged (`unit_src.php`) and a harness of its own
(`unit.php`, `declare(strict_types=1)`, everything in the namespace `ApHarnessNs`, every library
name written with a leading backslash). The harness loads the file once and calls the function on
every generated case in that one `php` process. PHP is started with `-n` (no php.ini) and its own
settings: `open_basedir` is the work folder, process and file functions are disabled, memory is
PHP's default 128M.

What is called. A function declared at the top level of the file (in its namespace, if it has
one), or a `public static` method of a top-level class or enum. Parameters need a declared scalar
type (`int`, `bool`, `string`, `float`), or `array` with the element type in the comment above
(`@param int[] $xs`); an undeclared parameter takes its type from `@param` too. A parameter taken
by reference (`array &$xs`) is passed a variable, and `old(xs)` is its value at entry. Before the
first call the harness checks with PHP's own reflection that the function it is about to call is
defined by the file, with exactly the parameters that were read.

How a clause is evaluated. Not on PHP values: every `int` becomes an exact integer (a decimal
string handled by bcmath), every list a fresh list of such values. So `+ - *` in a clause are
exact where PHP's `int` silently becomes a `float` at 64 bits: `result == a * a * a` is false
when the function returns the rounded float, and when the function declares `: int` PHP itself
raises a TypeError for the float, which is a failure. A clause whose evaluation fails (an index
outside a list, a division by zero, values of kinds that do not compare, the length of a string
that is not ASCII) is neither true nor false for that case: it is not counted as held. `ran`
counts the cases on which the function returned and no clause was false; `held` counts, per
clause, the cases on which it was true.

What counts as a failure (clause -1). Any `Error` of the engine or the library in the call
(TypeError, DivisionByZeroError, ArithmeticError, ValueError, UnhandledMatchError, a call on
null, the call stack limit); a warning or notice (undefined array key, undefined variable, array
to string conversion ...): the handler records the first one and lets the function go on exactly
as it does without a handler, so the run is the real one, and the case is then reported with that
warning; an exception thrown by library code (other than InvalidArgumentException and
DomainException); and the memory limit, which is how unbounded recursion ends in PHP (userland
calls do not use the C stack). What the file's own code throws with `new` (an
InvalidArgumentException, a DomainException, any other exception, and also an Error such as
`throw new \\ValueError`) is the function declining the input: neither a failure nor counted.
Deprecation notices are ignored.
"""
import ast
import os
import re

from ..langtest import Language, Unreadable

SPLIT = "//ap-harness-split-5d21c8e7\n"
SCALARS = {"int": "int", "integer": "int", "bool": "bool", "boolean": "bool", "string": "str", "float": "float",
           "double": "float"}
DECLARED = {"int", "bool", "string", "float"}        # what PHP itself accepts as a scalar parameter type
MODIFIERS = ("public", "protected", "private", "static", "abstract", "final", "readonly", "var")
NAME = r"[A-Za-z_\x80-\xff][\w\x80-\xff]*"
WORD = re.compile(r"[A-Za-z_\\\x80-\xff][\w\\\x80-\xff]*")
FUNCTION = re.compile(r"function\s*(&\s*)?(%s)\s*\(" % NAME)
CLASS = re.compile(r"((?:(?:abstract|final|readonly)\s+)*)(class|interface|trait|enum)\s+(%s)" % NAME, re.I)
SPACE = re.compile(r"namespace\s*([\w\\\x80-\xff]*)\s*([;{])", re.I)
STRICT = re.compile(r"declare\s*\(\s*strict_types\s*=\s*[01]\s*\)\s*;", re.I)
PARAM = re.compile(r"^(?P<type>[^$&=]*?)\s*(?P<ref>&\s*)?(?P<rest>\.\.\.\s*)?\$(?P<name>%s)\s*(?P<default>=.*)?$" % NAME, re.S)

# functions that are switched off in the php process itself, whatever the file looks like
DISABLED = (
    "exec,system,shell_exec,passthru,popen,proc_open,proc_nice,proc_terminate,pcntl_exec,pcntl_fork,mail,putenv,dl,"
    "fsockopen,pfsockopen,stream_socket_client,stream_socket_server,stream_socket_pair,socket_create,curl_init,"
    "curl_exec,curl_multi_exec,fopen,tmpfile,tempnam,file_put_contents,file_get_contents,file,readfile,unlink,rmdir,"
    "mkdir,rename,copy,touch,chmod,chown,chgrp,link,symlink,opendir,scandir,glob,dir,parse_ini_file,"
    "move_uploaded_file,highlight_file,show_source,php_strip_whitespace,error_log,syslog,openlog,apache_setenv,"
    "posix_kill,posix_mkfifo,posix_setuid,posix_setgid,ini_set,ini_alter,ini_restore,set_include_path,"
    "spl_autoload_register,get_cfg_var,getenv,gethostbyname,gethostbyaddr,gethostname,dns_get_record,header,"
    "setcookie,sleep,usleep,time_nanosleep,time_sleep_until")


def _calls(*names, quoted=False):
    """A call of one of the functions; with `quoted`, also its name as a string (a callable
    handed to array_map)."""
    alt = "|".join(names)
    if quoted:
        return r"(?i)(?:\b(?:%s)\s*\(|['\"]\\?(?:%s)['\"])" % (alt, alt)
    return r"(?i)\b(?:%s)\s*\(" % alt


def mask(text):
    """(`text` with comments, strings and what is outside <?php ... ?> blanked, positions kept;
    the offset just after the opening tag or None; the first offset of text outside PHP or None;
    the first offset of a shell command in backticks or None)."""
    out, n = list(text), len(text)
    shell = None

    def blank(a, b):
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "
    m = re.match(r"\ufeff?<\?php(?=\s|$)", text)
    if not m:
        return text, None, 0, None
    blank(0, m.end())
    start, i, outside = m.end(), m.end(), None
    while i < n:
        ch, two = text[i], text[i:i + 2]
        if two == "//" or (ch == "#" and two != "#["):
            j = text.find("\n", i)
            j = n if j < 0 else j
            close = text.find("?>", i, j)           # a one-line comment ends at a closing tag too
            j = close if close >= 0 else j
            blank(i, j)
            i = j
        elif two == "/*":
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            blank(i, j)
            i = j
        elif ch == "'":
            j = i + 1
            while j < n and text[j] != "'":
                j += 2 if text[j] == "\\" else 1
            blank(i, j + 1)
            i = j + 1
        elif ch in '"`':
            if ch == "`" and shell is None:
                shell = i
            j = i + 1
            while j < n and text[j] != ch:
                if text[j] == "\\":
                    j += 2
                elif text[j:j + 2] in ("{$", "${"):     # an interpolated expression may hold quotes of its own
                    depth, j = 1, j + 2
                    while j < n and depth:
                        if text[j] in "'\"":
                            q, j = text[j], j + 1
                            while j < n and text[j] != q:
                                j += 2 if text[j] == "\\" else 1
                        elif text[j] == "{":
                            depth += 1
                        elif text[j] == "}":
                            depth -= 1
                        j += 1
                else:
                    j += 1
            blank(i, j + 1)
            i = j + 1
        elif text.startswith("<<<", i):
            h = re.compile(r"<<<[ \t]*(['\"]?)(%s)\1[ \t]*\r?\n" % NAME).match(text, i)
            if not h:
                i += 3
                continue
            end = re.compile(r"^[ \t]*%s\b" % re.escape(h.group(2)), re.M).search(text, h.end())
            j = end.end() if end else n
            blank(i, j)
            i = j
        elif two == "?>":
            j = text.find("<?php", i + 2)
            if outside is None and text[i + 2:n if j < 0 else j].strip():
                outside = i
            j = n if j < 0 else j + 5
            blank(i, j)
            i = j
        else:
            i += 1
    return "".join(out), start, outside, shell


def close_of(code, i):
    """The offset just after the bracket that closes the one at `i`."""
    depth, n = 0, len(code)
    while i < n:
        if code[i] in "([{":
            depth += 1
        elif code[i] in ")]}":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return n


def end_of_statement(code, i, only_semicolon=False):
    """The offset just after the statement that starts at `i`: after its `;`, or after the block
    that ends it."""
    depth, n = 0, len(code)
    while i < n:
        c = code[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            if depth == 0:
                return i            # the end of what encloses the statement
            depth -= 1
            if depth == 0 and c == "}" and not only_semicolon:
                return i + 1
        elif c == ";" and depth == 0:
            return i + 1
        i += 1
    return n


def split_top(text):
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append((start, i))
            start = i + 1
    parts.append((start, len(text)))
    return [(a, b) for a, b in parts if text[a:b].strip()]


def php_string(s):
    if all(" " <= ch <= "~" and ch not in "\\'" for ch in s):
        return "'%s'" % s
    out = []
    for ch in s:
        if ch in '\\"$':
            out.append("\\" + ch)
        elif " " <= ch <= "~":
            out.append(ch)
        elif 0xD800 <= ord(ch) <= 0xDFFF:
            raise Unreadable("a string that is not text")
        else:
            out.append("\\u{%X}" % ord(ch))
    return '"%s"' % "".join(out)


def php_float(v):
    if v != v or v in (float("inf"), float("-inf")):
        raise Unreadable("a number that is not finite")
    t = repr(float(v))
    return t if not t.startswith("-") else "(%s)" % t


def value(v, kind):
    """The PHP expression for a case value of exactly the declared type."""
    if kind == "bool":
        return "true" if v else "false"
    if kind == "int":
        if type(v) is not int or not -(2 ** 63) <= v < 2 ** 63:
            raise Unreadable("a value that is not a PHP int (64 bits)")
        if v == -(2 ** 63):
            return "(-9223372036854775807 - 1)"     # the literal itself would be read as a float
        return "%d" % v if v >= 0 else "(%d)" % v
    if kind == "float":
        return php_float(v)
    if kind == "str":
        return php_string(v)
    return "[%s]" % ", ".join(value(x, kind[5:]) for x in v)


class Php(Language):
    name = "php"
    suffixes = (".php",)
    needs = ("php",)
    file = "unit.php"
    int_range = (-(2 ** 31), 2 ** 31 - 1)       # PHP's int has 64 bits; generated values stay within 32
    # Nothing that reaches outside the function, depends on the moment or on chance, keeps state
    # between calls, or changes how the harness runs, is run on generated inputs. The patterns are
    # applied to the whole text, comments included: a refusal too many is safe. Code at the top
    # level of the file (an `echo`, an assignment, a call) is found by the reader and refused too.
    refuse = (
        r"(?i)\b(?:include|require)(?:_once)?\s*(?:\(|['\"$]|__DIR__|[A-Za-z_\\]+\s*[.;(])",
        r"\$_(?:GET|POST|COOKIE|REQUEST|SERVER|SESSION|FILES|ENV)\b", r"\$GLOBALS\b", r"\$arg[vc]\b",
        r"\$http_response_header\b", r"\$php_errormsg\b",
        r"(?i)\bglobal\s+\$",
        # a static variable or a static property: the answer could depend on earlier calls
        r"(?i)\bstatic\s+(?!function\b|fn\b)[^;(){}=]*\$",
        r"(?i)\beval\s*\(",
        _calls(r"exec", r"system", r"shell_exec", r"passthru", r"popen", r"proc_\w+", r"pcntl_\w+", r"posix_\w+", quoted=True),
        _calls(r"f(?:open|close|read|write|gets|getc|puts|putcsv|getcsv|scanf|passthru|flush|seek|tell|truncate|stat|lock|eof)",
               r"file\w*", r"readfile", r"unlink", r"rename", r"copy", r"mkdir", r"rmdir", r"opendir", r"readdir",
               r"closedir", r"rewinddir", r"scandir", r"glob", r"dir", r"tempnam", r"tmpfile", r"touch", r"ch(?:mod|own|grp|dir|root)",
               r"is_(?:file|dir|link|readable|writ(?:e)?able|executable|uploaded_file)", r"realpath", r"getcwd",
               r"l?stat", r"symlink", r"link", r"readlink", r"rewind", r"parse_ini_\w+", r"move_uploaded_file",
               r"disk_\w+", r"umask", r"clearstatcache", r"highlight_\w+",
               r"show_source", r"php_strip_whitespace", r"simplexml_load_file", r"hash_file", r"md5_file", r"sha1_file",
               r"stream_\w+", r"socket_\w+", r"curl_\w+", r"p?fsockopen", r"ftp_\w+", r"mysqli?_\w+", r"pg_\w+",
               r"sqlite\w*", r"dns_\w+", r"gethost\w+", r"getmx\w*", r"checkdnsrr", r"getprotoby\w+", r"getservby\w+",
               r"mail", r"header\w*", r"setcookie", r"setrawcookie", r"session_\w+", r"http_\w+", r"syslog", r"openlog",
               r"error_log"),
        r"(?i)\b(?:SplFileObject|SplFileInfo|SplTempFileObject|\w*DirectoryIterator|FilesystemIterator|GlobIterator|PDO\w*|"
        r"mysqli|SQLite3|SoapClient|XMLReader|XMLWriter|DOMDocument|SimpleXMLElement|Phar\w*|ZipArchive|finfo|CURLFile)\b",
        r"(?i)\b(?:php|phar|glob|zlib|compress\.\w+|expect|ssh2\.\w+)://", r"\bSTD(?:IN|OUT|ERR)\b",
        _calls(r"mt_s?rand", r"s?rand", r"random_\w+", r"lcg_value", r"uniqid", r"shuffle", r"str_shuffle", r"array_rand",
               r"(?:mt_)?getrandmax", r"openssl_\w+", r"password_hash", r"crypt", quoted=True),
        r"(?i)\bRandom\\", r"(?i)\bRandomizer\b",
        _calls(r"time", r"microtime", r"hrtime", r"date", r"gmdate", r"idate", r"mktime", r"gmmktime", r"strtotime",
               r"getdate", r"localtime", r"gettimeofday", r"checkdate", r"date_\w+", r"timezone_\w+", r"(?:gm)?strftime",
               r"u?sleep", r"time_\w+", r"set_time_limit", r"easter_\w+", r"cal_\w+", r"jdtounix", r"unixtojd"),
        r"(?i)\b(?:DateTime\w*|DateInterval|DatePeriod|DateTimeZone|IntlDateFormatter|IntlCalendar)\b",
        _calls(r"getenv", r"putenv", r"ini_\w+", r"get_cfg_var", r"php_uname", r"phpversion", r"php_sapi_name",
               r"php_ini_\w+", r"phpinfo", r"sys_get\w+", r"getmy\w+", r"get_current_user", r"getlastmod", r"getopt",
               r"getrusage", r"memory_\w+", r"gc_\w+", r"setlocale", r"localeconv", r"nl_langinfo", r"locale_\w+",
               r"error_reporting", r"set_error_handler", r"set_exception_handler", r"restore_\w+_handler",
               r"register_shutdown_function", r"register_tick_function", r"trigger_error", r"user_error", r"ob_\w+",
               r"flush", r"output_\w+", r"spl_object_(?:id|hash)", r"spl_autoload\w*", r"set_include_path",
               r"get_include_path", r"extension_loaded", r"get_loaded_extensions", r"dl", r"opcache_\w+",
               r"debug_\w*backtrace", r"error_get_last", r"error_clear_last", r"connection_\w+", r"ignore_user_abort",
               r"mb_internal_encoding", r"mb_substitute_character", r"mb_language", r"mb_regex_\w+",
               r"bcscale", r"assert_options", r"libxml_\w+", r"iconv_set_encoding"),
        r"(?i)\b(?:exit|die)\s*[(;]", r"(?i)\b__halt_compiler\b", r"(?i)\bdeclare\s*\(\s*ticks\b",
        r"\bPHP_(?:OS\w*|BINARY|SAPI|BINDIR|PREFIX|EXTENSION_DIR|CONFIG_\w+|SHLIB_SUFFIX|DATADIR|LIBDIR|MANDIR|SYSCONFDIR)\b",
        r"\b__(?:FILE|DIR)__\b",
        # reflection, names made at run time, code from text
        r"(?i)\bReflect\w*", r"\$\$", r"\$\{",
        _calls(r"call_user_func\w*", r"forward_static_call\w*", r"func_get_args?", r"func_num_args", r"get_defined_\w+",
               r"parse_str", r"define", r"create_function",
               r"(?:function|class|method|property|interface|trait|enum)_exists", r"get_class_\w+", r"get_object_vars",
               r"get_declared_\w+", r"class_alias", r"unserialize", quoted=True),
        r"(?i)\bnew\s+\$", r"(?i)\$\w+\s*::", r"(?i)\b(?:FFI|Fiber|WeakMap|WeakReference)\b", r"(?i)\bClosure\s*::",
        r"(?i)\bparallel\\", r"(?i)\b(?:Thread|Worker|Threaded|Swoole\w*)\b",
        r"(?i)\b__(?:destruct|get|set|call|callStatic|wakeup|unserialize|set_state|autoload)\b",
        r"(?i)\bApHarnessNs\b",
    )

    # --- reading the source ------------------------------------------------------------
    def read(self, text):
        """(functions, why the whole file is not run or None)."""
        code, i, outside, shell = mask(text)
        if i is None:
            return [], "no <?php at its beginning"
        line = lambda at: text.count("\n", 0, at) + 1
        refused = None
        if shell is not None:
            refused = "a shell command in backticks (line %d)" % line(shell)
        elif outside is not None:
            refused = "text outside <?php ... ?> (line %d), which is output" % line(outside)
        # where the file itself makes an exception with `new`: {line: [class names]}
        news = {}
        for m in re.finditer(r"\bnew\s+\\?((?:%s\\)*%s)" % (NAME, NAME), code):
            news.setdefault(line(m.start()), []).append(m.group(1).split("\\")[-1].lower())
        out, space, braced, n = [], "", False, len(code)

        def one(at, start, owner, mods):
            """One function declaration at `at`; (record or None, offset after it)."""
            m = FUNCTION.match(code, at)
            if not m:
                return None, None
            close = close_of(code, m.end() - 1)
            inside = code[m.end():close - 1]
            tail = re.compile(r"\s*(?::\s*([^{;]+?))?\s*([{;])").match(code, close)
            if not tail:
                return None, close
            end = close_of(code, tail.end() - 1) if tail.group(2) == "{" else tail.end()
            if tail.group(2) == ";":
                return None, end                # no body: abstract, or a method of an interface
            params = []
            for a, b in split_top(inside):
                part = re.sub(r"^\s*(?:#\[[^\]]*\]\s*)*", "", inside[a:b]).strip()
                pm = PARAM.match(part)
                if not pm:
                    params.append((part[:30] or "a parameter", None))
                    continue
                pname, declared = pm.group("name"), " ".join(pm.group("type").split())
                promoted = re.match(r"^(?:(?:public|protected|private|readonly)\b\s*)+", declared, re.I)
                if promoted:
                    declared = declared[promoted.end():]
                doc = self.docblock(text, start, pname)
                if pm.group("default") or pm.group("rest") or pname == "result" or pname.lower() == "this":
                    kind_text = None            # a default value, a variadic parameter, a name the clauses use
                elif not declared:
                    kind_text = doc
                elif declared.lower() == "array":
                    kind_text = doc if doc and (self.kind(doc) or "").startswith("list:") else "array"
                elif declared.lower() in DECLARED:
                    kind_text = declared.lower()
                else:
                    kind_text = declared + " "  # a declared type no values are made for; never a known kind
                params.append((pname, kind_text))
            why = None
            if owner:
                word, cname = owner
                low = [w.lower() for w in mods]
                if word not in ("class", "enum"):
                    why = "this (a method of %s %s)" % ("an interface" if word == "interface" else "a " + word, cname)
                elif "static" not in low:
                    why = "this (an instance method)"
                elif "private" in low or "protected" in low:
                    why = "this (a method that is not public: the test program cannot call it)"
                elif "abstract" in low:
                    why = "this (an abstract method)"
            call = "\\" + "\\".join(x for x in (space, owner[1] if owner else None) if x)
            call = (call + "::" if owner else call.rstrip("\\") + "\\") + m.group(2)
            return {"name": m.group(2), "line": line(start), "params": params,
                    "ret": " ".join(tail.group(1).split()) if tail.group(1) else None, "_why": why,
                    "php": {"call": call, "class": call.split("::")[0].lstrip("\\") if owner else None}}, end

        while True:
            while i < n and code[i].isspace():
                i += 1
            if i >= n:
                break
            if code[i] == ";":
                i += 1
                continue
            if code[i] == "}" and braced:
                braced, space, i = False, "", i + 1
                continue
            start = i
            while code.startswith("#[", i):                     # attributes
                i = close_of(code, i + 1)
                while i < n and code[i].isspace():
                    i += 1
            m = WORD.match(code, i)
            word = m.group(0).lower() if m else ""
            if word == "namespace" and SPACE.match(code, i):
                s = SPACE.match(code, i)
                space, braced, i = s.group(1).strip("\\"), s.group(2) == "{", s.end()
                continue
            if word in ("use", "const"):
                i = end_of_statement(code, i, True)
                continue
            if word == "declare" and STRICT.match(code, i):
                i = STRICT.match(code, i).end()
                continue
            if word == "function":
                f, end = one(i, start, None, [])
                if end is not None:
                    if f:
                        out.append(f)
                    i = end
                    continue
            c = CLASS.match(code, i) if word in ("abstract", "final", "readonly", "class", "interface", "trait", "enum") else None
            if c:
                kind_word, cname = c.group(2).lower(), c.group(3)
                j = code.find("{", c.end())
                if j < 0:
                    break
                j += 1
                while True:                                     # the members
                    while j < n and (code[j].isspace() or code[j] == ";"):
                        j += 1
                    if j >= n or code[j] == "}":
                        j += 1
                        break
                    mstart, mods = j, []
                    while code.startswith("#[", j):
                        j = close_of(code, j + 1)
                        while j < n and code[j].isspace():
                            j += 1
                    while True:
                        w = WORD.match(code, j)
                        if not w or w.group(0).lower() not in MODIFIERS:
                            break
                        mods.append(w.group(0))
                        j = w.end()
                        while j < n and code[j].isspace():
                            j += 1
                    w = WORD.match(code, j)
                    if w and w.group(0).lower() == "function":
                        f, end = one(j, mstart, (kind_word, cname), mods)
                        if end is not None:
                            if f:
                                out.append(f)
                            j = end
                            continue
                    nxt = end_of_statement(code, j)
                    j = nxt if nxt > j else j + 1
                i = j
                continue
            # anything else is code that runs when the file is loaded
            if refused is None:
                shown = " ".join(text[start:start + 40].split())
                refused = "code outside functions (line %d: %s)" % (line(start), shown[:30])
            nxt = end_of_statement(code, i)
            i = nxt if nxt > i else i + 1
        seen = {}
        for f in out:
            seen[f["name"].lower()] = seen.get(f["name"].lower(), 0) + 1
        for f in out:
            why = f.pop("_why") or ("this (one name for two functions or methods of the file)"
                                    if seen[f["name"].lower()] > 1 else None)
            if why:                         # refused by the core: no values can be made for it
                f["params"] = [(why, None)] + f["params"]
            f["php"]["refused"] = refused
            f["php"]["news"] = news
        return out, refused

    def functions(self, text):
        return self.read(text)[0]

    @staticmethod
    def docblock(text, at, param):
        """The type from `@param type $name` in the comment lines directly above the function."""
        lead = text[:at].split("\n")[:-1]
        found = None
        while lead and re.match(r"^\s*(?:/\*|\*|//|#)", lead[-1]):
            row = lead.pop()
            m = re.search(r"@param\s+(\S+)\s+&?(?:\.\.\.)?\$%s(?![\w\x80-\xff])" % re.escape(param), row)
            if m:
                if found is not None:
                    return None             # declared twice: not guessed
                found = m.group(1)
        return found

    def kind(self, t):
        if not t or t.endswith(" "):        # the reader's mark for a declared type that is not a scalar
            return None
        t = t.strip()
        low = t.lower()
        if low in SCALARS:
            return SCALARS[low]
        if t.endswith("[]"):
            inner = self.kind(t[:-2])
            return "list:" + inner if inner else None
        m = re.match(r"^(?:list|array)<(?:int\s*,\s*)?(.+)>$", t, re.I)
        if m:
            inner = self.kind(m.group(1))
            return "list:" + inner if inner else None
        return None

    # --- printing clauses --------------------------------------------------------------
    def literal(self, v, kind):
        """A constant of a clause (case values are printed by `value`)."""
        if kind == "bool":
            return "true" if v else "false"
        if kind == "int":
            return "H::i('%d')" % v
        if kind == "float":
            return php_float(v)
        if kind == "str":
            return php_string(v)
        raise Unreadable("a constant of another kind")

    def expr(self, n, params, bound=(), old=False):
        """The clause as PHP over the clause view (see the module text): every value is handled
        by the helpers of the class H, every condition is taken through H::b."""
        go = lambda x, b=bound, o=old: self.expr(x, params, b, o)
        truth = lambda x, b=bound, o=old: "H::b(%s)" % self.expr(x, params, b, o)

        def loop(var, lo, hi, body, every):
            inner = bound + (var,)
            return "H::all(%s, %s, fn($ap_q%d_%s) => %s, %s)" % (
                lo, hi, len(inner) - 1, var, truth(body, inner), "true" if every else "false")
        if isinstance(n, ast.Constant):
            if type(n.value) in (bool, int, str, float):
                return self.literal(n.value, {bool: "bool", int: "int", str: "str", float: "float"}[type(n.value)])
            raise Unreadable("a constant of another kind")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return "$ap_q%d_%s" % (len(bound) - 1 - bound[::-1].index(n.id), n.id)
            if n.id == "result":
                return "$ap_result"
            if n.id in params:
                return "$ap_%s_%d" % ("o" if old else "p", params.index(n.id))
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(truth(v) for v in n.values)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % truth(n.operand)
            if isinstance(n.op, ast.USub):
                return "H::neg(%s)" % go(n.operand)
        if isinstance(n, ast.BinOp):
            a, b = go(n.left), go(n.right)
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                return "H::ar('%s', %s, %s)" % ({ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], a, b)
            if isinstance(n.op, ast.FloorDiv):
                return "H::fdiv(%s, %s)" % (a, b)
            if isinstance(n.op, ast.Mod):
                return "H::fmod(%s, %s)" % (a, b)
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                if isinstance(op, (ast.Eq, ast.NotEq)):
                    parts.append("(%sH::eq(%s, %s))" % ("!" if isinstance(op, ast.NotEq) else "", a, b))
                elif type(op) in (ast.Lt, ast.LtE, ast.Gt, ast.GtE):
                    parts.append("H::cmp(%s, %s, '%s')" % (a, b, {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}[type(op)]))
                else:
                    raise Unreadable("the comparison %s" % type(op).__name__)
            return "(%s)" % " && ".join(parts)
        if isinstance(n, ast.Subscript):
            if isinstance(n.slice, ast.Slice):
                raise Unreadable("a slice")
            return "H::at(%s, %s)" % (go(n.value), go(n.slice))
        if isinstance(n, ast.IfExp):
            return "(%s ? %s : %s)" % (truth(n.test), go(n.body), go(n.orelse))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                return "H::len(%s)" % go(a[0])
            if f == "old" and len(a) == 1:
                return self.expr(a[0], params, bound, True)
            if f == "implies" and len(a) == 2:
                return "(!%s || %s)" % (truth(a[0]), truth(a[1]))
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                return loop(a[0].id, go(a[1]), go(a[2]), a[3], f == "forall")
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range" and len(
                        g.iter.args) in (1, 2) and not g.iter.keywords:
                    lo = go(g.iter.args[0]) if len(g.iter.args) == 2 else self.literal(0, "int")
                    return loop(g.target.id, lo, go(g.iter.args[-1]), a[0].elt, f == "all")
                inner = bound + (g.target.id,)
                return "H::each(%s, fn($ap_q%d_%s) => %s, %s)" % (
                    go(g.iter), len(inner) - 1, g.target.id, truth(a[0].elt, inner), "true" if f == "all" else "false")
            if f == "abs" and len(a) == 1:
                return "H::abs(%s)" % go(a[0])
            if f in ("min", "max") and a:
                return "H::pick(%s, [%s])" % ("true" if f == "min" else "false", ", ".join(go(x) for x in a))
            if f in ("tdiv", "rem") and len(a) == 2:
                return "H::%s(%s, %s)" % (f, go(a[0]), go(a[1]))
        raise Unreadable("the form %s" % type(n).__name__)

    # --- the harness -------------------------------------------------------------------
    PRELUDE = r"""<?php
declare(strict_types=1);

namespace ApHarnessNs;

final class Bad extends \Exception {}

/** An exact integer of the clause language: a decimal string for bcmath. */
final class I
{
    public string $v;
    public function __construct(string $v) { $this->v = ($v === '-0' ? '0' : $v); }
}

/** A value the clause language has no kind for (an object, an array with keys). */
final class Other
{
    public mixed $v;
    public function __construct(mixed $v) { $this->v = $v; }
}

final class H
{
    public static int $cur = -1;
    public static bool $in = false;
    public static bool $done = false;
    public static ?string $warn = null;
    public static int $ran = 0;
    public static int $declined = 0;
    public static string $last = '';
    public static ?array $fail = null;
    public static array $held = [];
    public static string $src = '';
    public static array $news = [];
    public static ?string $spare = null;

    public static function i(string $s): I { return new I($s); }

    // the clause view of a PHP value: integers exact, lists as fresh lists
    public static function v(mixed $x, int $depth = 0): mixed
    {
        if (\is_int($x)) return new I((string)$x);
        if ($x === null || \is_float($x) || \is_bool($x) || \is_string($x)) return $x;
        if (\is_array($x) && \array_is_list($x)) {
            if ($depth > 60 || \count($x) > 2000000) throw new Bad('a list too large to compare');
            $o = [];
            foreach ($x as $y) $o[] = self::v($y, $depth + 1);
            return $o;
        }
        return new Other($x);
    }
    public static function b(mixed $x): bool
    {
        if (\is_bool($x)) return $x;
        throw new Bad('not a truth value');
    }
    private static function int(mixed $x): string
    {
        if ($x instanceof I) return $x->v;
        throw new Bad('not an integer');
    }
    private static function num(mixed $x): bool { return $x instanceof I || \is_float($x); }
    private static function f(mixed $x): float { return \is_float($x) ? $x : (float)$x->v; }
    public static function ar(string $op, mixed $a, mixed $b): mixed
    {
        if ($a instanceof I && $b instanceof I) {
            return new I($op === '+' ? \bcadd($a->v, $b->v, 0) : ($op === '-' ? \bcsub($a->v, $b->v, 0) : \bcmul($a->v, $b->v, 0)));
        }
        if (self::num($a) && self::num($b)) {
            $p = self::f($a); $q = self::f($b);
            return $op === '+' ? $p + $q : ($op === '-' ? $p - $q : $p * $q);
        }
        if ($op === '+' && \is_string($a) && \is_string($b)) return $a . $b;
        if ($op === '+' && \is_array($a) && \is_array($b)) return \array_merge($a, $b);
        throw new Bad('arithmetic on values that are not numbers');
    }
    public static function neg(mixed $a): mixed
    {
        if ($a instanceof I) return new I(\bcsub('0', $a->v, 0));
        if (\is_float($a)) return -$a;
        throw new Bad('not a number');
    }
    // -1, 0, 1, or null when the two do not compare (a NAN): then < <= > >= are all false
    private static function cmp3(mixed $a, mixed $b): ?int
    {
        if ($a instanceof I && $b instanceof I) return \bccomp($a->v, $b->v, 0);
        if (\is_float($a) && \is_float($b)) {
            if (\is_nan($a) || \is_nan($b)) return null;
            return $a < $b ? -1 : ($a > $b ? 1 : 0);
        }
        if ($a instanceof I && \is_float($b)) return self::mixed($a, $b);
        if (\is_float($a) && $b instanceof I) { $c = self::mixed($b, $a); return $c === null ? null : -$c; }
        if (\is_string($a) && \is_string($b)) { $c = \strcmp($a, $b); return $c < 0 ? -1 : ($c > 0 ? 1 : 0); }
        throw new Bad('values that have no order');
    }
    private static function mixed(I $a, float $d): ?int
    {
        if (\is_nan($d)) return null;
        if (\is_infinite($d)) return $d > 0 ? -1 : 1;
        $f = \floor($d);
        $whole = \sprintf('%.0F', $f);              // every digit of the float, which is a whole number
        if ($whole === '-0') $whole = '0';
        $c = \bccomp($a->v, $whole, 0);
        if ($c !== 0) return $c;
        return $f == $d ? 0 : -1;
    }
    public static function cmp(mixed $a, mixed $b, string $op): bool
    {
        $c = self::cmp3($a, $b);
        if ($c === null) return false;
        return $op === '<' ? $c < 0 : ($op === '<=' ? $c <= 0 : ($op === '>' ? $c > 0 : $c >= 0));
    }
    public static function eq(mixed $a, mixed $b): bool
    {
        if ($a instanceof Other || $b instanceof Other) throw new Bad('a value the clause language has no kind for');
        if ($a === null || $b === null) return $a === null && $b === null;
        if (self::num($a) && self::num($b)) return self::cmp3($a, $b) === 0;
        if ((\is_bool($a) && self::num($b)) || (\is_bool($b) && self::num($a))) throw new Bad('a truth value compared with a number');
        if (\is_bool($a) && \is_bool($b)) return $a === $b;
        if (\is_string($a) && \is_string($b)) return $a === $b;
        if (\is_array($a) && \is_array($b)) {
            if (\count($a) !== \count($b)) return false;
            foreach ($a as $k => $x) { if (!self::eq($x, $b[$k])) return false; }
            return true;
        }
        return false;
    }
    private static function ascii(string $s): string
    {
        // PHP counts bytes, the clause language characters: only where the two agree
        if (\preg_match('/[\x80-\xff]/', $s) === 1) throw new Bad('the length or an index of a string that is not ASCII');
        return $s;
    }
    public static function len(mixed $x): I
    {
        if (\is_string($x)) return new I((string)\strlen(self::ascii($x)));
        if (\is_array($x)) return new I((string)\count($x));
        throw new Bad('no length');
    }
    public static function at(mixed $x, mixed $i): mixed
    {
        $k = self::int($i);
        if (\is_string($x)) { self::ascii($x); $n = \strlen($x); }
        elseif (\is_array($x)) $n = \count($x);
        else throw new Bad('not indexable');
        if (\bccomp($k, '0', 0) < 0 || \bccomp($k, (string)$n, 0) >= 0) throw new Bad('a clause index outside the list');
        return $x[(int)$k];
    }
    public static function all(mixed $lo0, mixed $hi0, \Closure $f, bool $every): bool
    {
        $lo = self::int($lo0); $hi = self::int($hi0);
        if (\bccomp(\bcsub($hi, $lo, 0), '5000000', 0) > 0) throw new Bad('a range too long to go through');
        for ($k = $lo; \bccomp($k, $hi, 0) < 0; $k = \bcadd($k, '1', 0)) {
            if ($f(new I($k)) !== $every) return !$every;
        }
        return $every;
    }
    public static function each(mixed $xs, \Closure $f, bool $every): bool
    {
        if (\is_string($xs)) $xs = $xs === '' ? [] : \str_split(self::ascii($xs));
        if (!\is_array($xs)) throw new Bad('not a sequence');
        foreach ($xs as $y) { if ($f($y) !== $every) return !$every; }
        return $every;
    }
    public static function abs(mixed $a): mixed
    {
        if ($a instanceof I) return new I(\ltrim($a->v, '-'));
        if (\is_float($a)) return \abs($a);
        throw new Bad('not a number');
    }
    public static function pick(bool $least, array $items): mixed
    {
        if (\count($items) === 1 && \is_array($items[0])) $items = $items[0];
        if (\count($items) === 0) throw new Bad('the least or greatest of nothing');
        $best = $items[0];
        foreach ($items as $y) {
            $c = self::cmp3($y, $best);
            if ($c === null) throw new Bad('values that have no order');
            if ($least ? $c < 0 : $c > 0) $best = $y;
        }
        return $best;
    }
    private static function two(mixed $a, mixed $b): array
    {
        $x = self::int($a); $y = self::int($b);
        if ($y === '0') throw new Bad('a division by zero in a clause');
        return [$x, $y, \bcdiv($x, $y, 0), \bcmod($x, $y, 0)];    // bcmath rounds towards zero
    }
    public static function tdiv(mixed $a, mixed $b): I { return new I(self::two($a, $b)[2]); }
    public static function rem(mixed $a, mixed $b): I { return new I(self::two($a, $b)[3]); }
    public static function fdiv(mixed $a, mixed $b): I
    {
        [$x, $y, $q, $r] = self::two($a, $b);
        if (\bccomp($r, '0', 0) !== 0 && ((\bccomp($r, '0', 0) < 0) !== (\bccomp($y, '0', 0) < 0))) $q = \bcsub($q, '1', 0);
        return new I($q);
    }
    public static function fmod(mixed $a, mixed $b): I
    {
        [$x, $y, $q, $r] = self::two($a, $b);
        if (\bccomp($r, '0', 0) !== 0 && ((\bccomp($r, '0', 0) < 0) !== (\bccomp($y, '0', 0) < 0))) $r = \bcadd($r, $y, 0);
        return new I($r);
    }

    public static function show(mixed $x, int $depth = 0): string
    {
        if ($x === null) return 'null';
        if (\is_bool($x)) return $x ? 'true' : 'false';
        if (\is_int($x)) return (string)$x;
        if (\is_float($x)) return \is_nan($x) ? 'NAN' : (\is_infinite($x) ? ($x > 0 ? 'INF' : '-INF') : self::float($x));
        if (\is_string($x)) {
            $s = \json_encode($x, \JSON_UNESCAPED_SLASHES | \JSON_UNESCAPED_UNICODE | \JSON_INVALID_UTF8_SUBSTITUTE);
            return \is_string($s) ? $s : 'a string that cannot be shown';
        }
        if (\is_array($x)) {
            if ($depth > 8) return '[...]';
            $parts = []; $list = \array_is_list($x); $size = 0;
            foreach ($x as $k => $y) {
                $p = ($list ? '' : self::show($k) . ' => ') . self::show($y, $depth + 1);
                $size += \strlen($p);
                if ($size > 400) { $parts[] = '...'; break; }
                $parts[] = $p;
            }
            return '[' . \implode(', ', $parts) . ']';
        }
        return 'a value of type ' . \get_debug_type($x);
    }
    private static function float(float $x): string
    {
        // the shortest text that reads back as the same float, always with a point or an exponent
        $s = \json_encode($x, \JSON_PRESERVE_ZERO_FRACTION);
        return \is_string($s) ? $s : \sprintf('%.17G', $x);
    }
    public static function fail(int $case, int $clause, string $outcome): void
    {
        if (self::$fail !== null) return;
        if (\strlen($outcome) > 300) $outcome = \substr($outcome, 0, 300) . '...';
        self::$fail = ['case' => $case, 'clause' => $clause, 'outcome' => $outcome];
    }
    public static function emit(int $ran): void
    {
        \fwrite(\STDOUT, \json_encode(['ran' => $ran, 'failure' => self::$fail, 'held' => self::$held],
            \JSON_INVALID_UTF8_SUBSTITUTE | \JSON_PARTIAL_OUTPUT_ON_ERROR) . "\n");
    }
    public static function stop(int $code, string $why): never
    {
        self::$done = true;
        while (\ob_get_level() > 0) \ob_end_clean();
        \fwrite(\STDERR, 'not tested: ' . \substr(\str_replace(["\r", "\n"], ' ', $why), 0, 280) . "\n");
        exit($code);
    }
    private static function describe(\Throwable $e): string
    {
        $m = \trim(\explode("\n", $e->getMessage())[0]);
        $at = $e->getFile() === self::$src ? ' (line ' . $e->getLine() . ')' : '';
        return 'raises ' . \get_class($e) . ($m === '' ? '' : ': ' . $m) . $at;
    }
    // was the exception made by a `new` that the file itself wrote on that line?
    private static function own(\Throwable $e): bool
    {
        if ($e->getFile() !== self::$src) return false;
        $parts = \explode('\\', \get_class($e));
        return \in_array(\strtolower($parts[\count($parts) - 1]), self::$news[$e->getLine()] ?? [], true);
    }
    private static function library(\Throwable $e): bool
    {
        $t = $e->getTrace()[0] ?? null;
        if (!\is_array($t)) return false;
        try {
            if (isset($t['class'])) return (new \ReflectionClass($t['class']))->isInternal();
            if (isset($t['function']) && \function_exists($t['function'])) return (new \ReflectionFunction($t['function']))->isInternal();
        } catch (\Throwable $x) {
        }
        return false;
    }
    /** The failure an exception of the call stands for, or null when the function declined the input. */
    public static function fault(\Throwable $e): ?string
    {
        if (self::own($e)) return null;
        if ($e instanceof \Error) return self::describe($e);
        if ($e instanceof \InvalidArgumentException || $e instanceof \DomainException) return null;
        return self::library($e) ? self::describe($e) : null;
    }
    public static function handler(int $no, string $msg, string $file = '', int $line = 0): bool
    {
        if (!(\error_reporting() & $no)) return false;                      // silenced with @ by the code itself
        if ($no === \E_DEPRECATED || $no === \E_USER_DEPRECATED) return true;
        if (self::$in) {
            // recorded, and the function goes on exactly as it does without a handler
            if (self::$warn === null) {
                self::$warn = ($no === \E_NOTICE || $no === \E_USER_NOTICE ? 'notice: ' : 'warning: ') . $msg
                    . ($file === self::$src ? ' (line ' . $line . ')' : '');
            }
            return true;
        }
        throw new \ErrorException($msg, 0, $no, $file, $line);
    }
    public static function shutdown(): void
    {
        if (self::$done) return;
        self::$spare = null;
        $e = \error_get_last();
        $msg = \is_array($e) ? \trim(\explode("\n", (string)$e['message'])[0]) : '';
        while (\ob_get_level() > 0) \ob_end_clean();
        if (self::$in && \str_starts_with($msg, 'Allowed memory size')) {
            self::$fail = null;
            self::fail(self::$cur, -1, 'fatal error in the call: ' . $msg
                . ' (unbounded recursion or allocation; memory_limit is ' . \ini_get('memory_limit') . ', PHP\'s default)');
            self::$done = true;
            self::emit(self::$ran + 1);
            exit(0);
        }
        if (self::$in && \str_starts_with($msg, 'Maximum execution time')) {
            self::stop(4, 'a call did not end within @SECONDS@ seconds of processor time (generated input number ' . self::$cur . ')');
        }
        if (self::$in) {
            self::stop(5, 'the program ended inside a call' . ($msg === '' ? '' : ': ' . $msg));
        }
        self::stop(6, 'the test program ended abnormally' . ($msg === '' ? '' : ': ' . $msg));
    }
}
"""

    BODY = r"""
function ap_one(int $ap_i, array $ap_case): void
{
@TAKE@    try {
@VIEW@        if (!(@REQUIRES@)) return;
    } catch (\Throwable $ap_e) {
        return;
    }
    $ap_r = null;
    H::$warn = null;
    H::$cur = $ap_i;
    $ap_level = \ob_get_level();
    \ob_start();
    \set_time_limit(@SECONDS@);
    H::$in = true;
    try {
        $ap_r = @CALL@;
    } catch (\Throwable $ap_e) {
        H::$in = false;
        while (\ob_get_level() > $ap_level) \ob_end_clean();
        $ap_w = H::$warn ?? H::fault($ap_e);
        if ($ap_w !== null) {
            H::fail($ap_i, -1, $ap_w);
        } else {
            H::$declined++;
            H::$last = \get_class($ap_e);
        }
        return;
    }
    H::$in = false;
    while (\ob_get_level() > $ap_level) \ob_end_clean();
    \set_time_limit(0);
    if (H::$warn !== null) {
        H::fail($ap_i, -1, H::$warn);
        return;
    }
    try {
        $ap_result = H::v($ap_r);
@AFTER@    } catch (\Throwable $ap_e) {
        return;
    }
@CHECKS@    if (H::$fail === null) H::$ran++;
}

\set_error_handler([H::class, 'handler']);
\register_shutdown_function([H::class, 'shutdown']);
H::$spare = \str_repeat('x', 262144);
H::$held = [@ZEROS@];
H::$news = [@NEWS@];
H::$src = __DIR__ . \DIRECTORY_SEPARATOR . 'unit_src.php';
\ob_start();
try {
    require H::$src;
} catch (\Throwable $ap_e) {
    H::stop(3, 'the file could not be loaded: ' . \get_class($ap_e) . ': ' . $ap_e->getMessage() . ' (line ' . $ap_e->getLine() . ')');
}
unset($ap_e);

(static function (): void {
    try {
        $f = @REFLECT@;
    } catch (\Throwable $e) {
        H::stop(3, 'the function read at line @LINE@ is not defined when the file is loaded');
    }
    $names = [];
    $plain = true;
    foreach ($f->getParameters() as $p) {
        $names[] = $p->getName();
        if ($p->isOptional() || $p->isVariadic()) $plain = false;
    }
    if ($f->isInternal() || $f->getFileName() !== H::$src || $names !== [@NAMES@] || !$plain || $f->isGenerator()
        || ($f instanceof \ReflectionMethod && (!$f->isStatic() || !$f->isPublic() || $f->isAbstract()))) {
        H::stop(3, 'the function read at line @LINE@ is not a function of the file with exactly the parameters read');
    }
})();

(static function (): void {
    $cases = [
@CASES@
    ];
    $n = \count($cases);
    for ($i = 0; $i < $n && H::$fail === null && H::$ran < @WANTED@; $i++) {
        ap_one($i, $cases[$i]);
    }
    if (H::$fail === null && H::$ran === 0 && H::$declined > 0) {
        H::stop(7, 'the function threw ' . H::$last . ' itself on every input that satisfies the requires clauses');
    }
    H::$done = true;
    while (\ob_get_level() > 0) \ob_end_clean();
    H::emit(H::$ran + (H::$fail === null ? 0 : 1));
})();
"""

    CHECK = r"""    try {
        $ap_c = H::b(@CLAUSE@);
    } catch (\Throwable $ap_e) {
        $ap_c = null;           // not evaluable on this input: neither held nor failed
    }
    if ($ap_c === true) H::$held[@J@]++;
    elseif ($ap_c === false) H::fail($ap_i, @J@, H::show($ap_r));
"""

    SECONDS = 10

    def harness(self, source, fn, cases, kinds, requires, ensures):
        info = fn.get("php") or {}
        if info.get("refused"):
            raise Unreadable("not run on generated inputs: the file has %s" % info["refused"])
        names = [p for p, _ in fn["params"]]
        count = range(len(names))
        rows = ",\n".join("        [%s]" % ", ".join(value(v, k) for v, k in zip(case, kinds)) for case in cases)
        checks = "".join(re.sub(r"@([A-Z]+)@", lambda m, t={"CLAUSE": c, "J": str(j)}: t[m.group(1)], self.CHECK)
                         for j, c in enumerate(ensures))
        if info.get("class"):
            reflect = "new \\ReflectionMethod(%s, %s)" % (php_string(info["class"]), php_string(fn["name"]))
        else:
            reflect = "new \\ReflectionFunction(%s)" % php_string(info["call"].lstrip("\\"))
        table = {
            "TAKE": "".join("    $ap_a%d = $ap_case[%d];\n" % (i, i) for i in count),
            # the entry values, copied before the call (PHP arrays are values: the copy is the assignment)
            "VIEW": "".join("        $ap_o_%d = H::v($ap_a%d); $ap_p_%d = $ap_o_%d;\n" % (i, i, i, i) for i in count),
            "REQUIRES": " && ".join("H::b(%s)" % r for r in requires) or "true",
            "CALL": "%s(%s)" % (info["call"], ", ".join("$ap_a%d" % i for i in count)),
            "AFTER": "".join("        $ap_p_%d = H::v($ap_a%d);\n" % (i, i) for i in count),
            "CHECKS": checks, "ZEROS": ", ".join("0" for _ in ensures), "REFLECT": reflect,
            "LINE": str(fn["line"]), "NAMES": ", ".join(php_string(p) for p in names), "CASES": rows,
            "WANTED": str(max(1, len(cases) // 6)), "SECONDS": str(self.SECONDS),
            "NEWS": ", ".join("%d => [%s]" % (k, ", ".join(php_string(c) for c in sorted(set(v))))
                              for k, v in sorted((info.get("news") or {}).items()))}
        body = re.sub(r"@([A-Z]+)@", lambda m: table[m.group(1)], self.PRELUDE + self.BODY)   # one pass: clause text is never rescanned
        return source + ("" if source.endswith("\n") else "\n") + SPLIT + body

    def command(self, path, work):
        from ..backends import find_tool
        real = os.path.realpath(work)
        with open(path, encoding="utf-8") as fh:
            source, _, body = fh.read().rpartition(SPLIT)
        # the user's file as it is (its own `declare(strict_types=1)` must stay its first statement)
        for name, text in (("unit_src.php", source), ("unit.php", body)):
            with open(os.path.join(real, name), "w", encoding="utf-8") as fh:
                fh.write(text)
        return [([find_tool("php") or "php", "-n",
                  "-d", "display_errors=0", "-d", "log_errors=0", "-d", "html_errors=0", "-d", "error_reporting=-1",
                  "-d", "memory_limit=128M", "-d", "max_execution_time=0", "-d", "zend.assertions=1",
                  "-d", "open_basedir=" + real, "-d", "allow_url_fopen=0", "-d", "allow_url_include=0",
                  "-d", "disable_functions=" + DISABLED, "-d", "serialize_precision=-1", "-d", "precision=14",
                  "-d", "bcmath.scale=0", "-d", "date.timezone=UTC", "-d", "default_charset=UTF-8",
                  os.path.join(real, "unit.php")], 60)]

    def environment(self, work):
        env = Language.environment(self, work)
        for key in ("PHPRC", "PHP_INI_SCAN_DIR", "PHP_INI_DIR"):
            env.pop(key, None)
        return env


LANGUAGE = Php()
