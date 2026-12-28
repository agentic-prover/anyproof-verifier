"""C whose value the language does not fix, and code that is another one in another build."""
import os
import tempfile
import unittest

from ap.engine import project, state

NOT_FIXED = [
    'int f(int n){ int i=0; return g(i++, i++); }',
    'int f(int n){ int i=1; i = i++ + 2; return i; }',
    'int f(int n){ int a[3]={0}; int i=0; a[i]=i++; return a[0]; }',
    'int f(int n){ int a=0,b=0; return &a<&b; }',
    'int f(int n){ int a=0,b=0; int *p=&a; int *q=&b; return p>q; }',
    'int f(int n){ int a=0,b=0; return &a+1==&b; }',
    'int h(int*p){ return ++*p; }\nint f(int n){ int x=0; return h(&x)-h(&x); }',
    'int h(int*p){ return ++*p; }\nint f(int n){ int x=0; return g(x, h(&x)); }',
    'int f(int*a,int n){ return a[0]++ + a[1]; }',
    '#define SQ(x) ((x)*(x))\nint f(int n){ return SQ(n++); }',
    '#define N (k++)\nint f(int n){ int k=0; return N - N; }',
    'int f(int *a,int *b){ return a<b; }',
    'int f(int n){ int i=0; int a[2]={i++,i++}; return a[0]; }',
    'int f(int n){ return (n=1)+(n=2); }',
    'long f(int *a,int *b){ return a-b; }',
]
FIXED = [
    'int f(int n){ int i=0; i++; ++i; i+=2; return i; }',
    'int f(int*a,int n){ int s=0; for(int i=0;i<n;i++) s+=a[i]; return s; }',
    'int f(int*a,int n){ int*p=a; int*e=a+n; int s=0; while(p<e) s+=*p++; return s; }',
    'int f(int*a,int n){ int i=0; a[i++]=n; return i; }',
    'int h(int*p){ return *p; }\nint f(int n){ int x=0; return h(&x)-h(&x); }',
    'int h(int*p){ *p=3; return 1; }\nint f(int n){ int x=0; x=h(&x); return x; }',
    'int f(int n){ int i=0; return (i++ && i++) || i; }',
    'int f(int n){ int i=0; return i++ ? i : i+1; }',
    'int f(int*a,int n){ int t=a[0]; a[0]=a[1]; a[1]=t; return a[0]; }',
    'int f(int*a,int*b,int n){ return a==b || a==0; }',
    '#define MAX(a,b) ((a)>(b)?(a):(b))\nint f(int n){ return MAX(n,3); }',
    'int h(int*a,int n){ return a[n]; }\nint f(int*a,int n){ return a[0]+h(a,1); }',
    'int f(int*a,int n){ int i=0,j=n-1; while(i<j){ int t=a[i]; a[i++]=a[j]; a[j--]=t; } return 0; }',
    'int f(int*a,int n){ int*p=a+n; return (int)(p-a); }',
    'int f(int n){ int x = n, y = (x = 3, x + 1); return y; }',
    'int f(int n){ for(int i=0,j=3;i<j;i++,j--) n+=i; return n; }',
]
BUILDS = [
    "fn f(n: i32) -> i32 { if cfg!(debug_assertions) { 1 } else { 2 } }",
    "fn f(n: i32) -> i32 {\n    #[cfg(not(debug_assertions))]\n    return 2;\n    1\n}",
    "#[cfg(unix)]\nfn g() -> i32 { 1 }\n#[cfg(not(unix))]\nfn g() -> i32 { 2 }\nfn f(n: i32) -> i32 { g() }",
    "fn f(n: i32) -> i32 { if option_env!(\"HOME\").is_some() { 1 } else { 2 } }",
]


class Unfixed(unittest.TestCase):
    def test_what_c_leaves_open(self):
        for text in NOT_FIXED:
            with self.subTest(text):
                self.assertIsNotNone(state.reason(text, "c", "f"))

    def test_what_c_fixes(self):
        for text in FIXED:
            with self.subTest(text):
                self.assertIsNone(state.reason(text, "c", "f"))

    def test_builds(self):
        for text in BUILDS:
            with self.subTest(text):
                self.assertIsNotNone(state.reason(text, "rust", "f"))
        self.assertIsNone(state.reason("fn f(n: i32) -> i32 { n }\n#[cfg(test)]\nmod tests { #[test] fn t() { f(1); } }", "rust", "f"))

    def test_no_proof(self):
        g = "static int g(int a, int b) { return a - b; }\n// ensures: result == -1\n"
        one = "// ensures: result == 1\n"
        for name, text in (("a.c", g + NOT_FIXED[0]), ("a.cpp", g + NOT_FIXED[0]), ("a.c", one + NOT_FIXED[3]), ("a.rs", one + BUILDS[0]),
                           ("a.c", "// ensures: result >= 0\nint f(int n) {\n    return __COUNTER__;\n}\n"),
                           ("a.c", "// ensures: result == 0\nint f(int n) {\n    return __TIME__[7] == '9';\n}\n")):
            with self.subTest(text), tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, name), "w") as fh:
                    fh.write(text)
                for f in project.check_file(d, name, backend="hybrid", fresh=True)["functions"]:
                    if f["name"] == "f":
                        self.assertNotIn(f["status"], ("paths_proved", "tool_proved", "bounded_proof", "bounded_no_violation", "partly_proved"), f)


if __name__ == "__main__":
    unittest.main()
