"""No proof about a function whose result can be another one at the next call."""
import os
import tempfile
import unittest

from ap.engine import backends, project, state

KEEPS = [
    ("c", "static int k = 0;\nint f(int n) { k = k + 1; return k; }\n"),
    ("c", "int f(int n) { static int k = 0; k = k + 1; return k; }\n"),
    ("c", "int k = 5;\nint f(int n) { return k; }\n"),
    ("c", "extern const int k;\nint f(int n) { return k; }\n"),
    ("c", "static volatile int k = 5;\nint f(int n) { return k; }\n"),
    ("c", "static int k;\nstatic int g(void) { return ++k; }\nint f(int n) { return g(); }\n"),
    ("c", "static int k = 0;\n#define NEXT (++k)\nint f(int n) { return NEXT; }\n"),
    ("c", "static int t[2] = {1, 2};\nvoid s(int v) { t[0] = v; }\nint f(int n) { return t[0]; }\n"),
    ("c", "static int k = 1;\nvoid s(void) { int *p = &k; *p = 4; }\nint f(int n) { return k; }\n"),
    ("c", "static const int *p;\nint f(int n) { return p == 0; }\n"),
    ("cpp", "struct A { static int k; };\nint A::k = 0;\nint f(int n) { return ++A::k; }\n"),
    ("cpp", "namespace { int k = 0; }\nint f(int n) { return ++k; }\n"),
    ("rust", "static mut K: i32 = 0;\nfn f(n: i32) -> i32 { unsafe { K += 1; K } }\n"),
    ("rust", "use std::sync::atomic::*;\nstatic K: AtomicI32 = AtomicI32::new(0);\nfn f(n: i32) -> i32 { K.fetch_add(1, Ordering::SeqCst) }\n"),
    ("rust", "fn f(n: i32) -> i32 { static mut K: i32 = 0; unsafe { K += 1; K } }\n"),
    ("rust", "thread_local! { static K: std::cell::Cell<i32> = std::cell::Cell::new(0); }\n"
             "fn f(n: i32) -> i32 { K.with(|k| { k.set(k.get() + 1); k.get() }) }\n"),
    ("java", "class A { static int k = 0; static int f(int n) { k = k + 1; return k; } }\n"),
    ("java", "class A { static int k = 0; static int g() { return A.k++; } static int f(int n) { return g(); } }\n"),
    ("java", "class A { static final int[] T = {1}; static int f(int n) { T[0]++; return T[0]; } }\n"),
    ("java", "class A { static final int[] T = {1}; static void s(int[] x) { x[0]++; }\n static int f(int n) { s(T); return T[0]; } }\n"),
    ("java", "import java.util.*;\nclass A { static final List<Integer> L = new ArrayList<>();\n"
             " static int f(int n) { L.add(1); return L.size(); } }\n"),
]
FINE = [
    ("c", "static const int T[2] = {1, 2};\n#define K 3\nint f(int n) { return T[1] + K; }\n"),
    ("c", "static int k = 5;\nint f(int n) { return k == 5; }\n"),
    ("c", "static int k = 0;\nint g(void) { return ++k; }\nint f(int n) { return n; }\n"),
    ("c", "enum { A = 1 };\nint g(int);\nint f(int n) { int k = 0; k++; return k + A; /* static int z; */ }\n"),
    ("cpp", "constexpr int K = 4;\nint f(int n) { return K; }\n"),
    ("rust", "static T: [i32; 2] = [1, 2];\nconst K: i32 = 3;\nfn f(n: i32) -> i32 { T[0] + K }\n"),
    ("rust", "static S: &str = \"static mut\";\nfn f(n: i32) -> i32 { S.len() as i32 }\n"),
    ("java", "class A { static final int K = 3; static final int[] T = {1, 2}; int z = 0;\n"
             " static int f(int n) { return K + T[1] + T.length; } }\n"),
    ("java", "class A { static int k = 0; static int g() { return k++; } static int f(int n) { return n; } }\n"),
]


class State(unittest.TestCase):
    def test_a_debug_assert_that_changes_something(self):
        from ap.engine import state
        for bad, code in [(1, "debug_assert!({ x = 1; true });"), (1, "debug_assert!({ x += 1; true });"), (1, "debug_assert_eq!(v.pop(), None);"),
                          (1, "std::debug_assert!(g(b));"), (1, "debug_assert!(m!(b));"), (1, "debug_assert!(n![b]);"), (1, "debug_assert!(h::<i32>(b));"),
                          (0, 'debug_assert!(b > 0 && v.len() >= 2, "a = b");'), (0, "debug_assert!(b <= 3 || b != 4);"),
                          (0, "debug_assert!(matches!(b, 1..=3));"), (0, "debug_assert!(if b > 1 { v[0] == 1 } else { true });")]:
            with self.subTest(code):
                self.assertEqual(bool(bad), bool(state.reason("fn f(b: i32) -> i32 { let mut x = 0; %s x }" % code, "rust", "f")))

    def test_what_keeps_a_value(self):
        for lang, text in KEEPS:
            with self.subTest(text):
                self.assertIsNotNone(state.reason(text, lang, "f"))

    def test_what_does_not(self):
        for lang, text in FINE:
            with self.subTest(text):
                self.assertIsNone(state.reason(text, lang, "f"))

    def test_no_method_calls_it_proved(self):
        ends = {"c": "a.c", "cpp": "a.cpp", "rust": "a.rs", "java": "A.java"}
        for lang, text in (KEEPS[0], KEEPS[1], KEEPS[10], KEEPS[12], KEEPS[16]):
            at = text.index({"rust": "fn f(", "java": "static int f("}.get(lang, "int f("))
            text = text[:at] + "\n// ensures: result == 1\n" + text[at:]
            for tool in ["auto"] + [b.name for b, _ in backends.active(lang) if b.method != backends.TESTING]:
                with self.subTest(text, tool=tool), tempfile.TemporaryDirectory() as d:
                    with open(os.path.join(d, ends[lang]), "w") as fh:
                        fh.write(text)
                    got = project.check_file(d, ends[lang], backend=tool, fresh=True)["functions"]
                    for f in got:
                        self.assertNotIn(f["status"], ("paths_proved", "tool_proved", "bounded_proof", "bounded_no_violation", "partly_proved"), f)


if __name__ == "__main__":
    unittest.main()
