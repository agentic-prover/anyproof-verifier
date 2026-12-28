// Operation tracer for Rust integer code. The function is compiled with its
// integer types replaced by Int<W, S> and its integer literals by lit(..).
// Each value carries its concrete value in 128 bits and a reference into the
// trace. The meaning of Rust's operators on fixed-width integers, with
// overflow checks on, is stated here and nowhere else. Every comparison is a
// branch: its result is a real bool, fixed on the recorded path.
#[allow(dead_code, non_snake_case, unused)]
mod ap {
    use std::cell::RefCell;
    use std::cmp::Ordering;
    use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Rem, RemAssign, Sub, SubAssign};

    thread_local! { static EV: RefCell<Vec<String>> = RefCell::new(Vec::new()); static N: RefCell<i64> = RefCell::new(0); }

    #[derive(Clone, Copy)]
    pub enum Ref { In(i64), T(i64), C(i128), H(i64), Arr(i64), Len(i64) }
    impl Ref {
        fn json(&self) -> String {
            match self { Ref::In(k) => format!("{{\"in\":{}}}", k), Ref::T(k) => format!("{{\"t\":{}}}", k),
                         Ref::C(v) => format!("{{\"c\":{}}}", v), Ref::H(k) => format!("{{\"h\":{}}}", k),
                         Ref::Arr(k) => format!("{{\"in\":{},\"f\":\"arr\"}}", k),
                         Ref::Len(k) => format!("{{\"in\":{},\"f\":\"len\"}}", k) }
        }
    }
    fn event(e: String) {
        // A run too long to record is reported as such; the caller then runs the real function.
        let many = EV.with(|v| { v.borrow_mut().push(e); v.borrow().len() > 40000 });
        if many { EV.with(|v| v.borrow_mut().clear()); finish("{\"long\":1}".to_string()); }
    }
    fn op(name: &str, args: &[Ref]) -> Ref {
        let n = N.with(|n| { *n.borrow_mut() += 1; *n.borrow() });
        let a: Vec<String> = args.iter().map(|r| r.json()).collect();
        event(format!("[\"op\",{},\"{}\",[{}]]", n, name, a.join(",")));
        Ref::T(n)
    }
    fn wrap(w: u32, s: bool, a: Ref) -> Ref {
        let n = N.with(|n| { *n.borrow_mut() += 1; *n.borrow() });
        event(format!("[\"op\",{},\"wrap\",[{},{},{}]]", n, a.json(), w, s));
        Ref::T(n)
    }
    pub fn finish(outcome: String) -> ! {
        let all = EV.with(|v| v.borrow().join(","));
        println!("{{\"events\":[{}],\"outcome\":{}}}", all, outcome);
        std::process::exit(0)
    }
    pub fn install() {
        // An explicit panic of the function (panic!, assert!, unwrap) ends the path as a failure.
        std::panic::set_hook(Box::new(|_| finish("{\"fail\":\"panic\",\"line\":0}".to_string())));
    }
    fn check(cond: Ref, ok: bool, kind: &str) {
        event(format!("[\"chk\",{},{},\"{}\",0]", cond.json(), ok, kind));
        if !ok { finish(format!("{{\"fail\":\"{}\",\"line\":0}}", kind)); }
    }
    fn branch(cond: Ref, taken: bool) -> bool {
        event(format!("[\"br\",{},{},0]", cond.json(), taken));
        taken
    }

    #[derive(Clone, Copy)]
    pub struct Int<const W: u32, const S: bool> { pub c: i128, pub r: Ref }
    fn lo(w: u32, s: bool) -> i128 { if s { -(1i128 << (w - 1)) } else { 0 } }
    fn hi(w: u32, s: bool) -> i128 { if s { (1i128 << (w - 1)) - 1 } else { (1i128 << w) - 1 } }
    fn wrapv(w: u32, s: bool, v: i128) -> i128 {
        let m = 1i128 << w; let r = v.rem_euclid(m);
        if s && r >= m / 2 { r - m } else { r }
    }

    impl<const W: u32, const S: bool> Int<W, S> {
        fn checked(name: &str, a: Self, b: Self, v: i128) -> Self {
            let raw = op(name, &[a.r, b.r]);
            let inside = op("and", &[op("le", &[Ref::C(lo(W, S)), raw]), op("le", &[raw, Ref::C(hi(W, S))])]);
            check(inside, v >= lo(W, S) && v <= hi(W, S), "panic:overflow");
            Int { c: v, r: raw }
        }
        fn wrapped(name: &str, a: Self, b: Self, v: i128) -> Self {
            Int { c: wrapv(W, S, v), r: wrap(W, S, op(name, &[a.r, b.r])) }
        }
        fn divide(rem: bool, a: Self, b: Self) -> Self {
            check(op("ne", &[b.r, Ref::C(0)]), b.c != 0, "panic:division-by-zero");
            if S {
                let bad = op("and", &[op("eq", &[a.r, Ref::C(lo(W, S))]), op("eq", &[b.r, Ref::C(-1)])]);
                check(op("not", &[bad]), !(a.c == lo(W, S) && b.c == -1), "panic:overflow");
            }
            Int { c: if rem { a.c % b.c } else { a.c / b.c }, r: op(if rem { "trem" } else { "tdiv" }, &[a.r, b.r]) }
        }
        pub fn wrapping_add(self, o: Self) -> Self { Self::wrapped("add", self, o, self.c + o.c) }
        pub fn wrapping_sub(self, o: Self) -> Self { Self::wrapped("sub", self, o, self.c - o.c) }
        pub fn wrapping_mul(self, o: Self) -> Self { Self::wrapped("mul", self, o, self.c.wrapping_mul(o.c)) }
        pub fn abs(self) -> Self { if self < lit(0) { -self } else { self } }
        pub fn min(self, o: Self) -> Self { if self <= o { self } else { o } }
        pub fn max(self, o: Self) -> Self { if self >= o { self } else { o } }
    }
    /// An integer literal of the source, at the type its context requires.
    pub fn lit<const W: u32, const S: bool>(v: i128) -> Int<W, S> {
        if v < lo(W, S) || v > hi(W, S) { finish("{\"unsupported\":\"a literal outside its type\"}".to_string()); }
        Int { c: v, r: Ref::C(v) }
    }
    pub fn input<const W: u32, const S: bool>(k: i64, text: &str) -> Int<W, S> {
        Int { c: text.parse::<i128>().unwrap(), r: Ref::In(k) }
    }

    impl<const W: u32, const S: bool> Add for Int<W, S> { type Output = Self; fn add(self, o: Self) -> Self { Self::checked("add", self, o, self.c + o.c) } }
    impl<const W: u32, const S: bool> Sub for Int<W, S> { type Output = Self; fn sub(self, o: Self) -> Self { Self::checked("sub", self, o, self.c - o.c) } }
    impl<const W: u32, const S: bool> Mul for Int<W, S> { type Output = Self; fn mul(self, o: Self) -> Self { Self::checked("mul", self, o, self.c * o.c) } }
    impl<const W: u32, const S: bool> Div for Int<W, S> { type Output = Self; fn div(self, o: Self) -> Self { Self::divide(false, self, o) } }
    impl<const W: u32, const S: bool> Rem for Int<W, S> { type Output = Self; fn rem(self, o: Self) -> Self { Self::divide(true, self, o) } }
    impl<const W: u32, const S: bool> Neg for Int<W, S> { type Output = Self; fn neg(self) -> Self { lit::<W, S>(0) - self } }
    impl<const W: u32, const S: bool> AddAssign for Int<W, S> { fn add_assign(&mut self, o: Self) { *self = *self + o; } }
    impl<const W: u32, const S: bool> SubAssign for Int<W, S> { fn sub_assign(&mut self, o: Self) { *self = *self - o; } }
    impl<const W: u32, const S: bool> MulAssign for Int<W, S> { fn mul_assign(&mut self, o: Self) { *self = *self * o; } }
    impl<const W: u32, const S: bool> DivAssign for Int<W, S> { fn div_assign(&mut self, o: Self) { *self = *self / o; } }
    impl<const W: u32, const S: bool> RemAssign for Int<W, S> { fn rem_assign(&mut self, o: Self) { *self = *self % o; } }
    impl<const W: u32, const S: bool> PartialEq for Int<W, S> {
        fn eq(&self, o: &Self) -> bool { branch(op("eq", &[self.r, o.r]), self.c == o.c) }
    }
    impl<const W: u32, const S: bool> PartialOrd for Int<W, S> {
        fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
            Some(if self.lt(o) { Ordering::Less } else if self.eq(o) { Ordering::Equal } else { Ordering::Greater })
        }
        fn lt(&self, o: &Self) -> bool { branch(op("lt", &[self.r, o.r]), self.c < o.c) }
        fn le(&self, o: &Self) -> bool { branch(op("le", &[self.r, o.r]), self.c <= o.c) }
        fn gt(&self, o: &Self) -> bool { branch(op("gt", &[self.r, o.r]), self.c > o.c) }
        fn ge(&self, o: &Self) -> bool { branch(op("ge", &[self.r, o.r]), self.c >= o.c) }
    }

    // ---- slices and vectors of integers, read only: a length and elements, used by indexing.
    // An index outside the length is a panic and ends the path.
    pub struct Arr<const W: u32, const S: bool> { pub c: Vec<i128>, pub k: i64 }
    pub fn input_arr<const W: u32, const S: bool>(k: i64, text: &str) -> Arr<W, S> {
        // "n:v,v,v"
        let body = text.splitn(2, ':').nth(1).unwrap_or("");
        Arr { c: body.split(',').filter(|s| !s.is_empty()).map(|s| s.parse::<i128>().unwrap()).collect(), k }
    }
    impl<const W: u32, const S: bool> Arr<W, S> {
        pub fn len(&self) -> Int<64, false> {
            // Rust guarantees that no slice is longer than isize::MAX: known, not decided here
            event(format!("[\"know\",{},0,{}]", Ref::Len(self.k).json(), hi(64, true)));
            Int { c: self.c.len() as i128, r: Ref::Len(self.k) }
        }
        pub fn is_empty(&self) -> bool { branch(op("eq", &[Ref::Len(self.k), Ref::C(0)]), self.c.is_empty()) }
    }
    impl<const W: u32, const S: bool> std::ops::Index<Int<64, false>> for Arr<W, S> {
        type Output = Int<W, S>;
        fn index(&self, i: Int<64, false>) -> &Int<W, S> {
            let ok = i.c >= 0 && i.c < self.c.len() as i128;
            check(op("and", &[op("le", &[Ref::C(0), i.r]), op("lt", &[i.r, Ref::Len(self.k)])]), ok,
                  "panic:index-out-of-bounds");
            let r = op("sel", &[Ref::Arr(self.k), i.r]);
            // an element is a value of its type: this is known, not a decision of the function
            event(format!("[\"know\",{},{},{}]", r.json(), lo(W, S), hi(W, S)));
            // the element lives as long as the run: a short process, so it is never freed
            Box::leak(Box::new(Int { c: self.c[i.c as usize], r }))
        }
    }

    // ---- loop heads. The loops named in AP_CUTS are cut: every binding in scope is reported and
    // every mutable one is replaced by a new unknown within its type's range.
    pub type IDefault = Int<32, true>;
    pub fn one<const W: u32, const S: bool>() -> Int<W, S> { Int { c: 1, r: Ref::C(1) } }
    pub trait Cut { fn seen(&self, name: &str) -> String; fn havoc(&mut self, name: &str) -> String; }
    impl<const W: u32, const S: bool> Cut for Int<W, S> {
        fn seen(&self, name: &str) -> String { format!("\"{}\":[\"int\",{}]", name, self.r.json()) }
        fn havoc(&mut self, name: &str) -> String {
            let n = N.with(|n| { *n.borrow_mut() += 1; *n.borrow() });
            let old = self.r.json();
            self.r = Ref::H(n);
            format!("[{},\"int\",\"{}\",{},{},{}]", n, name, old, lo(W, S), hi(W, S))
        }
    }
    impl<const W: u32, const S: bool> Cut for &Arr<W, S> {
        // read only: the same array before and after the head, so there is nothing to report
        fn seen(&self, _name: &str) -> String { String::new() }
        fn havoc(&mut self, name: &str) -> String {
            finish(format!("{{\"unsupported\":\"the slice {} is rebound in a loop with an invariant\"}}", name))
        }
    }
    impl Cut for bool {
        fn seen(&self, name: &str) -> String { format!("\"{}\":[\"bool\",{{\"c\":{}}}]", name, self) }
        fn havoc(&mut self, name: &str) -> String {
            finish(format!("{{\"unsupported\":\"the bool {} changes in a loop with an invariant\"}}", name))
        }
    }
    pub fn cut(line: &str, fixed: &[(&str, &dyn Cut)], moved: &mut [(&str, &mut dyn Cut)]) {
        let wanted = std::env::var("AP_CUTS").unwrap_or_default();
        if !wanted.split(',').any(|x| x == &line[1..]) { return; }
        let mut seen: Vec<String> = fixed.iter().map(|(n, v)| v.seen(n)).collect();
        seen.extend(moved.iter().map(|(n, v)| v.seen(n)));
        seen.retain(|s| !s.is_empty());
        let fresh: Vec<String> = moved.iter_mut().map(|(n, v)| v.havoc(n)).collect();
        event(format!("[\"cut\",{},{{{}}}]", &line[1..], seen.join(",")));
        event(format!("[\"havoc\",{},[{}]]", &line[1..], fresh.join(",")));
    }

    pub trait Out { fn done(self) -> !; }
    impl<const W: u32, const S: bool> Out for Int<W, S> {
        fn done(self) -> ! { finish(format!("{{\"ret\":{},\"value\":{}}}", self.r.json(), self.c)) }
    }
    impl Out for bool { fn done(self) -> ! { finish(format!("{{\"ret\":{{\"c\":{}}},\"value\":{}}}", self, self)) } }
    impl Out for () { fn done(self) -> ! { finish("{\"ret\":null}".to_string()) } }
}
#[allow(unused_imports)]
use ap::lit;
