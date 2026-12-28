// Written by AnyProof into its own copy of a crate, never into the project. It makes the inputs of a harness.
// Under Kani `apk` is Kani's library; in a real run it is a small reader of Kani's concrete values (see kani_project.py).
    pub extern crate std as aps;
    /// The longest slice, vector or string that is made.
    pub const S: usize = 4;
    // What was limited, as bits: 1 length, 2 private fields filled in one by one (nothing is left out, but the crate may never
    // make such a value), 4 one constructor or default only, 8 not shared with other code, 16 default format options,
    // 32 functions that change nothing.
    pub trait ApAny: Sized {
        const L: u32;
        fn ap_any() -> Self;
        fn ap_arr<const N: usize>() -> [Self; N] { aps::array::from_fn(|_| Self::ap_any()) }
    }
    pub fn ap_never() -> ! { apk::assume(false); loop {} }
    fn ap_len() -> usize { let n: usize = apk::any::<usize>(); apk::assume(n <= S); n }
    fn yes() -> bool { apk::any::<bool>() }
    fn leak<T>(x: T) -> &'static mut T { aps::boxed::Box::leak(aps::boxed::Box::new(x)) }

    macro_rules! ap_raw { ($($t:ident)*) => { $(impl ApAny for aps::primitive::$t {
        const L: u32 = 0;
        fn ap_any() -> Self { apk::any::<aps::primitive::$t>() }
        fn ap_arr<const N: usize>() -> [Self; N] { apk::any::<[aps::primitive::$t; N]>() }
    })* } }
    ap_raw!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize bool);
    impl ApAny for f32 { const L: u32 = 0; fn ap_any() -> Self { f32::from_bits(apk::any::<u32>()) } }
    impl ApAny for f64 { const L: u32 = 0; fn ap_any() -> Self { f64::from_bits(apk::any::<u64>()) } }
    impl ApAny for char { const L: u32 = 0; fn ap_any() -> Self {
        match char::from_u32(apk::any::<u32>()) { Some(c) => c, None => ap_never() } } }
    impl ApAny for () { const L: u32 = 0; fn ap_any() -> Self {} }
    macro_rules! ap_nonzero { ($($n:ident $t:ident)*) => { $(impl ApAny for aps::num::$n { const L: u32 = 0; fn ap_any() -> Self {
        match aps::num::$n::new(apk::any::<$t>()) { Some(c) => c, None => ap_never() } } })* } }
    ap_nonzero!(NonZeroU8 u8 NonZeroU16 u16 NonZeroU32 u32 NonZeroU64 u64 NonZeroU128 u128 NonZeroUsize usize
        NonZeroI8 i8 NonZeroI16 i16 NonZeroI32 i32 NonZeroI64 i64 NonZeroI128 i128 NonZeroIsize isize);
    macro_rules! ap_tuple { ($($t:ident)*) => { impl<$($t: ApAny),*> ApAny for ($($t,)*) {
        const L: u32 = 0 $(| $t::L)*; fn ap_any() -> Self { ($($t::ap_any(),)*) } } } }
    ap_tuple!(A); ap_tuple!(A B); ap_tuple!(A B C); ap_tuple!(A B C D); ap_tuple!(A B C D E); ap_tuple!(A B C D E F);
    impl<T: ApAny, const N: usize> ApAny for [T; N] { const L: u32 = T::L; fn ap_any() -> Self { T::ap_arr::<N>() } }
    impl<T: ApAny> ApAny for Option<T> { const L: u32 = T::L; fn ap_any() -> Self { if yes() { Some(T::ap_any()) } else { None } } }
    impl<T: ApAny, E: ApAny> ApAny for Result<T, E> { const L: u32 = T::L | E::L;
        fn ap_any() -> Self { if yes() { Ok(T::ap_any()) } else { Err(E::ap_any()) } } }
    impl<T: ApAny> ApAny for aps::task::Poll<T> { const L: u32 = T::L;
        fn ap_any() -> Self { if yes() { aps::task::Poll::Ready(T::ap_any()) } else { aps::task::Poll::Pending } } }

    // --- behind references: every call makes a new object, which stays
    impl<T: ApAny + 'static> ApAny for &'static T { const L: u32 = T::L; fn ap_any() -> Self { leak(T::ap_any()) } }
    impl<T: ApAny + 'static> ApAny for &'static mut T { const L: u32 = T::L; fn ap_any() -> Self { leak(T::ap_any()) } }
    // a slice ends where its memory ends, so that reading past it is seen
    impl<T: ApAny + 'static> ApAny for &'static mut [T] { const L: u32 = T::L | 1; fn ap_any() -> Self {
        let n = ap_len(); let b: &'static mut [T; S] = leak(T::ap_arr::<S>()); &mut b[S - n..] } }
    impl<T: ApAny + 'static> ApAny for &'static [T] { const L: u32 = T::L | 1; fn ap_any() -> Self { <&'static mut [T]>::ap_any() } }
    impl ApAny for &'static mut str { const L: u32 = 1; fn ap_any() -> Self {
        if yes() {
            let n = ap_len(); let b: &'static mut [u8; S] = leak(apk::any::<[u8; S]>());
            let mut k = 0; while k < S { apk::assume(b[k] < 128); k += 1; }
            unsafe { aps::str::from_utf8_unchecked_mut(&mut b[S - n..]) }
        } else { char::ap_any().encode_utf8(leak([0u8; 4])) } } }
    impl ApAny for &'static str { const L: u32 = 1; fn ap_any() -> Self { <&'static mut str>::ap_any() } }
    impl<T: ApAny> ApAny for aps::boxed::Box<T> { const L: u32 = T::L; fn ap_any() -> Self { aps::boxed::Box::new(T::ap_any()) } }
    impl<T: ApAny> ApAny for aps::vec::Vec<T> { const L: u32 = T::L | 1; fn ap_any() -> Self {
        match ap_len() { 0 => aps::vec::Vec::new(), 1 => aps::vec::Vec::from(T::ap_arr::<1>()), 2 => aps::vec::Vec::from(T::ap_arr::<2>()),
            3 => aps::vec::Vec::from(T::ap_arr::<3>()), _ => aps::vec::Vec::from(T::ap_arr::<4>()) } } }
    impl<T: ApAny> ApAny for aps::boxed::Box<[T]> { const L: u32 = T::L | 1; fn ap_any() -> Self { <aps::vec::Vec<T>>::ap_any().into_boxed_slice() } }
    impl<T: ApAny> ApAny for aps::collections::VecDeque<T> { const L: u32 = T::L | 1; fn ap_any() -> Self { aps::collections::VecDeque::from(<aps::vec::Vec<T>>::ap_any()) } }
    impl<T: ApAny> ApAny for aps::vec::IntoIter<T> { const L: u32 = T::L | 1; fn ap_any() -> Self { <aps::vec::Vec<T>>::ap_any().into_iter() } }
    impl<T: ApAny + 'static> ApAny for aps::slice::Iter<'static, T> { const L: u32 = T::L | 1; fn ap_any() -> Self { <&'static [T]>::ap_any().iter() } }
    impl<T: ApAny + 'static> ApAny for aps::slice::IterMut<'static, T> { const L: u32 = T::L | 1; fn ap_any() -> Self { <&'static mut [T]>::ap_any().iter_mut() } }
    impl ApAny for aps::string::String { const L: u32 = 1; fn ap_any() -> Self { aps::string::String::from(<&'static str>::ap_any()) } }
    impl ApAny for aps::boxed::Box<str> { const L: u32 = 1; fn ap_any() -> Self { <aps::string::String>::ap_any().into_boxed_str() } }
    impl ApAny for aps::str::Chars<'static> { const L: u32 = 1; fn ap_any() -> Self { <&'static str>::ap_any().chars() } }
    impl ApAny for aps::str::CharIndices<'static> { const L: u32 = 1; fn ap_any() -> Self { <&'static str>::ap_any().char_indices() } }
    impl ApAny for aps::str::Bytes<'static> { const L: u32 = 1; fn ap_any() -> Self { <&'static str>::ap_any().bytes() } }
    impl<I: ApAny + Iterator> ApAny for aps::iter::Peekable<I> { const L: u32 = I::L | 4; fn ap_any() -> Self {
        let mut p = I::ap_any().peekable(); if yes() { p.peek(); } p } }
    impl ApAny for aps::borrow::Cow<'static, str> { const L: u32 = 1; fn ap_any() -> Self {
        let s = <&'static str>::ap_any(); if yes() { aps::borrow::Cow::Borrowed(s) } else { aps::borrow::Cow::Owned(aps::string::String::from(s)) } } }
    impl<T: ApAny + Clone + 'static> ApAny for aps::borrow::Cow<'static, [T]> { const L: u32 = T::L | 1; fn ap_any() -> Self {
        if yes() { aps::borrow::Cow::Borrowed(<&'static [T]>::ap_any()) } else { aps::borrow::Cow::Owned(<aps::vec::Vec<T>>::ap_any()) } } }
    impl ApAny for &'static aps::path::Path { const L: u32 = 1; fn ap_any() -> Self { aps::path::Path::new(<&'static str>::ap_any()) } }
    impl ApAny for aps::path::PathBuf { const L: u32 = 1; fn ap_any() -> Self { aps::path::PathBuf::from(<&'static str>::ap_any()) } }
    impl ApAny for &'static aps::ffi::OsStr { const L: u32 = 1; fn ap_any() -> Self { aps::ffi::OsStr::new(<&'static str>::ap_any()) } }
    impl<K: ApAny + Ord, V: ApAny> ApAny for aps::collections::BTreeMap<K, V> { const L: u32 = K::L | V::L | 1; fn ap_any() -> Self {
        let mut m = aps::collections::BTreeMap::new(); if yes() { m.insert(K::ap_any(), V::ap_any()); if yes() { m.insert(K::ap_any(), V::ap_any()); } } m } }
    impl<K, V, H: Default> ApAny for aps::collections::HashMap<K, V, H> { const L: u32 = 4; fn ap_any() -> Self { aps::collections::HashMap::with_hasher(H::default()) } }
    impl<K, H: Default> ApAny for aps::collections::HashSet<K, H> { const L: u32 = 4; fn ap_any() -> Self { aps::collections::HashSet::with_hasher(H::default()) } }

    // --- what others may hold too
    macro_rules! ap_shared { ($($($p:ident)::+)*) => { $(impl<T: ApAny> ApAny for aps::$($p)::+<T> { const L: u32 = T::L | 8;
        fn ap_any() -> Self { aps::$($p)::+::new(T::ap_any()) } })* } }
    ap_shared!(rc::Rc sync::Arc cell::Cell cell::RefCell cell::UnsafeCell sync::Mutex sync::RwLock);
    impl<T: ApAny> ApAny for aps::rc::Rc<[T]> { const L: u32 = T::L | 9; fn ap_any() -> Self { aps::rc::Rc::from(<aps::vec::Vec<T>>::ap_any()) } }
    impl<T: ApAny> ApAny for aps::sync::Arc<[T]> { const L: u32 = T::L | 9; fn ap_any() -> Self { aps::sync::Arc::from(<aps::vec::Vec<T>>::ap_any()) } }
    impl ApAny for aps::rc::Rc<str> { const L: u32 = 9; fn ap_any() -> Self { aps::rc::Rc::from(<&'static str>::ap_any()) } }
    impl ApAny for aps::sync::Arc<str> { const L: u32 = 9; fn ap_any() -> Self { aps::sync::Arc::from(<&'static str>::ap_any()) } }
    macro_rules! ap_atomic { ($($n:ident $t:ident)*) => { $(impl ApAny for aps::sync::atomic::$n { const L: u32 = 8;
        fn ap_any() -> Self { aps::sync::atomic::$n::new(apk::any::<$t>()) } })* } }
    ap_atomic!(AtomicBool bool AtomicU8 u8 AtomicU16 u16 AtomicU32 u32 AtomicU64 u64 AtomicUsize usize AtomicI32 i32 AtomicI64 i64 AtomicIsize isize);

    // --- small types of the standard library
    macro_rules! ap_wrap { ($($($p:ident)::+)*) => { $(impl<T: ApAny> ApAny for aps::$($p)::+<T> { const L: u32 = T::L;
        fn ap_any() -> Self { aps::$($p)::+(T::ap_any()) } })* } }
    ap_wrap!(num::Wrapping num::Saturating cmp::Reverse);
    impl<T: ApAny> ApAny for aps::mem::ManuallyDrop<T> { const L: u32 = T::L; fn ap_any() -> Self { aps::mem::ManuallyDrop::new(T::ap_any()) } }
    impl<T: ApAny> ApAny for aps::mem::MaybeUninit<T> { const L: u32 = T::L | 4; fn ap_any() -> Self { aps::mem::MaybeUninit::new(T::ap_any()) } }
    impl<T: ?Sized> ApAny for aps::marker::PhantomData<T> { const L: u32 = 0; fn ap_any() -> Self { aps::marker::PhantomData } }
    impl ApAny for aps::marker::PhantomPinned { const L: u32 = 0; fn ap_any() -> Self { aps::marker::PhantomPinned } }
    impl<T: ApAny> ApAny for aps::ops::Range<T> { const L: u32 = T::L; fn ap_any() -> Self { aps::ops::Range { start: T::ap_any(), end: T::ap_any() } } }
    impl<T: ApAny> ApAny for aps::ops::RangeFrom<T> { const L: u32 = T::L; fn ap_any() -> Self { aps::ops::RangeFrom { start: T::ap_any() } } }
    impl<T: ApAny> ApAny for aps::ops::RangeTo<T> { const L: u32 = T::L; fn ap_any() -> Self { aps::ops::RangeTo { end: T::ap_any() } } }
    impl<T: ApAny> ApAny for aps::ops::RangeToInclusive<T> { const L: u32 = T::L; fn ap_any() -> Self { aps::ops::RangeToInclusive { end: T::ap_any() } } }
    impl<T: ApAny> ApAny for aps::ops::RangeInclusive<T> { const L: u32 = T::L | 4; fn ap_any() -> Self { aps::ops::RangeInclusive::new(T::ap_any(), T::ap_any()) } }
    impl ApAny for aps::ops::RangeFull { const L: u32 = 0; fn ap_any() -> Self { aps::ops::RangeFull } }
    impl<T: ApAny> ApAny for aps::ops::Bound<T> { const L: u32 = T::L; fn ap_any() -> Self {
        if yes() { aps::ops::Bound::Included(T::ap_any()) } else if yes() { aps::ops::Bound::Excluded(T::ap_any()) } else { aps::ops::Bound::Unbounded } } }
    impl ApAny for aps::cmp::Ordering { const L: u32 = 0; fn ap_any() -> Self {
        if yes() { aps::cmp::Ordering::Less } else if yes() { aps::cmp::Ordering::Equal } else { aps::cmp::Ordering::Greater } } }
    impl ApAny for aps::time::Duration { const L: u32 = 0; fn ap_any() -> Self {
        let n = apk::any::<u32>(); apk::assume(n < 1_000_000_000); aps::time::Duration::new(apk::any::<u64>(), n) } }
    impl ApAny for aps::time::SystemTime { const L: u32 = 4; fn ap_any() -> Self {
        let d = aps::time::Duration::ap_any();
        match if yes() { aps::time::SystemTime::UNIX_EPOCH.checked_add(d) } else { aps::time::SystemTime::UNIX_EPOCH.checked_sub(d) } { Some(t) => t, None => ap_never() } } }
    impl ApAny for aps::net::Ipv4Addr { const L: u32 = 0; fn ap_any() -> Self { aps::net::Ipv4Addr::from(apk::any::<u32>()) } }
    impl ApAny for aps::net::Ipv6Addr { const L: u32 = 0; fn ap_any() -> Self { aps::net::Ipv6Addr::from(apk::any::<[u8; 16]>()) } }
    impl ApAny for aps::net::IpAddr { const L: u32 = 0; fn ap_any() -> Self { if yes() { aps::net::IpAddr::V4(ApAny::ap_any()) } else { aps::net::IpAddr::V6(ApAny::ap_any()) } } }
    impl ApAny for aps::net::SocketAddrV4 { const L: u32 = 0; fn ap_any() -> Self { aps::net::SocketAddrV4::new(ApAny::ap_any(), ApAny::ap_any()) } }
    impl ApAny for aps::net::SocketAddrV6 { const L: u32 = 0; fn ap_any() -> Self { aps::net::SocketAddrV6::new(ApAny::ap_any(), ApAny::ap_any(), ApAny::ap_any(), ApAny::ap_any()) } }
    impl ApAny for aps::net::SocketAddr { const L: u32 = 0; fn ap_any() -> Self { if yes() { aps::net::SocketAddr::V4(ApAny::ap_any()) } else { aps::net::SocketAddr::V6(ApAny::ap_any()) } } }
    impl ApAny for aps::fmt::Error { const L: u32 = 0; fn ap_any() -> Self { aps::fmt::Error } }
    impl ApAny for aps::io::Error { const L: u32 = 4; fn ap_any() -> Self { aps::io::Error::from(if yes() { aps::io::ErrorKind::UnexpectedEof } else { aps::io::ErrorKind::Other }) } }
    impl<T: ApAny> ApAny for aps::io::Cursor<T> { const L: u32 = T::L; fn ap_any() -> Self { let mut c = aps::io::Cursor::new(T::ap_any()); c.set_position(apk::any::<u64>()); c } }
    impl ApAny for aps::collections::hash_map::DefaultHasher { const L: u32 = 4; fn ap_any() -> Self { aps::collections::hash_map::DefaultHasher::new() } }
    impl ApAny for aps::task::Context<'static> { const L: u32 = 4; fn ap_any() -> Self { aps::task::Context::from_waker(aps::task::Waker::noop()) } }
    impl<P: ApAny + aps::ops::Deref> ApAny for aps::pin::Pin<P> where P::Target: Unpin { const L: u32 = P::L; fn ap_any() -> Self { aps::pin::Pin::new(P::ap_any()) } }

    // --- functions as arguments: any result, no effect
    impl<R: ApAny> ApAny for fn() -> R { const L: u32 = R::L | 32; fn ap_any() -> Self { || R::ap_any() } }
    impl<R: ApAny, A> ApAny for fn(A) -> R { const L: u32 = R::L | 32; fn ap_any() -> Self { |_| R::ap_any() } }
    impl<R: ApAny, A, B> ApAny for fn(A, B) -> R { const L: u32 = R::L | 32; fn ap_any() -> Self { |_, _| R::ap_any() } }
    impl<R: ApAny, A: ?Sized> ApAny for for<'x> fn(&'x A) -> R { const L: u32 = R::L | 32; fn ap_any() -> Self { |_| R::ap_any() } }
    impl<R: ApAny, A: ?Sized> ApAny for for<'x> fn(&'x mut A) -> R { const L: u32 = R::L | 32; fn ap_any() -> Self { |_| R::ap_any() } }

    // --- a function that takes a Formatter gets one from the standard library, with an output that may fail
    pub struct ApSink;
    impl aps::fmt::Write for ApSink { fn write_str(&mut self, _: &str) -> aps::fmt::Result { if yes() { Ok(()) } else { Err(aps::fmt::Error) } } }
    pub struct ApFmt<F>(pub aps::cell::Cell<Option<F>>);
    impl<F: FnOnce(&mut aps::fmt::Formatter<'_>) -> aps::fmt::Result> aps::fmt::Display for ApFmt<F> {
        fn fmt(&self, f: &mut aps::fmt::Formatter<'_>) -> aps::fmt::Result { match self.0.take() { Some(g) => g(f), None => Ok(()) } } }
    pub fn ap_format<F: FnOnce(&mut aps::fmt::Formatter<'_>) -> aps::fmt::Result>(f: F) -> aps::fmt::Result {
        aps::fmt::write(&mut ApSink, aps::format_args!("{}", ApFmt(aps::cell::Cell::new(Some(f))))) }

    // --- a type of another crate, by the first conversion it has
    pub struct ApBy<T>(pub aps::marker::PhantomData<T>);
    pub trait ApBy0<T> { fn ap_mk(&self) -> T; }
    pub trait ApBy1<T> { fn ap_mk(&self) -> T; }
    pub trait ApBy2<T> { fn ap_mk(&self) -> T; }
    pub trait ApBy3<T> { fn ap_mk(&self) -> T; }
    pub trait ApBy4<T> { fn ap_mk(&self) -> T; }
    pub trait ApBy5<T> { fn ap_mk(&self) -> T; }
    pub trait ApBy6<T> { fn ap_mk(&self) -> T; }
    fn ap_got<T, E>(r: Result<T, E>) -> T { match r { Ok(x) => x, Err(_) => ap_never() } }
    impl<T: aps::convert::TryFrom<&'static [u8]>> ApBy0<T> for &&&&&ApBy<T> { fn ap_mk(&self) -> T { ap_got(T::try_from(ApAny::ap_any())) } }
    impl<T: aps::convert::TryFrom<aps::vec::Vec<u8>>> ApBy1<T> for &&&&ApBy<T> { fn ap_mk(&self) -> T { ap_got(T::try_from(ApAny::ap_any())) } }
    impl<T: aps::convert::TryFrom<u16>> ApBy2<T> for &&&ApBy<T> { fn ap_mk(&self) -> T { ap_got(T::try_from(ApAny::ap_any())) } }
    impl<T: aps::convert::TryFrom<u32>> ApBy3<T> for &&ApBy<T> { fn ap_mk(&self) -> T { ap_got(T::try_from(ApAny::ap_any())) } }
    impl<T: aps::str::FromStr> ApBy4<T> for &ApBy<T> { fn ap_mk(&self) -> T { ap_got(T::from_str(<&'static str>::ap_any())) } }
    impl<T: Default> ApBy6<T> for &&&&&&ApBy<T> { fn ap_mk(&self) -> T { T::default() } }     // in scope for small inputs only, and then asked first
    impl<T: Default> ApBy5<T> for ApBy<T> { fn ap_mk(&self) -> T { T::default() } }

    // --- a value as text, where its type can be written; used in real runs only
    pub struct ApShow<'a, T>(pub &'a T);
    pub trait ApShow0 { fn ap_text(&self) -> aps::string::String; }
    pub trait ApShow1 { fn ap_text(&self) -> aps::string::String; }
    impl<T: aps::fmt::Debug> ApShow0 for &ApShow<'_, T> { fn ap_text(&self) -> aps::string::String { aps::format!("{:?}", self.0) } }
    impl<T> ApShow1 for ApShow<'_, T> { fn ap_text(&self) -> aps::string::String { aps::string::String::from("(a value that cannot be written)") } }
