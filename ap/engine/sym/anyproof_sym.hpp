// Operation tracer for C scalar code, compiled as C++ with the integer types
// replaced by the classes below. Each value carries its concrete value (kept
// in 128 bits, so the tracer itself never overflows) and a reference into the
// trace. The meaning of C's operators on int, unsigned, long and unsigned
// long (LP64) is stated here and nowhere else.
#include <cstdio>
#include <cstdlib>
#include <initializer_list>
#include <string>
#include <type_traits>
#include <vector>

namespace ap {
typedef __int128 big;
static std::string EV;
static int N = 0;

static std::string num(big v) {
  if (v == 0) return "0";
  bool neg = v < 0;
  unsigned __int128 u = neg ? -(unsigned __int128)v : (unsigned __int128)v;
  std::string s;
  while (u) { s.insert(s.begin(), char('0' + int(u % 10))); u /= 10; }
  return neg ? "-" + s : s;
}

struct Ref {
  int kind; big v;   // 0 input, 1 temporary, 2 integer constant, 3 boolean constant, 4 unknown at a loop head
  std::string json() const {
    if (kind == 4) return "{\"h\":" + num(v) + "}";
    if (kind == 5) return "{\"in\":" + num(v) + ",\"f\":\"arr\"}";
    if (kind == 6) return "{\"in\":" + num(v) + ",\"f\":\"len\"}";
    if (kind == 0) return "{\"in\":" + num(v) + "}";
    if (kind == 1) return "{\"t\":" + num(v) + "}";
    if (kind == 2) return "{\"c\":" + num(v) + "}";
    return std::string("{\"c\":") + (v ? "true" : "false") + "}";
  }
};

[[noreturn]] static void finish(const std::string &outcome);
static long EVENTS = 0;
static void add_event(const std::string &e) {
  // A run too long to record is reported as such; the caller then runs the real function instead.
  if (++EVENTS > 40000) finish("{\"long\":1}");
  if (!EV.empty()) EV += ",";
  EV += e;
}

static Ref op(const char *name, Ref a) {
  ++N; add_event("[\"op\"," + num(N) + ",\"" + name + "\",[" + a.json() + "]]"); return Ref{1, N};
}
static Ref op(const char *name, Ref a, Ref b) {
  ++N; add_event("[\"op\"," + num(N) + ",\"" + name + "\",[" + a.json() + "," + b.json() + "]]"); return Ref{1, N};
}
static Ref wrap(int w, bool s, Ref a) {
  ++N; add_event("[\"op\"," + num(N) + ",\"wrap\",[" + a.json() + "," + num(w) + "," + (s ? "true" : "false") + "]]");
  return Ref{1, N};
}

// A bitwise operator or shift on the W-bit two's-complement form of its operands.
static Ref bitop(const char *name, int w, bool s, Ref a, Ref b) {
  ++N; add_event("[\"op\"," + num(N) + ",\"bits\",[" + a.json() + "," + b.json() + ",\"" + name + "\"," + num(w) + "," +
                 (s ? "true" : "false") + "]]");
  return Ref{1, N};
}

static bool LOST = false;   // a variable without a value was copied: undefined in C, even when the copy is never used
[[noreturn]] static void finish(const std::string &outcome) {
  bool give_up = LOST && outcome.compare(0, 8, "{\"fail\":") != 0;
  std::printf("{\"events\":[%s],\"outcome\":%s}\n", EV.c_str(),
              give_up ? "{\"unsupported\":\"a variable that is copied before it has a value\"}" : outcome.c_str());
  std::exit(0);
}

static void check(Ref cond, bool ok, const char *kind) {
  add_event("[\"chk\"," + cond.json() + "," + (ok ? "true" : "false") + ",\"" + kind + "\",0]");
  if (!ok) finish(std::string("{\"fail\":\"") + kind + "\",\"line\":0}");
}

static int AT = 0;      // the source line of the condition being decided (set by AP_AT)
struct Bool {
  bool c; Ref r;
  // From bool and the integer types only. A double, an enumerator or a pointer would reach bool by a conversion of C++'s own and count as 1.
  template <class T, class = typename std::enable_if<std::is_integral<T>::value>::type> Bool(T v) : c(v != 0), r{3, v != 0} {}
  Bool(bool v, Ref x) : c(v), r(x) {}
  explicit operator bool() const {
    add_event("[\"br\"," + r.json() + "," + (c ? "true" : "false") + "," + num(AT) + "]");
    return c;
  }
};

static big lo(int w, bool s) { return s ? -((big)1 << (w - 1)) : 0; }
static big hi(int w, bool s) { return s ? ((big)1 << (w - 1)) - 1 : ((big)1 << w) - 1; }
static big wrapv(int w, bool s, big v) {
  big m = (big)1 << w, r = ((v % m) + m) % m;
  return (s && r >= m / 2) ? r - m : r;
}

template <int W, bool S> struct Int {
  big c; Ref r; bool init = true;
  Int() : c(0), r{2, 0}, init(false) {}   // a local without an initialiser: reading it is a failure
  Int(big v, Ref x) : c(v), r(x) {}
  Int(const Int &o) : c(o.c), r(o.r), init(o.init) { LOST |= !init; }
  Int &operator=(const Int &o) { c = o.c; r = o.r; init = o.init; LOST |= !init; return *this; }
  template <class T, class = typename std::enable_if<std::is_integral<T>::value>::type>
  Int(T v) : c(wrapv(W, S, (big)v)), r{2, wrapv(W, S, (big)v)} {}
  Int(Bool b) : c(b.c), r(op("b2i", b.r)) {}
  // Conversion between integer types: value-preserving when it fits, else reduced modulo 2^W.
  template <int W2, bool S2> Int(Int<W2, S2> o) {
    init = o.init;
    if (!init) { c = 0; r = Ref{2, 0}; LOST = true; return; }
    if (lo(W2, S2) >= lo(W, S) && hi(W2, S2) <= hi(W, S)) { c = o.c; r = o.r; }
    else { c = wrapv(W, S, o.c); r = wrap(W, S, o.r); }
  }
  void need() const { if (!init) finish("{\"fail\":\"ub:uninitialized-read\",\"line\":0}"); }
  explicit operator bool() const {
    need();
    Bool b(c != 0, op("ne", r, Ref{2, 0}));
    return bool(b);
  }
  // An integer narrower than int is an int as soon as it is used in arithmetic.
  typedef Int<(W < 32 ? 32 : W), (W < 32 ? true : S)> Up;
  Up operator-() const;
  Up operator+() const { return Up(*this); }
  Int &operator++() { *this = *this + Int(1); return *this; }
  Int operator++(int) { Int old = *this; *this = *this + Int(1); return old; }
  Int &operator--() { *this = *this - Int(1); return *this; }
  Int operator--(int) { Int old = *this; *this = *this - Int(1); return old; }
  template <class T> Int &operator+=(T o) { *this = Int(*this + o); return *this; }
  template <class T> Int &operator-=(T o) { *this = Int(*this - o); return *this; }
  template <class T> Int &operator*=(T o) { *this = Int(*this * o); return *this; }
  template <class T> Int &operator/=(T o) { *this = Int(*this / o); return *this; }
  template <class T> Int &operator%=(T o) { *this = Int(*this % o); return *this; }
  template <class T> Int &operator&=(T o) { *this = Int(*this & o); return *this; }
  template <class T> Int &operator|=(T o) { *this = Int(*this | o); return *this; }
  template <class T> Int &operator^=(T o) { *this = Int(*this ^ o); return *this; }
  template <class T> Int &operator<<=(T o) { *this = Int(*this << o); return *this; }
  template <class T> Int &operator>>=(T o) { *this = Int(*this >> o); return *this; }
  // ~x is -1 - x for a signed type and max - x for an unsigned one: never out of range.
  Up operator~() const {
    need();
    if (W < 32) return ~Up(*this);
    return S ? Int(-1 - c, op("sub", Ref{2, -1}, r)) : Int(hi(W, S) - c, op("sub", Ref{2, hi(W, S)}, r));
  }
};

// Integer promotion of a C++ built-in operand to its traced type.
template <class T> struct Of {
  typedef Int<(sizeof(T) <= 4 ? 32 : 64), (sizeof(T) < 4 ? true : std::is_signed<T>::value)> type;
};
// Usual arithmetic conversions.
template <int W1, bool S1, int W2, bool S2> struct Mixed {
  static const int W = W1 > W2 ? W1 : W2;
  static const bool S = W1 == W2 ? (S1 && S2) : (W1 > W2 ? S1 : S2);
  typedef Int<W, S> type;
};
template <int W1, bool S1, int W2, bool S2> struct Common : Mixed<(W1 < 32 ? 32 : W1), (W1 < 32 ? true : S1),
                                                                 (W2 < 32 ? 32 : W2), (W2 < 32 ? true : S2)> {};

template <int W, bool S> Int<W, S> finishArith(const char *name, Int<W, S> a, Int<W, S> b, big v) {
  Ref raw = op(name, a.r, b.r);
  if (S) {
    Bool ok(v >= lo(W, S) && v <= hi(W, S),
            op("and", op("le", Ref{2, lo(W, S)}, raw), op("le", raw, Ref{2, hi(W, S)})));
    check(ok.r, ok.c, "ub:signed-overflow");
    return Int<W, S>(v, raw);
  }
  return Int<W, S>(wrapv(W, S, v), wrap(W, S, raw));
}

template <int W, bool S> Int<W, S> divide(bool rem, Int<W, S> a, Int<W, S> b) {
  Bool nz(b.c != 0, op("ne", b.r, Ref{2, 0}));
  check(nz.r, nz.c, "ub:division-by-zero");
  if (S) {
    bool bad = a.c == lo(W, S) && b.c == -1;
    Ref isbad = op("and", op("eq", a.r, Ref{2, lo(W, S)}), op("eq", b.r, Ref{2, -1}));
    check(op("not", isbad), !bad, "ub:signed-overflow");
  }
  return Int<W, S>(rem ? a.c % b.c : a.c / b.c, op(rem ? "trem" : "tdiv", a.r, b.r));
}

template <int W, bool S> typename Int<W, S>::Up Int<W, S>::operator-() const { return Up(0) - Up(*this); }

#define AP_BIN(SYM, BODY)                                                                       \
  template <int W1, bool S1, int W2, bool S2>                                                   \
  auto operator SYM(Int<W1, S1> x, Int<W2, S2> y) {                                             \
    typedef typename Common<W1, S1, W2, S2>::type R; R a(x), b(y); a.need(); b.need(); BODY                         \
  }                                                                                             \
  template <int W1, bool S1, class T, class = typename std::enable_if<std::is_integral<T>::value>::type> \
  auto operator SYM(Int<W1, S1> x, T y) { return x SYM typename Of<T>::type(y); }               \
  template <int W1, bool S1, class T, class = typename std::enable_if<std::is_integral<T>::value>::type> \
  auto operator SYM(T x, Int<W1, S1> y) { return typename Of<T>::type(x) SYM y; }               \
  template <int W1, bool S1> auto operator SYM(Int<W1, S1> x, Bool y) { return x SYM Int<32, true>(y); } \
  template <int W1, bool S1> auto operator SYM(Bool x, Int<W1, S1> y) { return Int<32, true>(x) SYM y; } \
  template <int W = 32> auto operator SYM(Bool x, Bool y) { return Int<W, true>(x) SYM Int<W, true>(y); } \
  template <class T, class = typename std::enable_if<std::is_integral<T>::value>::type>         \
  auto operator SYM(Bool x, T y) { return Int<32, true>(x) SYM typename Of<T>::type(y); }       \
  template <class T, class = typename std::enable_if<std::is_integral<T>::value>::type>         \
  auto operator SYM(T x, Bool y) { return typename Of<T>::type(x) SYM Int<32, true>(y); }

AP_BIN(+, return finishArith("add", a, b, a.c + b.c);)
AP_BIN(-, return finishArith("sub", a, b, a.c - b.c);)
AP_BIN(*, return finishArith("mul", a, b, a.c * b.c);)
AP_BIN(/, return divide(false, a, b);)
AP_BIN(%, return divide(true, a, b);)

template <int W, bool S> Int<W, S> bitwise(const char *name, Int<W, S> a, Int<W, S> b, big v) {
  return Int<W, S>(wrapv(W, S, v), bitop(name, W, S, a.r, b.r));
}
AP_BIN(&, return bitwise("and", a, b, a.c & b.c);)
AP_BIN(|, return bitwise("or", a, b, a.c | b.c);)
AP_BIN(^, return bitwise("xor", a, b, a.c ^ b.c);)

// Shifts. The result has the type of the left operand. Undefined in C: a count below zero or
// not below the width; for a signed left operand, a negative value or a result that does not
// fit. A right shift of a negative value keeps the sign (as every supported compiler does).
template <int W, bool S, int W2, bool S2> Int<W, S> shift(bool left, Int<W, S> a, Int<W2, S2> b) {
  a.need(); b.need();
  Bool ok(b.c >= 0 && b.c < W, op("and", op("le", Ref{2, 0}, b.r), op("lt", b.r, Ref{2, W})));
  check(ok.r, ok.c, "ub:shift-out-of-range");
  int n = int(b.c);
  if (!left) return Int<W, S>(a.c >> n, bitop(S ? "ashr" : "lshr", W, S, a.r, b.r));
  if (S) {
    Bool fits(a.c >= 0 && a.c <= (hi(W, S) >> n),
              op("and", op("le", Ref{2, 0}, a.r), op("le", a.r, bitop("lshr", W, true, Ref{2, hi(W, S)}, b.r))));
    check(fits.r, fits.c, "ub:signed-overflow");
  }
  return Int<W, S>(wrapv(W, S, (big)((unsigned __int128)a.c << n)), bitop("shl", W, S, a.r, b.r));
}
#define AP_SHIFT(SYM, LEFT)                                                                      \
  template <int W1, bool S1, int W2, bool S2>                                                   \
  typename Int<W1, S1>::Up operator SYM(Int<W1, S1> x, Int<W2, S2> y) { return shift(LEFT, typename Int<W1, S1>::Up(x), y); } \
  template <int W1, bool S1, class T, class = typename std::enable_if<std::is_integral<T>::value>::type> \
  typename Int<W1, S1>::Up operator SYM(Int<W1, S1> x, T y) { return shift(LEFT, typename Int<W1, S1>::Up(x), typename Of<T>::type(y)); } \
  template <int W1, bool S1, class T, class = typename std::enable_if<std::is_integral<T>::value>::type> \
  typename Of<T>::type operator SYM(T x, Int<W1, S1> y) { return shift(LEFT, typename Of<T>::type(x), y); }
AP_SHIFT(<<, true)
AP_SHIFT(>>, false)
AP_BIN(==, return Bool(a.c == b.c, op("eq", a.r, b.r));)
AP_BIN(!=, return Bool(a.c != b.c, op("ne", a.r, b.r));)
AP_BIN(<, return Bool(a.c < b.c, op("lt", a.r, b.r));)
AP_BIN(<=, return Bool(a.c <= b.c, op("le", a.r, b.r));)
AP_BIN(>, return Bool(a.c > b.c, op("gt", a.r, b.r));)
AP_BIN(>=, return Bool(a.c >= b.c, op("ge", a.r, b.r));)

// ---- the type of c ? a : b, and its operands converted to it
template <int W, bool S> Int<W, S> val(Int<W, S> v) { return v; }
static Bool val(Bool v) { return v; }
static Bool val(bool v) { return Bool(v); }
template <class T, class = typename std::enable_if<std::is_integral<T>::value>::type> typename Of<T>::type val(T v) { return typename Of<T>::type(v); }
template <int W1, bool S1, int W2, bool S2> typename Common<W1, S1, W2, S2>::type common(Int<W1, S1>, Int<W2, S2>);
template <int W, bool S> typename Int<W, S>::Up common(Int<W, S>, Bool);
template <int W, bool S> typename Int<W, S>::Up common(Bool, Int<W, S>);
Bool common(Bool, Bool);
template <class T, class X> T pick(X x) { return T(x); }

// ---- a switch: whether its value is the first label, the second, ... are the decisions; the real switch then goes on
template <class T> constexpr long long label(T v) { return (long long)v; }
template <int W, bool S> struct Native;
template <> struct Native<32, true> { typedef int type; };
template <> struct Native<32, false> { typedef unsigned type; };
template <> struct Native<64, true> { typedef long long type; };
template <> struct Native<64, false> { typedef unsigned long long type; };
template <int W, bool S> typename Native<(W < 32 ? 32 : W), (W < 32 ? true : S)>::type
chosen(int line, Int<W, S> v, std::initializer_list<long long> labels) {
  typedef typename Int<W, S>::Up U; U x(v); x.need();
  for (long long l : labels) { AT = line; if (bool(x == U(l))) break; }
  return (typename Native<(W < 32 ? 32 : W), (W < 32 ? true : S)>::type)x.c;
}

// ---- a constant table: an index outside it is undefined, and its contents are known
template <int W, bool S> struct Table {
  std::vector<big> v; std::string all;
  Table(long n, std::initializer_list<Int<W, S>> l) {
    for (const Int<W, S> &x : l) v.push_back(x.c);
    if (n >= 0) v.resize((size_t)n, 0);
    for (size_t i = 0; i < v.size(); i++) all += (i ? "," : "") + num(v[i]);
  }
  template <int W2, bool S2> Int<W, S> operator[](Int<W2, S2> k) const {
    k.need();
    check(op("and", op("le", Ref{2, 0}, k.r), op("lt", k.r, Ref{2, (big)v.size()})), k.c >= 0 && k.c < (big)v.size(), "ub:out-of-bounds");
    ++N; add_event("[\"op\"," + num(N) + ",\"tab\",[" + k.r.json() + ",[" + all + "]]]");
    return Int<W, S>(v[(size_t)k.c], Ref{1, N});
  }
  template <class T, class = typename std::enable_if<std::is_integral<T>::value>::type>
  Int<W, S> operator[](T k) const { return (*this)[typename Of<T>::type(k)]; }
};
template <class T> struct TableOf;
template <int W, bool S> struct TableOf<Int<W, S>> { typedef Table<W, S> type; };

template <int W, bool S> Int<W, S> input(int k, const char *text) {
  bool neg = text[0] == '-'; big v = 0;
  for (const char *p = text + neg; *p; ++p) v = v * 10 + (*p - '0');
  return Int<W, S>(neg ? -v : v, Ref{0, k});
}
static Bool input_bool(int k, const char *text) { return Bool(text[0] == '1', Ref{0, k}); }

// ---- arrays. A pointer or array parameter is an array of a length the caller chose; the function
// may use it only by indexing. An index outside it is undefined behaviour and ends the path.
static bool WRITTEN = false;
// what each array argument holds at the end, for those that were written: its term and its contents
static std::vector<std::string (*)(void *)> FINAL_FN;
static std::vector<void *> FINAL_ST;
static std::vector<int> FINAL_K;
static Ref op3(const char *name, Ref a, Ref b, Ref c) {
  ++N; add_event("[\"op\"," + num(N) + ",\"" + name + "\",[" + a.json() + "," + b.json() + "," + c.json() + "]]");
  return Ref{1, N};
}
template <int W, bool S> struct Arr {
  struct State { std::vector<big> c; Ref arr; Ref len; bool w = false; };
  State *st;
  struct Elem : Int<W, S> {
    State *st; big i; Ref ir;
    Elem(Int<W, S> v, State *s, big k, Ref r) : Int<W, S>(v), st(s), i(k), ir(r) {}
    Int<W, S> get() const { return *this; }
    Elem &operator=(Int<W, S> v) {
      v.need();
      st->arr = op3("sto", st->arr, ir, v.r);
      st->c[(size_t)i] = v.c; WRITTEN = true; st->w = true;
      this->c = v.c; this->r = v.r;
      return *this;
    }
    Elem &operator=(const Elem &o) { return *this = static_cast<const Int<W, S> &>(o); }
    template <class T> Elem &operator+=(T o) { return *this = Int<W, S>(static_cast<Int<W, S> &>(*this) + o); }
    template <class T> Elem &operator-=(T o) { return *this = Int<W, S>(static_cast<Int<W, S> &>(*this) - o); }
    template <class T> Elem &operator*=(T o) { return *this = Int<W, S>(static_cast<Int<W, S> &>(*this) * o); }
    Elem &operator++() { return *this += 1; }
    Elem &operator--() { return *this -= 1; }
    Int<W, S> operator++(int) { Int<W, S> old = *this; *this += 1; return old; }
    Int<W, S> operator--(int) { Int<W, S> old = *this; *this -= 1; return old; }
  };
  template <int W2, bool S2> Elem operator[](Int<W2, S2> k) const {
    k.need();
    bool ok = k.c >= 0 && k.c < (big)st->c.size();
    check(op("and", op("le", Ref{2, 0}, k.r), op("lt", k.r, st->len)), ok, "ub:out-of-bounds");
    Ref r = op("sel", st->arr, k.r);
    // an element is a value of its type: this is known, not a decision of the function
    add_event("[\"know\"," + r.json() + "," + num(lo(W, S)) + "," + num(hi(W, S)) + "]");
    return Elem(Int<W, S>(st->c[(size_t)k.c], r), st, k.c, k.r);
  }
  template <class T, class = typename std::enable_if<std::is_integral<T>::value>::type>
  Elem operator[](T k) const { return (*this)[typename Of<T>::type(k)]; }
};
template <int W, bool S> Arr<W, S> val(Arr<W, S> v) { return v; }
template <int W, bool S> Arr<W, S> common(Arr<W, S>, Arr<W, S>);
template <int W, bool S> Arr<W, S> input_arr(int k, const char *text) {
  // "n:v,v,v"
  typename Arr<W, S>::State *st = new typename Arr<W, S>::State();
  st->arr = Ref{5, k}; st->len = Ref{6, k};
  const char *p = text; while (*p && *p != ':') ++p;
  if (*p == ':') ++p;
  while (*p) {
    bool neg = *p == '-'; if (neg) ++p;
    big v = 0; while (*p >= '0' && *p <= '9') { v = v * 10 + (*p - '0'); ++p; }
    st->c.push_back(neg ? -v : v);
    if (*p == ',') ++p;
  }
  FINAL_FN.push_back([](void *q) {
    typename Arr<W, S>::State *t = (typename Arr<W, S>::State *)q;
    if (!t->w && t->arr.kind == 5) return std::string();      // still the array that was given
    std::string out = "{\"arr\":" + t->arr.json() + ",\"c\":[";
    for (size_t i = 0; i < t->c.size(); i++) out += (i ? "," : "") + num(t->c[i]);
    return out + "]}";
  });
  FINAL_ST.push_back(st); FINAL_K.push_back(k);
  return Arr<W, S>{st};
}
static std::string tail() {
  std::string out = std::string(WRITTEN ? ",\"written\":true" : "") + ",\"final\":{";
  bool first = true;
  for (size_t i = 0; i < FINAL_FN.size(); i++) {
    std::string one = FINAL_FN[i](FINAL_ST[i]);
    if (one.empty()) continue;
    out += std::string(first ? "" : ",") + "\"" + num(FINAL_K[i]) + "\":" + one; first = false;
  }
  return out + "}";
}
[[noreturn]] static void done_void() { finish("{\"ret\":null" + tail() + "}"); }

// ---- loop heads. The loops named in AP_CUTS are cut: every variable in scope is reported, and
// every one that the function can change is replaced by a new unknown within its type's range.
static std::string CUTS = ",";
static void setup() { const char *c = std::getenv("AP_CUTS"); if (c) CUTS = std::string(",") + c + ","; }
struct CutState { std::string seen, fresh; };
static void cut_sep(std::string &s) { if (!s.empty()) s += ","; }
template <int W, bool S> void cut_one(CutState &st, const char *name, Int<W, S> *v, int changed) {
  if (!v->init)
    finish(std::string("{\"unsupported\":\"the local ") + name + " has no value at a loop head with an invariant\"}");
  cut_sep(st.seen);
  st.seen += std::string("\"") + name + "\":[\"int\"," + v->r.json() + "]";
  if (changed) {
    ++N; cut_sep(st.fresh);
    st.fresh += "[" + num(N) + ",\"int\",\"" + name + "\"," + v->r.json() + "," + num(lo(W, S)) + "," + num(hi(W, S)) + "]";
    v->r = Ref{4, N};
  }
}
static void cut_one(CutState &st, const char *name, Bool *v, int changed) {
  cut_sep(st.seen);
  st.seen += std::string("\"") + name + "\":[\"bool\"," + v->r.json() + "]";
  if (changed) {
    ++N; cut_sep(st.fresh);
    st.fresh += "[" + num(N) + ",\"bool\",\"" + name + "\"," + v->r.json() + "]";
    v->r = Ref{4, N};
  }
}
// An array the function can write is, from a loop head on, any array the invariant allows: a new
// unknown of the same length. One that it never writes is not part of the state and is not listed.
template <int W, bool S> void cut_one(CutState &st, const char *name, Arr<W, S> *a, int changed) {
  if (!changed) return;
  cut_sep(st.seen);
  st.seen += std::string("\"") + name + "\":[\"list:int\"," + a->st->arr.json() + "," + a->st->len.json() + "]";
  ++N; cut_sep(st.fresh);
  st.fresh += "[" + num(N) + ",\"arrfix:int\",\"" + name + "\"," + a->st->arr.json() + "," + a->st->len.json() + "]";
  a->st->arr = Ref{4, N};
}
static void cut_all(CutState &) {}
template <class T, class... R> void cut_all(CutState &st, const char *name, T *v, int changed, R... rest) {
  cut_one(st, name, v, changed); cut_all(st, rest...);
}
template <class... A> void cut(int line, A... args) {
  if (CUTS.find("," + num(line) + ",") == std::string::npos) return;
  CutState st; cut_all(st, args...);
  add_event("[\"cut\"," + num(line) + ",{" + st.seen + "}]");
  add_event("[\"havoc\"," + num(line) + ",[" + st.fresh + "]]");
}

template <int W, bool S> [[noreturn]] void ret(Int<W, S> v) {
  v.need();
  finish("{\"ret\":" + v.r.json() + ",\"value\":" + num(v.c) + tail() + "}");
}
[[noreturn]] static void ret(Bool v) { finish("{\"ret\":" + v.r.json() + ",\"value\":" + (v.c ? "true" : "false") + tail() + "}"); }
}  // namespace ap

typedef ap::Int<8, true> ap_i8;
typedef ap::Int<8, false> ap_u8;
typedef ap::Int<16, true> ap_i16;
typedef ap::Int<16, false> ap_u16;
typedef ap::Int<32, true> ap_i32;
typedef ap::Int<32, false> ap_u32;
typedef ap::Int<64, true> ap_i64;
typedef ap::Int<64, false> ap_u64;
typedef ap::Bool ap_bool;
// A condition of an if, a loop or ?: is written AP_AT(line, condition) in the traced source: the
// line is set first, so that every decision taken while the condition is evaluated carries it.
#define AP_AT(l, c) (ap::AT = (l), (c))
