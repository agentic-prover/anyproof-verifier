// Operation tracer for Java int and long code. Java has no operator
// overloading, so AnyProof rewrites a method's expressions into the calls
// below (ap/engine/universal.py, JavaTracer). The meaning of Java's operators
// on int and long is stated here and nowhere else: arithmetic wraps, division
// by zero throws, every comparison is a branch.
import java.math.BigInteger;

final class AP {
    static final StringBuilder EV = new StringBuilder();
    static int N = 0;

    static final class V {
        final BigInteger c; final String r; final int w;
        V(BigInteger c, String r, int w) { this.c = c; this.r = r; this.w = w; }
    }

    static int COUNT = 0;
    static void ev(String e) {
        // A run too long to record is reported as such; the caller then runs the real method.
        if (++COUNT > 40000) { EV.setLength(0); finish("{\"long\":1}"); }
        if (EV.length() > 0) EV.append(",");
        EV.append(e);
    }
    // ---- loop heads. The loops named in AP_CUTS are cut: every local in scope is reported and
    // every one the method assigns is replaced by a new unknown within its type's range.
    static boolean CUTTING = false;
    static int LINE = 0;
    static StringBuilder SEEN, FRESH;
    static boolean cutBegin(int line) {
        String want = System.getenv("AP_CUTS");
        CUTTING = want != null && ("," + want + ",").contains("," + line + ",");
        LINE = line; SEEN = new StringBuilder(); FRESH = new StringBuilder();
        return true;
    }
    static V seen(String name, V v, boolean changed) {
        if (!CUTTING) return v;
        if (SEEN.length() > 0) SEEN.append(",");
        SEEN.append("\"" + name + "\":[\"int\"," + v.r + "]");
        if (!changed) return v;
        N++;
        BigInteger half = BigInteger.ONE.shiftLeft(v.w - 1);
        if (FRESH.length() > 0) FRESH.append(",");
        FRESH.append("[" + N + ",\"int\",\"" + name + "\"," + v.r + "," + half.negate() + "," + half.subtract(BigInteger.ONE) + "]");
        return new V(v.c, "{\"h\":" + N + "}", v.w);
    }
    static boolean seenBool(String name, boolean v) {
        if (CUTTING) { if (SEEN.length() > 0) SEEN.append(","); SEEN.append("\"" + name + "\":[\"bool\",{\"c\":" + v + "}]"); }
        return true;
    }
    static boolean yes(V v) { return true; }
    static boolean cutEnd() {
        if (CUTTING) { ev("[\"cut\"," + LINE + ",{" + SEEN + "}]"); ev("[\"havoc\"," + LINE + ",[" + FRESH + "]]"); }
        return true;
    }
    static String op(String name, String... refs) {
        N++; ev("[\"op\"," + N + ",\"" + name + "\",[" + String.join(",", refs) + "]]"); return "{\"t\":" + N + "}";
    }
    static String wrapRef(int w, String a) {
        N++; ev("[\"op\"," + N + ",\"wrap\",[" + a + "," + w + ",true]]"); return "{\"t\":" + N + "}";
    }
    static BigInteger wrapv(int w, BigInteger v) {
        BigInteger m = BigInteger.ONE.shiftLeft(w), r = v.mod(m);
        return r.compareTo(m.shiftRight(1)) >= 0 ? r.subtract(m) : r;
    }
    static void finish(String outcome) {
        System.out.println("{\"events\":[" + EV + "],\"outcome\":" + outcome + "}");
        System.out.flush();
        Runtime.getRuntime().halt(0);
    }
    // ---- arrays of int or long, read only: a length and elements. An index outside the length
    // throws and ends the path. The array itself is never null (stated with every result).
    static final class A {
        final long[] c; final int k; final int w;
        A(long[] c, int k, int w) { this.c = c; this.k = k; this.w = w; }
    }
    static long[] longs(String text) {          // "n:v,v,v"
        String body = text.substring(text.indexOf(':') + 1);
        if (body.isEmpty()) return new long[0];
        String[] parts = body.split(",");
        long[] out = new long[parts.length];
        for (int i = 0; i < parts.length; i++) out[i] = Long.parseLong(parts[i]);
        return out;
    }
    static int[] ints(String text) {
        long[] v = longs(text); int[] out = new int[v.length];
        for (int i = 0; i < v.length; i++) out[i] = (int) v[i];
        return out;
    }
    static A inputArr(int k, int w, String text) { return new A(longs(text), k, w); }
    static V length(A a) {
        String r = "{\"in\":" + a.k + ",\"f\":\"len\"}";
        ev("[\"know\"," + r + ",0,2147483647]");        // a Java array has at most Integer.MAX_VALUE elements
        return new V(BigInteger.valueOf(a.c.length), r, 32);
    }
    static V get(A a, V i) {
        String len = "{\"in\":" + a.k + ",\"f\":\"len\"}";
        boolean ok = i.c.signum() >= 0 && i.c.compareTo(BigInteger.valueOf(a.c.length)) < 0;
        ev("[\"chk\"," + op("and", op("le", "{\"c\":0}", i.r), op("lt", i.r, len)) + "," + ok
           + ",\"ArrayIndexOutOfBoundsException\",0]");
        if (!ok) finish("{\"fail\":\"ArrayIndexOutOfBoundsException\",\"line\":0}");
        String r = op("sel", "{\"in\":" + a.k + ",\"f\":\"arr\"}", i.r);
        // an element is a value of its type: this is known, not a decision of the method
        BigInteger half = BigInteger.ONE.shiftLeft(a.w - 1);
        ev("[\"know\"," + r + "," + half.negate() + "," + half.subtract(BigInteger.ONE) + "]");
        return new V(BigInteger.valueOf(a.c[i.c.intValue()]), r, a.w);
    }
    static V lit(int w, long v) { return new V(BigInteger.valueOf(v), "{\"c\":" + v + "}", w); }
    static V input(int k, int w, String text) { return new V(new BigInteger(text), "{\"in\":" + k + "}", w); }
    // A value stored where the declared type is at least as wide: unchanged.
    static V as(int w, V v) { return v.w == w ? v : new V(v.c, v.r, w); }
    static V cast(int w, V v) { return w >= v.w ? as(w, v) : new V(wrapv(w, v.c), wrapRef(w, v.r), w); }
    static V arith(String name, V a, V b, BigInteger v) {
        int w = Math.max(a.w, b.w);
        return new V(wrapv(w, v), wrapRef(w, op(name, a.r, b.r)), w);
    }
    static V add(V a, V b) { return arith("add", a, b, a.c.add(b.c)); }
    static V sub(V a, V b) { return arith("sub", a, b, a.c.subtract(b.c)); }
    static V mul(V a, V b) { return arith("mul", a, b, a.c.multiply(b.c)); }
    static void nonzero(V b) {
        boolean ok = b.c.signum() != 0;
        ev("[\"chk\"," + op("ne", b.r, "{\"c\":0}") + "," + ok + ",\"ArithmeticException\",0]");
        if (!ok) finish("{\"fail\":\"ArithmeticException\",\"line\":0}");
    }
    static V div(V a, V b) { nonzero(b); return arith("tdiv", a, b, a.c.divide(b.c)); }
    static V rem(V a, V b) { nonzero(b); return arith("trem", a, b, a.c.remainder(b.c)); }
    static V neg(V a) { return arith("sub", lit(a.w, 0), a, a.c.negate()); }
    static boolean cmp(String name, V a, V b, boolean taken) {
        ev("[\"br\"," + op(name, a.r, b.r) + "," + taken + ",0]"); return taken;
    }
    static boolean lt(V a, V b) { return cmp("lt", a, b, a.c.compareTo(b.c) < 0); }
    static boolean le(V a, V b) { return cmp("le", a, b, a.c.compareTo(b.c) <= 0); }
    static boolean gt(V a, V b) { return cmp("gt", a, b, a.c.compareTo(b.c) > 0); }
    static boolean ge(V a, V b) { return cmp("ge", a, b, a.c.compareTo(b.c) >= 0); }
    static boolean eq(V a, V b) { return cmp("eq", a, b, a.c.compareTo(b.c) == 0); }
    static boolean ne(V a, V b) { return cmp("ne", a, b, a.c.compareTo(b.c) != 0); }
    static void ret(V v) { finish("{\"ret\":" + v.r + ",\"value\":" + v.c + "}"); }
    static void ret(boolean v) { finish("{\"ret\":{\"c\":" + v + "},\"value\":" + v + "}"); }
}
