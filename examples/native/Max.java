public class Max {
    //@ ensures \result >= a && \result >= b;
    //@ ensures \result == a || \result == b;
    public static int maximum(int a, int b) { return a > b ? a : b; }
}
