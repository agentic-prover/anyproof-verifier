/*@ assigns \nothing;
    ensures \result >= a && \result >= b;
    ensures \result == a || \result == b;
*/
int maximum(int a, int b) { return a > b ? a : b; }
