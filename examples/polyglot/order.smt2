; No sorted pair of integers has a maximum strictly smaller than its second member.
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (< (ite (> x y) x y) y))
(check-sat)
