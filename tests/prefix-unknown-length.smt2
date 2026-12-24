; Satisfiable (x = "a", y = "b"). The Nielsen splitter once read the unknown
; lengths of x and y as 0 and answered unsat.
(set-logic QF_S)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.range "a" "c")))
(assert (str.in_re y (re.range "a" "c")))
(assert (not (str.prefixof x y)))
(assert (not (str.prefixof y x)))
(check-sat)
