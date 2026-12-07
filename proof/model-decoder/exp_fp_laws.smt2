; Split at the @case markers. The runner checks each goal in a fresh Z3 instance.
; All free variables are arbitrary. Unsatisfiability of a negated law proves it.
(set-logic QF_FPBV)
(define-sort F () (_ FloatingPoint 8 24))
(define-sort W () (_ BitVec 32))
(define-fun decode ((w W)) F ((_ to_fp 8 24) w))
(define-fun canon ((w W)) W
  (ite (bvugt (bvand w #x7fffffff) #x7f800000) #x7fc00000 w))
(define-fun observe ((v F)) W
  (ite (fp.isNaN v) #x7fc00000 (fp.to_ieee_bv v)))
(define-fun negWord ((w W)) W (canon (bvxor w #x80000000)))
(define-fun add ((x F) (y F)) F (fp.add RNE x y))
(define-fun sub ((x F) (y F)) F (fp.sub RNE x y))
(define-fun mul ((x F) (y F)) F (fp.mul RNE x y))
(define-fun neg ((x F)) F (fp.neg x))
(define-fun hi () F (decode #x3f317200))
(define-fun lo () F (decode #x35bfbe8e))
(define-fun negHi () F (decode #xbf317200))
(define-fun negLo () F (decode #xb5bfbe8e))
(define-fun two () F (decode #x40000000))
(define-fun plusZero () F (decode #x00000000))
(define-fun minusZero () F (decode #x80000000))
(define-fun addComm ((x F) (y F)) Bool (= (add x y) (add y x)))
(define-fun mulComm ((x F) (y F)) Bool (= (mul x y) (mul y x)))
(define-fun rightSign ((x F) (y F)) Bool (= (mul x (neg y)) (neg (mul x y))))
(define-fun subNeg ((x F) (y F)) Bool (= (sub x y) (add x (neg y))))
(define-fun hiStep ((x F) (n F)) Bool (= (add x (mul n negHi)) (sub x (mul n hi))))
(define-fun loStep ((x F) (n F)) Bool (= (add x (mul n negLo)) (sub x (mul n lo))))
(declare-const w W)
(declare-const x F)
(declare-const y F)
(declare-const c F)

; @case canonical_encoding unsat
(push 1)
(assert (not (and (= (observe (decode w)) (canon w))
                  (= (observe (neg (decode w))) (negWord w))
                  (= (decode (canon w)) (decode w))
                  (= (decode (observe x)) x)
                  (= (canon (canon w)) (canon w))
                  (= (= (observe x) (observe y)) (= x y)))))
(check-sat)
(pop 1)

; @case mul_commutes unsat
(push 1)
(assert (not (mulComm x y)))
(check-sat)
(pop 1)

; @case add_commutes unsat
(push 1)
(assert (not (addComm x y)))
(check-sat)
(pop 1)

; @case negative_product_right unsat
(push 1)
(assert (not (rightSign x y)))
(check-sat)
(pop 1)

; @case negative_product_left unsat
(push 1)
(assert (distinct (mul (neg x) y) (neg (mul x y))))
(check-sat)
(pop 1)

; @case subtract_as_add_neg unsat
(push 1)
(assert (not (subNeg x y)))
(check-sat)
(pop 1)

; @case negative_coefficient unsat
(push 1)
; Instances of negative_product_right and subtract_as_add_neg.
(assert (rightSign y c))
(assert (subNeg x (mul y c)))
(assert (distinct (add x (mul y (neg c))) (sub x (mul y c))))
(check-sat-using smt)
(pop 1)

; @case double_by_addition unsat
(push 1)
(assert (distinct (add y y) (mul y two)))
(check-sat)
(pop 1)

; @case high_coefficient unsat
(push 1)
(assert (not (hiStep x y)))
(check-sat)
(pop 1)

; @case low_coefficient unsat
(push 1)
(assert (not (loStep x y)))
(check-sat)
(pop 1)

; @case compiled_remainder unsat
(push 1)
; Each of these four ground facts is an instance of the separately proved
; universal add_commutes, high_coefficient or low_coefficient law above.
(assert (addComm (mul y negHi) x))
(assert (hiStep x y))
(assert (addComm (mul y negLo) (add (mul y negHi) x)))
(assert (loStep (sub x (mul y hi)) y))
(assert (distinct (add (mul y negLo) (add (mul y negHi) x))
                  (sub (sub x (mul y hi)) (mul y lo))))
(check-sat-using smt)
(pop 1)

; @case boundary_encodings unsat
(push 1)
(assert (not (and
  (= (observe (add minusZero minusZero)) #x80000000)
  (= (observe (mul minusZero two)) #x80000000)
  (= (observe (add plusZero minusZero)) #x00000000)
  (= (observe (add minusZero (mul plusZero negHi))) #x80000000)
  (= (observe (sub minusZero (mul plusZero hi))) #x80000000)
  (= (observe (add minusZero (mul minusZero negHi))) #x00000000)
  (= (observe (sub minusZero (mul minusZero hi))) #x00000000)
  (= (observe (add (decode #x00000001) (decode #x00000001))) #x00000002)
  (= (observe (add (decode #x7f7fffff) (decode #x7f7fffff))) #x7f800000)
  (= (observe (mul (decode #xff800000) plusZero)) #x7fc00000)
  (= (observe (decode #xffa00001)) #x7fc00000))))
(check-sat)
(pop 1)

; @case changed_coefficient sat
(push 1)
; Taking +hi where the generated instruction loads -hi changes an ordinary finite result.
(assert (= x (decode #x3f800000)))
(assert (= y (decode #x3f800000)))
(assert (distinct (observe (add x (mul y hi))) (observe (sub x (mul y hi)))))
(check-sat)
(pop 1)

; @case incorrect_zero_negation sat
(push 1)
; Negation and subtraction from +0 differ on +0 despite IEEE numeric equality.
(assert (= x plusZero))
(assert (= (observe (neg x)) #x80000000))
(assert (= (observe (sub plusZero x)) #x00000000))
(assert (fp.eq (neg x) (sub plusZero x)))
(check-sat)
(pop 1)

; @case changed_rounding sat
(push 1)
; Directed rounding can break the negated-product rewrite even on normal finite inputs.
(assert (= x (decode #x3f800001)))
(assert (= y (decode #x3f800001)))
(assert (distinct (observe (fp.mul RTP x (neg y))) (observe (neg (fp.mul RTP x y)))))
(check-sat)
(pop 1)

; @case fused_rounding sat
(push 1)
; (1 + 2^-23)(1 - 2^-23) rounds to 1 before the separate subtraction.
(assert (= x (decode #x3f800001)))
(assert (= y (decode #x3f7ffffe)))
(assert (= (observe (add (mul x y) (decode #xbf800000))) #x00000000))
(assert (= (observe (fp.fma RNE x y (decode #xbf800000))) #xa8800000))
(check-sat)
(pop 1)
