; Legacy AArch64 FP32 scalar and vector arithmetic. FPCR.RMode=00, FZ/FIZ/AH
; and exception enables clear. Only Default NaN is variable. FPSR is unobserved.
(set-logic QF_FPBV)
(define-sort Word () (_ BitVec 32))
(define-sort F32 () (_ FloatingPoint 8 24))
(declare-const a Word)
(declare-const b Word)
(declare-const dn Bool)
(define-fun value ((x Word)) F32 ((_ to_fp 8 24) x))
(define-fun nan ((x Word)) Bool (bvugt (bvand x #x7fffffff) #x7f800000))
(define-fun signal ((x Word)) Bool (and (nan x) (= (bvand x #x00400000) #x00000000)))
(define-fun quiet ((x Word)) Word (bvor x #x00400000))
(define-fun canonical ((x Word)) Word (ite (nan x) #x7fc00000 x))
; Never use the unspecified fp.to_ieee_bv encoding of a NaN.
(define-fun encode ((x F32)) Word (ite (fp.isNaN x) #x7fc00000 (fp.to_ieee_bv x)))
(define-fun finish ((x Word) (y Word) (result F32)) Word
  (ite (or (nan x) (nan y))
    (ite dn #x7fc00000 (ite (signal x) (quiet x) (ite (signal y) (quiet y)
                       (ite (nan x) (quiet x) (quiet y)))))
    (encode result)))
(define-fun add ((x Word) (y Word)) Word (finish x y (fp.add RNE (value x) (value y))))
(define-fun mul ((x Word) (y Word)) Word (finish x y (fp.mul RNE (value x) (value y))))
(define-fun div32 ((x Word) (y Word)) Word (finish x y (fp.div RNE (value x) (value y))))
; Each canonical operation agrees with the source convention, including signed
; zero, infinities, gradual underflow and NaNs. Scale multiplies in reversed
; register order: equality after canonicalization must hold in that order too.
