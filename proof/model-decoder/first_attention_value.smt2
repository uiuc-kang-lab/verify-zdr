; Extend norm_fp.smt2, with a = raw cache V and b = the single raw head score.
(define-fun finite_score () Bool (bvult (bvand b #x7fffffff) #x7f800000))
(define-fun coefficient () Word (ite finite_score #x3f800000 #x7fc00000))
(define-fun output () Word (add #x00000000 (mul a coefficient)))
; Legacy Arm DN=0 gives priority to the left operand's NaN here, even when
; both inputs to FMUL are quiet NaNs. Adding positive zero changes -0 to +0 under RNE.
(define-fun raw_result () Word
  (ite (nan a) (ite dn #x7fc00000 (quiet a))
    (ite finite_score (ite (= a #x80000000) #x00000000 a) #x7fc00000)))
(define-fun source_result () Word
  (ite finite_score
    (ite (= a #x80000000) #x00000000 (canonical a)) #x7fc00000))
(define-fun source_product () Word
  (encode (fp.mul RNE (value coefficient) (value (canonical a)))))
(define-fun source_fold () Word
  (encode (fp.add RNE (value #x00000000) (value source_product))))
