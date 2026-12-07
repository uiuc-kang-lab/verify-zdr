; The checker prepends the same finite/scorekey definitions used by the A64 machine cuts.
(declare-const a (_ BitVec 32))(declare-const b (_ BitVec 32))
(define-fun f ((v (_ BitVec 32))) (_ FloatingPoint 8 24) ((_ to_fp 8 24) v))
(push)(assert (distinct (finite a) (not (or (fp.isNaN (f a)) (fp.isInfinite (f a))))))(check-sat)(pop)
(assert (and (finite a) (finite b)))
(check-sat)
(push)(assert (distinct (bvult (scorekey a) (scorekey b)) (fp.lt (f a) (f b))))(check-sat)(pop)
(push)(assert (distinct (= (scorekey a) (scorekey b)) (fp.eq (f a) (f b))))(check-sat)(pop)
; Removing the minus-zero special case changes the observable first index.
(push)(assert (= a #x80000000))(assert (= b #x00000000))
(assert (and (fp.eq (f a) (f b)) (distinct (bvnot a) (scorekey b))))(check-sat)(pop)
; Replacing strict maximum selection with >= overwrites an earlier tie.
(push)(assert (and (fp.eq (f a) (f b)) (bvuge (scorekey b) (scorekey a))
                   (not (bvugt (scorekey b) (scorekey a)))))(check-sat)(pop)
