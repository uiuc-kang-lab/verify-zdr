; Normalize the exact ratio into [1,2) and remove its leading quotient bit.
(set-logic QF_NIA)
(declare-const num Int)
(declare-const den Int)
(assert (and (<= 8388608 num) (< num 16777216) (<= 8388608 den) (< den 16777216)))
(define-fun scaled () Int (ite (< num den) (* 2 num) num))
(push)
(check-sat)
(assert (not (and (<= 0 (- scaled den)) (< (- scaled den) den) (< scaled 33554432))))
(check-sat)
(pop)

; q and rem represent the exact numerator q*den+rem. Advancing the
; native loop doubles this numerator and appends one binary quotient bit.
(declare-const q Int)
(declare-const rem Int)
(assert (and (<= 1 q) (< q 8388608) (<= 0 rem) (< rem den)))
(define-fun take () Bool (>= (* 2 rem) den))
(define-fun nextq () Int (+ (* 2 q) (ite take 1 0)))
(define-fun nextr () Int (- (* 2 rem) (ite take den 0)))
(push)
(check-sat)
(assert (not (and (= (+ (* nextq den) nextr) (* 2 (+ (* q den) rem)))
                  (<= 0 nextr) (< nextr den) (< nextq 16777216)
                  (< (* 2 rem) 33554432))))
(check-sat)
(pop)

; In units of the retained subnormal significand the exact discarded
; fraction is (lost*den+rem)/(2*half*den). Compare it directly to 1/2.
(declare-const half Int)
(declare-const lost Int)
(assert (and (<= 1 half) (<= half 8388608) (<= 0 lost) (< lost (* 2 half))))
(define-fun excess () Int (+ (* (- lost half) den) rem))
(push)
(check-sat)
(assert (not (and (= (> excess 0) (or (> lost half) (and (= lost half) (> rem 0))))
                  (= (= excess 0) (and (= lost half) (= rem 0))))))
(check-sat)
(pop)

; Replacing r/den by class/4 preserves zero, ordering relative to the
; normal midpoint, and every subnormal midpoint after discarding k>=1 bits.
(define-fun class () Int (ite (= rem 0) 0
 (ite (< (* 2 rem) den) 1 (ite (= (* 2 rem) den) 2 3))))
(define-fun witness-excess () Int (+ (* 4 (- lost half)) class))
(push)
(check-sat)
(assert (not (and (= (= rem 0) (= class 0))
                  (= (> (* 2 rem) den) (> class 2))
                  (= (= (* 2 rem) den) (= class 2))
                  (= (> excess 0) (> witness-excess 0))
                  (= (= excess 0) (= witness-excess 0)))))
(check-sat)
(pop)
