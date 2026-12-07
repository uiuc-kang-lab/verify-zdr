; Manually lifted live blocks in check_embedding.py. Unsigned, 64-bit
; byte offsets and registers except for x86 div r14d and the selected word.
(set-logic QF_BV)
(define-sort W () (_ BitVec 64))
(declare-const i W)
(declare-const token W)
(declare-const old (_ BitVec 32))
(declare-const lo (_ BitVec 8))
(declare-const hi (_ BitVec 8))
(define-fun width () W (_ bv1024 64))
(define-fun n () W (_ bv155582464 64))
(define-fun bytes () W (bvadd n n))
(define-fun next () W (bvadd i (_ bv1 64)))
(define-fun twice ((x W)) W (bvadd x x))
(define-fun column ((x W)) W (bvurem x width))
(define-fun odd () W (bvadd (twice i) (_ bv1 64)))
(assert (bvult i n))
(check-sat)
; At the head: rsi=i, rdi=2i+1, rcx=4i, r11=i mod 1024,
; r13=n, r14=1024, rbx=2n, rbp=2. Table, stack and output
; bases and register r12=token are preserved across the back edge.
(define-fun dividend () (_ BitVec 32) ((_ extract 31 0) i))
(define-fun quotient () W ((_ zero_extend 32) (bvudiv dividend (_ bv1024 32))))
(define-fun remainder32 () W ((_ zero_extend 32) (bvurem dividend (_ bv1024 32))))
(define-fun low-offset () W (bvsub odd (_ bv1 64)))
(define-fun word () (_ BitVec 32) (concat hi lo #x0000))
(define-fun mask () (_ BitVec 32) (bvneg (ite (= quotient token) #x00000001 #x00000000)))
(define-fun stored () (_ BitVec 32) (bvxor old (bvand (bvxor word old) mask)))
(define-fun inc-col () W (bvadd (column i) (_ bv1 64)))
(assert (not (and
  ; 32-bit divide path, nonzero divisor, no quotient overflow, BF16 tag.
  (= (bvlshr (bvor i width) (_ bv32 64)) (_ bv0 64))
  (= quotient (bvudiv i width)) (= remainder32 (column i))
  ; The pair of byte loads and the 4-byte output read/write have public offsets.
  (= low-offset (twice i)) (bvult low-offset bytes) (bvult odd bytes)
  (bvult remainder32 width)
  (= stored (ite (= token (bvudiv i width)) word old))
  ; Update every varying loop register needed on the next iteration.
  (= (ite (= inc-col width) (_ bv0 64) inc-col) (column next))
  (= (bvadd odd (_ bv2 64)) (bvadd (twice next) (_ bv1 64)))
  (= (bvadd (twice (twice i)) (_ bv4 64)) (twice (twice next)))
  (bvugt next i) (bvule next n)
  (= (= next n) (= i (bvsub n (_ bv1 64)))))))
(check-sat)
; For an arbitrary output column, track its value after every prefix. The
; scan reads immutable weights, so the loaded BF16 word at its target index
; is the selected word. Other indices can carry arbitrary bits.
(reset-assertions)
(declare-const k W)
(declare-const selected (_ BitVec 32))
(define-fun target () W (bvadd (bvmul token width) k))
(define-fun after ((prefix W)) (_ BitVec 32)
  (ite (bvult target prefix) selected #x00000000))
(define-fun updated () (_ BitVec 32)
  (ite (= (column i) k) stored (after i)))
(assert (bvult token (_ bv151936 64)))
(assert (bvult k width))
(assert (bvult i n))
(assert (=> (= (column i) k) (= old (after i))))
(assert (=> (= i target) (= word selected)))
(check-sat)
(assert (not (and
  (= (after (_ bv0 64)) #x00000000)
  (= (= i target) (and (= (bvudiv i width) token) (= (column i) k)))
  (= updated (after next))
  (= (after n) selected))))
(check-sat)
