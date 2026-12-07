"""Lift the native section guards and bounded loop indices to complete template bytes."""

from check_large_zero import solve


def bounds(solver):
    prefix = """(set-logic ALL)
(declare-const s Int)(declare-const u Int)(declare-const cap Int)
(declare-const dst Int)(declare-const present Bool)(declare-const i Int)(declare-const n Int)
(declare-const user (Array Int (_ BitVec 8)))(declare-const sys (Array Int (_ BitVec 8)))
(declare-const system_head (Array Int (_ BitVec 8)))(declare-const eos (Array Int (_ BitVec 8)))
(declare-const role (Array Int (_ BitVec 8)))(declare-const tail (Array Int (_ BitVec 8)))
(assert (and (<= 0 s 16384)(<= 0 u 16384)(<= 0 cap 32768)))
(define-fun x () Int (ite present (+ s 30) 0))
(define-fun y () Int (+ x 17))
(define-fun z () Int (+ y u))
(define-fun need () Int (+ z 52))
(define-fun sysok () Bool (and (>= cap 19)(>= (- cap 19) s)(>= (- cap 19 s) 11)))
(define-fun accepted () Bool (and (> cap 0)(or (not present) sysok)
    (>= (- cap x) 17)(>= (- cap y) u)(>= (- cap z) 52)))
(define-fun source () (_ BitVec 8)
    (ite (and present (< i 19)) (select system_head i)
    (ite (and present (< i (+ 19 s))) (select sys (- i 19))
    (ite (and present (< i x)) (select eos (- i 19 s))
    (ite (< i y) (select role (- i x))
    (ite (< i z) (select user (- i y))
    (ite (< i need) (select tail (- i z)) #x00)))))))
(define-fun in ((a Int)(b Int)) Bool (and (<= a i)(< i (+ a b))))
(define-fun emit ((before (_ BitVec 8))(data (Array Int (_ BitVec 8)))(a Int)(n Int)) (_ BitVec 8)
    (ite (in a n)(select data (- i a)) before))
(define-fun physical () (_ BitVec 8)
  (emit (emit (emit (ite present (emit (emit (emit #x00 system_head 0 19) sys 19 s) eos (+ 19 s) 11) #x00)
   role x 17) user y u) tail z 52))
(define-fun v () Int (* 16 (div (- n 1) 16)))
"""
    goals = {
        "success_iff_full_template_fits": "(= accepted (<= need cap))",
        "none_fixed_overhead": "(=> (not present) (= need (+ u 69)))",
        "some_fixed_overhead": "(=> present (= need (+ u s 99)))",
        "production_allocation_fits": "(=> (and (not present) (= cap 32768)) (and accepted (<= need 16453)))",
        "observed_byte_equals_source": "(=> (and accepted (<= 0 i)(< i cap)) (= physical source))",
        "no_write_beyond_borrow": "(=> (and accepted (<= 0 i)(< i need)(<= 0 dst)(< (+ dst cap) 18446744073709551616)) (and (<= dst (+ dst i))(< (+ dst i) (+ dst cap) 18446744073709551616)))",
        "zero_tail": "(=> (and accepted (<= need i)(< i cap)) (= physical #x00))",
        "copy_partition_and_scalar_rank": "(=> (<= 1 n 16384) (and (<= 0 v)(= (mod v 16) 0)(<= 1 (- n v) 16)))",
        "vector_iteration_in_range": "(=> (and (<= 1 n 16384)(<= 0 i)(< i v)(= (mod i 16) 0)) (and (<= (+ i 16) v)(< (- v i 16) (- v i))))",
        "scalar_iteration_in_range": "(=> (and (<= 1 n 16384)(<= v i)(< i n)) (and (<= (+ i 1) n)(< (- n i 1) (- n i))))",
    }
    q = "".join(f"(push)(assert (not {v}))(check-sat)(pop)\n" for v in goals.values())
    return dict(zip(goals, solve(solver, prefix + q), strict=True))
