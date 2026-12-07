(* Both exceptional affine Edwards points and a zero Montgomery denominator
   are mapped to zero in the linked total conversion. *)
let EDWARDS_STANDARD_AFFINE_XMAP = prove
 (`!(f:A ring) c x y. y IN ring_carrier f ==>
    montgomery_xmap f (montgomery_of_edwards f c (x,y)) =
    ring_div f (ring_add f (ring_1 f) y)(ring_sub f (ring_1 f) y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[montgomery_of_edwards;montgomery_xmap] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[montgomery_xmap] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_SIMP_TAC[RING_SUB_REFL;RING_1;ring_div;RING_INV_0;RING_ADD;RING_MUL_RZERO;RING_ADD_RNEG;RING_MUL_LZERO;RING_INV;RING_SUB;RING_NEG] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC);;
let EDWARDS_STANDARD_DIV_SCALE = prove
 (`!(f:A ring) a b z. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\ z IN ring_carrier f /\ ~(z=ring_0 f) ==>
    ring_div f a b = ring_div f (ring_mul f a z) (ring_mul f b z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_div;RING_INV_MUL] THEN
  SUBGOAL_THEN `ring_mul f z (ring_inv f z):A = ring_1 f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul f (ring_mul f a (ring_inv f b)) (ring_mul f z (ring_inv f z)):A` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID;RING_MUL;RING_INV];RING_TAC THEN ASM_SIMP_TAC[RING_INV]]);;
let EDWARDS_STANDARD_AFFINE_SCALE = prove
 (`!(f:A ring) x y X Y Z T. field f /\ exprojective f (x,y)(X,Y,Z,T) ==>
    ring_div f (ring_add f (ring_1 f) y)(ring_sub f (ring_1 f) y)=
    ring_div f (ring_add f Z Y)(ring_sub f Z Y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[EXPROJECTIVE_ALT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`f:A ring`;`ring_add f (ring_1 f) y:A`;`ring_sub f (ring_1 f) y:A`;`Z:A`] EDWARDS_STANDARD_DIV_SCALE) THEN
  ASM_SIMP_TAC[RING_ADD;RING_1;RING_SUB;RING_ADD_RDISTRIB;RING_SUB_RDISTRIB;RING_MUL_LID]);;
let EDWARDS_STANDARD_PROJECTIVE_XMAP = prove
 (`!x y X Y Z T. exprojective(integer_mod_ring p_25519) (x,y)(X,Y,Z,T) ==>
    montgomery_xmap(integer_mod_ring p_25519)(curve25519_of_edwards25519(x,y)) =
    ring_div(integer_mod_ring p_25519) (ring_add(integer_mod_ring p_25519) Z Y)(ring_sub(integer_mod_ring p_25519) Z Y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[curve25519_of_edwards25519] THEN
  TRANS_TAC EQ_TRANS `ring_div(integer_mod_ring p_25519) (ring_add(integer_mod_ring p_25519) (ring_1(integer_mod_ring p_25519)) y)
    (ring_sub(integer_mod_ring p_25519) (ring_1(integer_mod_ring p_25519)) y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC EDWARDS_STANDARD_AFFINE_XMAP THEN ASM_MESON_TAC[exprojective];ALL_TAC] THEN
  MATCH_MP_TAC EDWARDS_STANDARD_AFFINE_SCALE THEN ASM_MESON_TAC[EDWARDS_NATIVE_GROUP_PARAMETERS]);;
