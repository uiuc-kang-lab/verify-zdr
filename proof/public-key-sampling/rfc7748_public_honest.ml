(* Cofactor classes on honest RFC 7748 outputs in the prime-order subgroup. *)
let NOISE_PUBLIC_BASE_DECODE = prove
 (`!m. noise_public_decode(purex25519(m,9)) = purex25519(m,9)`,
  GEN_TAC THEN MP_TAC(SPECL[`m:num`;`9`] PUREX25519_BOUND) THEN
  REWRITE_TAC[noise_public_decode] THEN DISCH_TAC THEN
  SUBGOAL_THEN `purex25519(m,9) < 2 EXP 255` ASSUME_TAC THENL
   [TRANS_TAC LT_TRANS `p_25519` THEN ASM_REWRITE_TAC[p_25519] THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]]);;

let NOISE_PUBLIC_BASE_CLASS = prove
 (`!m. noise_public_class(purex25519(m,9)) = purex25519(m*8,9)`,
  REWRITE_TAC[noise_public_class;NOISE_PUBLIC_BASE_DECODE;RFC7748_PEER_NUMERICAL_ACTION]);;

let NOISE_PUBLIC_BASE_RECOVERY = prove
 (`!m. purex25519((3*n_25519+1) DIV 8,noise_public_class(purex25519(m,9))) = purex25519(m,9)`,
  GEN_TAC THEN REWRITE_TAC[NOISE_PUBLIC_BASE_CLASS;RFC7748_PEER_NUMERICAL_ACTION;FIXED_BASE_ENCODING_EQUALITY] THEN
  AP_TERM_TAC THEN SIMP_TAC[GROUP_POW_EQ;GENERATOR_IN_GROUP_CARRIER_CURVE25519;GROUP_ELEMENT_ORDER_CURVE25519_C25519] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  SUBGOAL_THEN `8 * ((3*n_25519+1) DIV 8) = 3*n_25519+1` SUBST1_TAC THENL
   [REWRITE_TAC[n_25519] THEN CONV_TAC NUM_REDUCE_CONV; CONV_TAC NUMBER_RULE]);;

let NOISE_PUBLIC_HONEST_CLASSES = prove
 (`!s t. noise_public_class(rfcx25519(s,9))=noise_public_class(rfcx25519(t,9))
         <=> rfcx25519(s,9)=rfcx25519(t,9)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rfcx25519;NUM_REDUCE_CONV `9 MOD 2 EXP 255`] THEN
  MESON_TAC[NOISE_PUBLIC_BASE_RECOVERY]);;

let NOISE_PUBLIC_HONEST_NONZERO = prove
 (`!s. ~(noise_public_class(rfcx25519(s,9))=0)`,
  GEN_TAC THEN REWRITE_TAC[rfcx25519;NUM_REDUCE_CONV `9 MOD 2 EXP 255`;NOISE_PUBLIC_BASE_CLASS] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RFC7748_ZERO_COORDINATE_ORDER) THEN
  SIMP_TAC[PRIME_DIVPROD_EQ;PRIME_N25519;RFC7748_CLAMP_ORDER] THEN
  REWRITE_TAC[n_25519] THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let NOISE_PUBLIC_NONZERO_FIBRE = prove
 (`!(f:A ring) a P Q.
     integral_domain f /\ montgomery_curve(f,a,ring_1 f) P /\ montgomery_curve(f,a,ring_1 f) Q /\
     ~(montgomery_xmap f Q = ring_0 f)
     ==> (montgomery_xmap f P=montgomery_xmap f Q <=>
          P=Q \/ montgomery_neg(f,a,ring_1 f) Q=P)`,
  REWRITE_TAC[FORALL_OPTION_THM;FORALL_PAIR_THM;montgomery_xmap;montgomery_neg;option_INJ;option_DISTINCT] THEN
  MESON_TAC[FIXED_BASE_AFFINE_FIBRE]);;

let NOISE_PUBLIC_HONEST_FIBRE = prove
 (`!u seed P H. P IN group_carrier(curve25519x_group sqintmod_field) /\
     H IN group_carrier(curve25519x_group sqintmod_field) /\
     montgomery_xmap sqintmod_field P = ring_of_num sqintmod_field (noise_public_decode u) /\
     montgomery_xmap sqintmod_field H = ring_of_num sqintmod_field (noise_public_decode(rfcx25519(seed,9)))
     ==> (noise_public_class u = noise_public_class(rfcx25519(seed,9)) <=>
          group_pow (curve25519x_group sqintmod_field) P 8 = group_pow (curve25519x_group sqintmod_field) H 8 \/
          group_inv (curve25519x_group sqintmod_field) (group_pow (curve25519x_group sqintmod_field) H 8) =
          group_pow (curve25519x_group sqintmod_field) P 8)`,
  REPEAT STRIP_TAC THEN
  let f=`sqintmod_field` and group=`curve25519x_group sqintmod_field` in
  let pw p=list_mk_icomb "group_pow"[group;p;`8`] in
  let p=`P:((int#int)#(int#int))option` and h=`H:((int#int)#(int#int))option` in
  let carrier pt=REWRITE_RULE[IN] (REWRITE_RULE[MATCH_MP (ISPEC f CURVE25519X_GROUP)
    (CONJ FIELD_SQINTMOD_FIELD RING_CHAR_SQINTMOD_FIELD)] (MATCH_MP (ISPECL[group;pt;`8`] GROUP_POW)
       (ASSUME(vsubst [pt,`T0:((int#int)#(int#int))option`]
          `T0 IN group_carrier (curve25519x_group sqintmod_field)`)))) in
  MP_TAC(ISPECL[`u:num`;`rfcx25519(seed,9)`;p;h] NOISE_PUBLIC_CLASS_EQUALITY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL[f;`ring_of_num sqintmod_field A_25519`;pw p;pw h] NOISE_PUBLIC_NONZERO_FIBRE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;FIELD_SQINTMOD_FIELD;RING_CHAR_SQINTMOD_FIELD;
    CURVE25519X_GROUP;curve25519x;RING_OF_NUM_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(carrier p) THEN REWRITE_TAC[curve25519x;RING_OF_NUM_1];
    MP_TAC(carrier h) THEN REWRITE_TAC[curve25519x;RING_OF_NUM_1];
    MP_TAC(ISPECL[`rfcx25519(seed,9)`;h] NOISE_PUBLIC_CLASS_ACTION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM RING_OF_NUM_0] THEN
    MP_TAC(SPECL[`noise_public_class(rfcx25519(seed,9))`;`0`] NOISE_PUBLIC_EXTENSION_INJECTIVE) THEN
    REWRITE_TAC[NOISE_PUBLIC_CLASS_BOUND;NOISE_PUBLIC_HONEST_NONZERO;p_25519] THEN ARITH_TAC]);;
