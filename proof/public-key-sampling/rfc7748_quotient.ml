(* The fixed-base sign quotient for the standard numerical RFC 7748 function. *)
needs "EC/x25519.ml";;

let FIXED_BASE_AFFINE_FIBRE = prove
 (`!(f:A ring) a x y u v.
      integral_domain f /\
      montgomery_curve(f,a,ring_1 f) (SOME(x,y)) /\
      montgomery_curve(f,a,ring_1 f) (SOME(u,v))
      ==> (x = u <=> (x,y) = (u,v) \/ (x,y) = (u,ring_neg f v))`,
  REWRITE_TAC[montgomery_curve; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC; MESON_TAC[]] THEN
  SUBGOAL_THEN `ring_pow f y 2 = ring_pow f v 2:A` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MUL_LID; RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `y:A`; `v:A`] INTEGRAL_DOMAIN_SQUARE_EQ) THEN
  ASM_REWRITE_TAC[]);;

let FIXED_BASE_XMAP_FIBRE = prove
 (`!(f:A ring) a P Q.
      integral_domain f /\ ~(P = NONE) /\ ~(Q = NONE) /\
      montgomery_curve(f,a,ring_1 f) P /\ montgomery_curve(f,a,ring_1 f) Q
      ==> (montgomery_xmap f P = montgomery_xmap f Q <=>
           P = Q \/ montgomery_neg(f,a,ring_1 f) Q = P)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              montgomery_xmap; montgomery_neg; option_INJ] THEN
  MESON_TAC[FIXED_BASE_AFFINE_FIBRE]);;

let FIXED_BASE_NUMERICAL_ACTION = prove
 (`!m. montgomery_xmap (integer_mod_ring p_25519)
        (group_pow curve25519_group C_25519 m) =
       ring_of_num (integer_mod_ring p_25519) (purex25519(m,9))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p_25519`; `m:num`; `9`; `C_25519`] PUREX25519) THEN
  REWRITE_TAC[CURVE25519X_CURVE25519_GROUP; FIELD_INTEGER_MOD_RING; PRIME_P25519;
              INTEGER_MOD_RING_CHAR; GENERATOR_IN_GROUP_CARRIER_CURVE25519] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[montgomery_xmap; C_25519; INTEGER_MOD_RING_CLAUSES; p_25519] THEN
  CONV_TAC INT_REDUCE_CONV);;

let FIXED_BASE_ENCODING_EQUALITY = prove
 (`!m n. purex25519(m,9) = purex25519(n,9) <=>
       montgomery_xmap (integer_mod_ring p_25519) (group_pow curve25519_group C_25519 m) =
       montgomery_xmap (integer_mod_ring p_25519) (group_pow curve25519_group C_25519 n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FIXED_BASE_NUMERICAL_ACTION; RING_OF_NUM_EQ; INTEGER_MOD_RING_CHAR] THEN
  MESON_TAC[PUREX25519_BOUND; CONG_IMP_EQ; CONG_REFL]);;

let FIXED_BASE_GROUP_SIGNS = prove
 (`!m n.
      (group_pow curve25519_group C_25519 m = group_pow curve25519_group C_25519 n \/
       group_inv curve25519_group (group_pow curve25519_group C_25519 n) =
       group_pow curve25519_group C_25519 m) <=>
      (m == n) (mod n_25519) \/ n_25519 divides (m+n)`,
  SIMP_TAC[GROUP_POW_EQ; GROUP_RINV_EQ; GROUP_POW; GSYM GROUP_POW_ADD;
           GROUP_POW_EQ_ID; GENERATOR_IN_GROUP_CARRIER_CURVE25519;
           GROUP_ELEMENT_ORDER_CURVE25519_C25519]);;

let FIXED_BASE_COPRIME_EIGHT = prove
 (`coprime(n_25519,8)`,
  REWRITE_TAC[n_25519] THEN CONV_TAC COPRIME_CONV);;

let FIXED_BASE_CLAMPED_POINT = prove
 (`!i. i < 2 EXP 251
       ==> ~(group_pow curve25519_group C_25519 (8*(2 EXP 251+i)) = NONE)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n_25519 divides 8*(2 EXP 251+i)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`curve25519_group`; `C_25519`; `8*(2 EXP 251+i)`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_CURVE25519; GROUP_ELEMENT_ORDER_CURVE25519_C25519;
                    CURVE25519_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `n_25519 divides (2 EXP 251+i)` MP_TAC THENL
   [MP_TAC(SPECL [`n_25519`; `8`; `2 EXP 251+i`] COPRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[FIXED_BASE_COPRIME_EIGHT]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN REWRITE_TAC[n_25519] THEN
  ASM_ARITH_TAC);;

let FIXED_BASE_RING_ONE = prove
 (`ring_1(integer_mod_ring p_25519) = &1`,
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; p_25519] THEN CONV_TAC INT_REDUCE_CONV);;

let FIXED_BASE_CURVE_FIBRE = prove
 (`!P Q. P IN group_carrier curve25519_group /\ Q IN group_carrier curve25519_group /\
        ~(P = NONE) /\ ~(Q = NONE)
        ==> (montgomery_xmap (integer_mod_ring p_25519) P =
             montgomery_xmap (integer_mod_ring p_25519) Q <=>
             P = Q \/ group_inv curve25519_group Q = P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CURVE25519_GROUP; IN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p_25519`; `&A_25519:int`;
                `P:(int#int)option`; `Q:(int#int)option`] FIXED_BASE_XMAP_FIBRE) THEN
  ASM_SIMP_TAC[FIXED_BASE_RING_ONE; FIELD_IMP_INTEGRAL_DOMAIN;
               FIELD_INTEGER_MOD_RING; PRIME_P25519]);;

let FIXED_BASE_ALREADY_CLAMPED = prove
 (`!i. i < 2 EXP 251
       ==> rfcx25519(8*(2 EXP 251+i),9) = purex25519(8*(2 EXP 251+i),9)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RFCX25519_PUREX25519 THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ARITH_TAC]);;

let RFC7748_FIXED_BASE_SIGN_QUOTIENT = prove
 (`!i j. i < 2 EXP 251 /\ j < 2 EXP 251
       ==> (rfcx25519(8*(2 EXP 251+i),9) = rfcx25519(8*(2 EXP 251+j),9) <=>
            (2 EXP 251+i == 2 EXP 251+j) (mod n_25519) \/
            n_25519 divides ((2 EXP 251+i)+(2 EXP 251+j)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FIXED_BASE_ALREADY_CLAMPED; FIXED_BASE_ENCODING_EQUALITY;
        FIXED_BASE_CURVE_FIBRE; FIXED_BASE_CLAMPED_POINT; GROUP_POW;
        GENERATOR_IN_GROUP_CARRIER_CURVE25519; FIXED_BASE_GROUP_SIGNS] THEN
  SIMP_TAC[CONG_MULT_LCANCEL_EQ; ONCE_REWRITE_RULE[COPRIME_SYM] FIXED_BASE_COPRIME_EIGHT;
           GSYM LEFT_ADD_DISTRIB] THEN
  MESON_TAC[COPRIME_DIVPROD; FIXED_BASE_COPRIME_EIGHT; DIVIDES_LMUL]);;

(* Exactly the two remainder tests used by public_key_sampling::same_quotient. *)
let RFC7748_FIXED_BASE_REMAINDERS = prove
 (`!i j. i < 2 EXP 251 /\ j < 2 EXP 251
      ==> (rfcx25519(8*(2 EXP 251+i),9) = rfcx25519(8*(2 EXP 251+j),9) <=>
           (2 EXP 251+i) MOD n_25519 = (2 EXP 251+j) MOD n_25519 \/
           ((2 EXP 251+i)+(2 EXP 251+j)) MOD n_25519 = 0)`,
  SIMP_TAC[RFC7748_FIXED_BASE_SIGN_QUOTIENT; CONG; DIVIDES_MOD]);;

(* RFC 7748 discards the top two and bottom three scalar bits. *)
let RFC7748_FIXED_BASE_INPUT_INDEX = prove
 (`!s. rfcx25519(s,9) =
       rfcx25519(8*(2 EXP 251+(s MOD 2 EXP 254) DIV 8),9)`,
  GEN_TAC THEN
  SUBGOAL_THEN `(s MOD 2 EXP 254) DIV 8 < 2 EXP 251` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIXED_BASE_ALREADY_CLAMPED] THEN REWRITE_TAC[rfcx25519] THEN
  SUBGOAL_THEN `s MOD 8 = s MOD 2 EXP 254 MOD 2 EXP 3` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_MOD_EXP_MIN] THEN ARITH_TAC; ALL_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN ARITH_TAC);;

let RFC7748_RAW_FIXED_BASE_REMAINDERS = prove
 (`!s t.
      let i = (s MOD 2 EXP 254) DIV 8 in
      let j = (t MOD 2 EXP 254) DIV 8 in
      (rfcx25519(s,9) = rfcx25519(t,9) <=>
       (2 EXP 251+i) MOD n_25519 = (2 EXP 251+j) MOD n_25519 \/
       ((2 EXP 251+i)+(2 EXP 251+j)) MOD n_25519 = 0)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ONCE_REWRITE_TAC[RFC7748_FIXED_BASE_INPUT_INDEX] THEN
  MATCH_MP_TAC RFC7748_FIXED_BASE_REMAINDERS THEN ARITH_TAC);;
