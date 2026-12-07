(* Public cofactor projection of received X25519 encodings in the Noise game.
   The game's exponent 8 is a fixed public integer, without RFC scalar clamping. *)
needs "EC/x25519.ml";;

let noise_public_decode = new_definition
 `noise_public_decode u = (u MOD 2 EXP 255) MOD p_25519`;;

let noise_public_class = new_definition
 `noise_public_class u = purex25519(8,noise_public_decode u)`;;

let noise_public_double = new_definition
 `noise_public_double (x:int,z:int) =
      ((x pow 2-z pow 2) pow 2 rem &p_25519,
       (&4*x*z*(x pow 2 + &486662*x*z + z pow 2)) rem &p_25519)`;;

let noise_public_project = new_definition
 `noise_public_project (x:int,z:int) =
    let a=num_of_int(x rem &p_25519) and b=num_of_int(z rem &p_25519) in
    if b=0 then 0 else (a * inverse_mod p_25519 b) MOD p_25519`;;

let NOISE_PUBLIC_DOUBLE = prove
 (`!x z:int. montgomery_xzdouble curve25519 (x,z) = noise_public_double(x,z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_public_double;curve25519;montgomery_xzdouble;
    A_25519;INTEGER_MOD_RING_CLAUSES;PAIR_EQ] THEN REPEAT CONJ_TAC THEN
  CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;

let NOISE_PUBLIC_INITIAL_PAIR = prove
 (`!u:int. montgomery_xzdiffadd curve25519 (u,&1) (u,&1) (&1,&0) =
          ((&4 * u pow 2) rem &p_25519, (&4*u) rem &p_25519)`,
  GEN_TAC THEN REWRITE_TAC[montgomery_xzdiffadd;curve25519;INTEGER_MOD_RING_CLAUSES;PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;

let NOISE_PUBLIC_LADDER_EIGHT =
 let steps=map (fun n -> CONV_RULE (DEPTH_CONV NUM_RED_CONV) (SPEC (mk_small_numeral n) (GEN `n:num` x25519_ladder)))
               [8;4;2;1;0] in
 prove(`!u:int. FST(x25519_ladder 8 (u,&1)) =
    noise_public_double(noise_public_double(noise_public_double
        ((&4*u pow 2) rem &p_25519,(&4*u) rem &p_25519)))`,
  let all_double=prove(`!p:int#int. montgomery_xzdouble curve25519 p=noise_public_double p`,
    REWRITE_TAC[FORALL_PAIR_THM;NOISE_PUBLIC_DOUBLE]) in
  GEN_TAC THEN REWRITE_TAC (steps @ [x25519_ladderstep;FST;SND;NOISE_PUBLIC_INITIAL_PAIR;all_double]));;

let NOISE_PUBLIC_PROJECT_PAIR = prove
 (`!q:int#int. (let (X,Z)=q in
      let x=num_of_int(X rem &p_25519) and z=num_of_int(Z rem &p_25519) in
      if z=0 then 0 else (x * inverse_mod p_25519 z) MOD p_25519) = noise_public_project q`,
  REWRITE_TAC[FORALL_PAIR_THM;noise_public_project;LET_DEF;LET_END_DEF]);;

let NOISE_PUBLIC_THREE_DOUBLINGS = prove
 (`!u. noise_public_class u =
     let x=noise_public_decode u in
     if x=0 then 0 else
      noise_public_project(noise_public_double(noise_public_double(noise_public_double
       ((&4 * (&x) pow 2) rem &p_25519, (&4 * &x) rem &p_25519))))`,
  GEN_TAC THEN CONV_TAC(RAND_CONV let_CONV) THEN
  REWRITE_TAC[noise_public_class;purex25519_def;NOISE_PUBLIC_PROJECT_PAIR;
              NOISE_PUBLIC_LADDER_EIGHT;noise_public_decode;MOD_MOD_REFL]);;

let NOISE_PUBLIC_CLASS_BOUND = prove
 (`!u. noise_public_class u < p_25519`, REWRITE_TAC[noise_public_class;PUREX25519_BOUND]);;

(* Every field input, including the nonsquares in the base field, has an actual
   lift on Curve25519 over the pinned quadratic extension. *)
let NOISE_PUBLIC_LIFT = prove
 (`!u. ?Q. Q IN group_carrier (curve25519x_group sqintmod_field) /\
          montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field u`,
  GEN_TAC THEN SIMP_TAC[FIELD_SQINTMOD_FIELD;RING_CHAR_SQINTMOD_FIELD;CURVE25519X_GROUP] THEN
  REWRITE_TAC[IN;EXISTS_OPTION_THM;montgomery_curve;curve25519x] THEN
  ASM_CASES_TAC `ring_of_num sqintmod_field u = ring_0 sqintmod_field` THEN
  ASM_REWRITE_TAC[montgomery_xmap] THEN ONCE_REWRITE_TAC[EXISTS_PAIR_THM] THEN REWRITE_TAC[montgomery_curve] THEN
  EXISTS_TAC `ring_of_num sqintmod_field u` THEN ASM_REWRITE_TAC[montgomery_xmap;RING_OF_NUM] THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q <=> ~(p ==> ~q)`] THEN SIMP_TAC[RING_OF_NUM_1;RING_MUL_LID;RING_POW] THEN
  REWRITE_TAC[NOT_IMP;GSYM RING_OF_INT_OF_NUM;RING_OF_INT_CLAUSES] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES;RING_OF_INT_OF_NUM;SQUARE_ROOTS_SQINTMOD_FIELD]);;

let NOISE_PUBLIC_CLASS_ACTION = prove
 (`!u Q. Q IN group_carrier(curve25519x_group sqintmod_field) /\
     montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field (noise_public_decode u)
     ==> montgomery_xmap sqintmod_field (group_pow (curve25519x_group sqintmod_field) Q 8) =
         ring_of_num sqintmod_field (noise_public_class u)`,
  SIMP_TAC[noise_public_class;PUREX25519;FIELD_SQINTMOD_FIELD;RING_CHAR_SQINTMOD_FIELD]);;

let NOISE_PUBLIC_CLASS_EQUALITY = prove
 (`!u v P Q. P IN group_carrier(curve25519x_group sqintmod_field) /\
             Q IN group_carrier(curve25519x_group sqintmod_field) /\
     montgomery_xmap sqintmod_field P = ring_of_num sqintmod_field (noise_public_decode u) /\
     montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field (noise_public_decode v)
     ==> (noise_public_class u = noise_public_class v <=>
          montgomery_xmap sqintmod_field (group_pow (curve25519x_group sqintmod_field) P 8) =
          montgomery_xmap sqintmod_field (group_pow (curve25519x_group sqintmod_field) Q 8))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let step u q=MP_TAC(ISPECL [u;q] NOISE_PUBLIC_CLASS_ACTION) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC in
  step `u:num` `P:((int#int)#(int#int))option` THEN
  step `v:num` `Q:((int#int)#(int#int))option` THEN
  SIMP_TAC[RING_OF_NUM_EQ;RING_CHAR_SQINTMOD_FIELD;CONG;MOD_LT;NOISE_PUBLIC_CLASS_BOUND]);;

let NOISE_PUBLIC_EXTENSION_INJECTIVE = prove
 (`!m n. m < p_25519 /\ n < p_25519 ==>
   (ring_of_num sqintmod_field m=ring_of_num sqintmod_field n <=> m=n)`,
  SIMP_TAC[RING_OF_NUM_EQ;RING_CHAR_SQINTMOD_FIELD;CONG;MOD_LT]);;

let NOISE_PUBLIC_NUMERICAL_COMPOSE = prove
 (`!m n u. purex25519(n,purex25519(m,u))=purex25519(m*n,u)`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `P:((int#int)#(int#int))option` STRIP_ASSUME_TAC (SPEC `u:num` NOISE_PUBLIC_LIFT) THEN
  let f=`sqintmod_field` and pt=`P:((int#int)#(int#int))option` in
  let take n u p=ISPECL[f;n;u;p] PUREX25519 in
  let group=`curve25519x_group sqintmod_field` in
  let pow p n=list_mk_icomb "group_pow"[group;p;n] in
  let rules=[FIELD_SQINTMOD_FIELD;RING_CHAR_SQINTMOD_FIELD;GROUP_POW] in
  MP_TAC(take `m:num` `u:num` pt) THEN ASM_REWRITE_TAC rules THEN DISCH_TAC THEN
  MP_TAC(take `n:num` `purex25519(m,u)` (pow pt `m:num`)) THEN ASM_SIMP_TAC rules THEN
  MP_TAC(take `m*n:num` `u:num` pt) THEN ASM_SIMP_TAC(GROUP_POW_MUL::rules) THEN
  MESON_TAC[PUREX25519_BOUND;NOISE_PUBLIC_EXTENSION_INJECTIVE]);;

let NOISE_PUBLIC_CLAMP_FACTOR = prove
 (`!s. 2 EXP 254 + (s MOD 2 EXP 254 - s MOD 8) =
       8 * (2 EXP 251 + (s MOD 2 EXP 254) DIV 8)`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [ARITH_RULE `s MOD 8=s MOD 2 EXP 3`] THEN
  SUBGOAL_THEN `s MOD 2 EXP 3 = (s MOD 2 EXP 254) MOD 2 EXP 3` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_MOD_EXP_MIN] THEN ARITH_TAC; ARITH_TAC]);;

let NOISE_PUBLIC_RFC_FACTOR = prove
 (`!s u. rfcx25519(s,u) =
     purex25519(2 EXP 251 + (s MOD 2 EXP 254) DIV 8,noise_public_class u)`,
  REWRITE_TAC[rfcx25519;NOISE_PUBLIC_CLAMP_FACTOR;noise_public_class;noise_public_decode;
              NOISE_PUBLIC_NUMERICAL_COMPOSE;PUREX25519_MOD]);;

let NOISE_PUBLIC_CLASS_DH = prove
 (`!s u v. noise_public_class u=noise_public_class v ==> rfcx25519(s,u)=rfcx25519(s,v)`,
  SIMP_TAC[NOISE_PUBLIC_RFC_FACTOR]);;

let NOISE_PUBLIC_TABLE_MEMBERSHIP = prove
 (`!u stored. MEM (noise_public_class u) (MAP noise_public_class stored) <=>
       ?v. MEM v stored /\ noise_public_class u=noise_public_class v`,
  REWRITE_TAC[MEM_MAP] THEN MESON_TAC[]);;
