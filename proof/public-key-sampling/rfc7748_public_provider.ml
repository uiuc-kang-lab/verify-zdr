(* dalek_source_step and dalek_public_pair are extracted from the locked Rust sources. *)
let DALEK_PUBLIC_SOURCE_STEP = prove
 (`!q x z u w:int. dalek_source_step q ((x,z),(u,w)) =
      (montgomery_xzdouble curve25519 (x,z),
       montgomery_xzdiffadd curve25519 (q,&1) (u,w) (x,z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_source_step;LET_DEF;LET_END_DEF;
    montgomery_xzdouble;montgomery_xzdiffadd;curve25519;A_25519;
    INTEGER_MOD_RING_CLAUSES;PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;

let DALEK_PUBLIC_ORIENTED_STEP = prove
 (`!q prev b pq. dalek_select_pair F b (dalek_source_step (&q) (dalek_select_pair prev b pq)) =
     x25519_ladderstep b (&q,&1) (dalek_select_pair F prev pq)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`;`z:int`;`u:int`;`w:int`] THEN
  BOOL_CASES_TAC `prev:bool` THEN BOOL_CASES_TAC `b:bool` THEN
  ASM_REWRITE_TAC[dalek_select_pair;FST;SND;DALEK_PUBLIC_SOURCE_STEP;
                  x25519_ladderstep;PAIR_EQ;DALEK_PEER_DIFF_SYM]);;

let DALEK_PUBLIC_LADDER_BIT = prove
 (`!q n b. ~(2*n + (if b then 1 else 0) = 0) ==>
       x25519_ladder (2*n + (if b then 1 else 0)) (&q,&1) =
       x25519_ladderstep b (&q,&1) (x25519_ladder n (&q,&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [x25519_ladder] THEN ASM_REWRITE_TAC[] THEN
  BOOL_CASES_TAC `b:bool` THEN
  ASM_SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;DIV_MULT;MOD_MULT;ARITH;ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES]);;

let DALEK_PUBLIC_PREFIX_STEP = prove
 (`!q n prev b pq. ~(2*n+(if b then 1 else 0)=0) /\
       dalek_select_pair F prev pq = x25519_ladder n (&q,&1)
       ==> dalek_select_pair F b (dalek_source_step (&q) (dalek_select_pair prev b pq)) =
           x25519_ladder (2*n+(if b then 1 else 0)) (&q,&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DALEK_PUBLIC_ORIENTED_STEP; DALEK_PUBLIC_LADDER_BIT]);;

let DALEK_PUBLIC_FOUR_BITS = prove
 (`!q. dalek_public_pair q = x25519_ladder 8 (&q,&1)`,
  let start = prove
   (`dalek_select_pair F F ((&1:int,&0:int),(&q:int,&1:int)) = x25519_ladder 0 (&q,&1)`,
    REWRITE_TAC[dalek_select_pair;DALEK_PEER_LADDER_ZERO]) in
  let advance result (n,p,b) =
    let th = SPECL[`q:num`;mk_small_numeral n;p;b] DALEK_PUBLIC_PREFIX_STEP in
    let cut = REWRITE_RULE[] (CONV_RULE (DEPTH_CONV NUM_RED_CONV)
                  (REWRITE_RULE[] th)) in
    MATCH_MP cut result in
  let result = List.fold_left advance start
     [0,`F`,`T`; 1,`T`,`F`; 2,`F`,`F`; 4,`F`,`F`] in
  GEN_TAC THEN REWRITE_TAC[dalek_public_pair;LET_DEF;LET_END_DEF;dalek_select_pair] THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE[dalek_select_pair] result));;

let DALEK_PUBLIC_INVERSION = prove
 (`!z. dalek_public_invert z = dalek_field_power z (2 EXP 255 - 21)`,
  GEN_TAC THEN REWRITE_TAC[dalek_public_invert;LET_DEF;LET_END_DEF;
                           DALEK_POWER_MUL;DALEK_POWER_SQR] THEN
  AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let dalek_public_affine = new_definition
 `dalek_public_affine (x:int,z:int) =
    (num_of_int(x rem &p_25519) * dalek_public_invert(num_of_int(z rem &p_25519))) MOD p_25519`;;

let DALEK_PUBLIC_AFFINE = prove
 (`!pair. dalek_public_affine pair = noise_public_project pair`,
  REWRITE_TAC[FORALL_PAIR_THM;dalek_public_affine;noise_public_project;LET_DEF;LET_END_DEF;
              DALEK_PUBLIC_INVERSION;REWRITE_RULE[GSYM P_25519] DALEK_AFFINE_QUOTIENT] THEN
  MAP_EVERY X_GEN_TAC [`x:int`;`z:int`] THEN
  SUBGOAL_THEN `num_of_int(z rem &p_25519) < p_25519` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0:int < &p_25519` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LT;p_25519] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_SIMP_TAC[GSYM INT_OF_NUM_LT;INT_OF_NUM_OF_INT;INT_REM_POS_EQ;
                   INT_ARITH `&0:int < n ==> ~(n = &0)`;INT_LT_REM]];
    ASM_SIMP_TAC[MOD_LT]]);;

let dalek_public_projection = new_definition
 `dalek_public_projection wire =
    dalek_public_affine(FST(dalek_public_pair(noise_public_decode wire)))`;;

let DALEK_PUBLIC_PROJECTION = prove
 (`!wire. dalek_public_projection wire = noise_public_class wire`,
  GEN_TAC THEN REWRITE_TAC[dalek_public_projection;DALEK_PUBLIC_AFFINE;DALEK_PUBLIC_FOUR_BITS;
      NOISE_PUBLIC_LADDER_EIGHT;NOISE_PUBLIC_THREE_DOUBLINGS;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[noise_public_double;noise_public_project;LET_DEF;LET_END_DEF;p_25519] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[NUM_OF_INT_OF_NUM]);;

let DALEK_PUBLIC_ROUTER_MEMBERSHIP = prove
 (`!wire stored. MEM (dalek_public_projection wire) (MAP dalek_public_projection stored) <=>
     ?prior. MEM prior stored /\ noise_public_class wire = noise_public_class prior`,
  REWRITE_TAC[MEM_MAP;DALEK_PUBLIC_PROJECTION] THEN MESON_TAC[]);;
