(* Stock EC/x25519 recursion, specialized to the basepoint. *)
let DALEK_STOCK_LADDER_ZERO = prove
 (`x25519_ladder 0 (&9,&1) = ((&1,&0),(&9,&1))`,
  GEN_REWRITE_TAC LAND_CONV [x25519_ladder] THEN REWRITE_TAC[]);;

let DALEK_STOCK_LADDER_BIT = prove
 (`!n b. ~(2*n + bitval b=0) ==>
      x25519_ladder (2*n+bitval b) (&9,&1) =
      x25519_ladderstep b (&9,&1) (x25519_ladder n (&9,&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [x25519_ladder] THEN ASM_REWRITE_TAC[] THEN
  BOOL_CASES_TAC `b:bool` THEN
  ASM_SIMP_TAC[BITVAL_CLAUSES;DIV_MULT_ADD;MOD_MULT_ADD;DIV_MULT;MOD_MULT;
               ARITH;ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES]);;

let DALEK_STOCK_PREFIX_INDEX = prove
 (`!raw:int256. !j. j<255 ==>
    val raw DIV 2 EXP(255-SUC j) =
      2*(val raw DIV 2 EXP(255-j)) + bitval(bit(254-j) raw)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`raw:int256`;`254-j`] DALEK_PREFIX_STEP) THEN
  ASM_SIMP_TAC[ARITH_RULE `j<255 ==> 255-SUC j=254-j`;
               ARITH_RULE `j<255 ==> 254-j+1=255-j`]);;

let DALEK_STOCK_PREFIX_SUCC = prove
 (`!raw:int256. !j. 2 EXP 254 <= val raw /\ j<255 ==>
     x25519_ladder (val raw DIV 2 EXP(255-SUC j)) (&9,&1) =
     x25519_ladderstep (bit(254-j) raw) (&9,&1)
        (x25519_ladder (val raw DIV 2 EXP(255-j)) (&9,&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let idx = MATCH_MP (SPECL [`raw:int256`;`j:num`] DALEK_STOCK_PREFIX_INDEX)
    (ASSUME `j<255`) in
  let app = SPECL [`val(raw:int256) DIV 2 EXP(255-j)`;`bit(254-j) (raw:int256)`] DALEK_STOCK_LADDER_BIT in
  MATCH_MP_TAC (REWRITE_RULE[GSYM idx] app) THEN
  SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ; NOT_LT] THEN
  TRANS_TAC LE_TRANS `2 EXP 254` THEN ASM_REWRITE_TAC[LE_EXP; ARITH] THEN ARITH_TAC);;

(* The local arithmetic step and local-to-stock coordinate conversion remain
   universally quantified. The orientation premise can be discharged directly
   with DALEK_STOCK_ORIENTED_STEP. *)
let DALEK_STOCK_TRAJECTORY_FROM_ORIENTATION = prove
 (`!diff:A#A->A#A. !repr:A#A->(int#int)#(int#int). !initial:A#A.
   repr initial = ((&1,&0),(&9,&1)) /\
   (!prev b pq. dalek_select_pair F b (repr(diff(dalek_select_pair prev b pq))) =
      x25519_ladderstep b (&9,&1) (dalek_select_pair F prev (repr pq)))
   ==> !raw:int256. 2 EXP 254 <= val raw /\ val raw < 2 EXP 255 ==>
      !j. j<=255 ==>
       dalek_select_pair F (dalek_previous_bit raw j)
         (repr(dalek_ladder_trajectory raw diff initial j)) =
       x25519_ladder (val raw DIV 2 EXP(255-j)) (&9,&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[dalek_previous_bit;dalek_select_pair;dalek_ladder_trajectory;
                 SUB_0;DIV_LT;DALEK_STOCK_LADDER_ZERO];
    DISCH_TAC THEN
    SUBGOAL_THEN `j<255 /\ j<=255` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[DALEK_PREVIOUS_SUCC;dalek_ladder_trajectory;DALEK_STOCK_PREFIX_SUCC]]);;
let DALEK_STOCK_TRAJECTORY =
  MATCH_MP
   (ISPECL [`dalek_rfc7748_step 9`;`dalek_integer_pair`;`((1,0),(9,1))`]
           DALEK_STOCK_TRAJECTORY_FROM_ORIENTATION)
   (CONJ (prove(`dalek_integer_pair ((1,0),(9,1)) =
                 ((&1:int,&0),(&9,&1))`, REWRITE_TAC[dalek_integer_pair]))
         DALEK_STOCK_ORIENTED_STEP);;
let DALEK_STOCK_CLAMPED_RANGE = prove
 (`!seed:int256. 2 EXP 254 <= val(dalek_clamped_scalar seed) /\
                 val(dalek_clamped_scalar seed) < 2 EXP 255`,
  GEN_TAC THEN MP_TAC(SPEC `seed:int256` DALEK_CLAMPED_ENDPOINTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(dalek_clamped_scalar seed) < 2 EXP 255` ASSUME_TAC THENL
   [MP_TAC(ISPEC `dalek_clamped_scalar seed` MSB_VAL) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
    ASM_REWRITE_TAC[ARITH_RULE `256-1=255`] THEN ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(ISPECL [`dalek_clamped_scalar seed`;`254`] BIT_VAL_MOD) THEN
  ASM_SIMP_TAC[ARITH_RULE `254+1=255`;MOD_LT]);;

let DALEK_STOCK_TRAJECTORY_LAST = prove
 (`!seed:int256.
    dalek_integer_pair (dalek_ladder_trajectory (dalek_clamped_scalar seed)
       (dalek_rfc7748_step 9) ((1,0),(9,1)) 255) =
    x25519_ladder (val(dalek_clamped_scalar seed)) (&9,&1)`,
  GEN_TAC THEN MP_TAC(SPEC `seed:int256` DALEK_CLAMPED_ENDPOINTS) THEN STRIP_TAC THEN
  MP_TAC(SPEC `255` (MP (SPEC `dalek_clamped_scalar seed` DALEK_STOCK_TRAJECTORY)
                      (SPEC `seed:int256` DALEK_STOCK_CLAMPED_RANGE))) THEN
  ASM_REWRITE_TAC[LE_REFL;dalek_previous_bit;SUB_REFL;ARITH_RULE `~(255=0)`;
                  EXP;DIV_1;dalek_select_pair]);;
