(* Dalek represents a field element by five little-endian radix-2^51 limbs.
   The storage cells are uint64s, so an intermediate limb can exceed the radix. *)
let dalek_field51_value = new_definition
 `dalek_field51_value a b c d e =
    a + 2 EXP 51 * (b + 2 EXP 51 * (c + 2 EXP 51 * (d + 2 EXP 51 * e)))`;;

let dalek_field51_at = new_definition
 `dalek_field51_at a (limbs:num->num) s <=>
    !i. i < 5 ==> read (memory :> bytes64(word_add a (word(8*i)))) s = word(limbs i)`;;

let dalek_field51_bias = new_definition
 `dalek_field51_bias i = if i=0 then 16*(2 EXP 51-19) else 16*(2 EXP 51-1)`;;

let dalek_field51_raw = new_definition
 `dalek_field51_raw x z i = (dalek_field51_bias i + x i) - z i`;;

let dalek_field51_diff = new_definition
 `dalek_field51_diff x z i =
    dalek_field51_raw x z i MOD 2 EXP 51 +
    (if i=0 then 19*(dalek_field51_raw x z 4 DIV 2 EXP 51)
     else dalek_field51_raw x z (i-1) DIV 2 EXP 51)`;;

let candidate_dalek_differential_mc = define_word_list "candidate_dalek_differential_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_DALEK_DIFFERENTIAL_BIN")));;
let _,candidate_dalek_field_setup_mc,CANDIDATE_DALEK_FIELD_SETUP_EXEC =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` candidate_dalek_differential_mc) in
  mk_sublist_of_mc "candidate_dalek_field_setup_mc" candidate_dalek_differential_mc (`0`,`380`) size;;
let CANDIDATE_DALEK_FIELD_SETUP_LOADED = REWRITE_RULE[ADD_CLAUSES]
  (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_dalek_differential_mc candidate_dalek_field_setup_mc 0);;

let DALEK_FIELD51_AT_COMPONENTS = prove
 (`!a x s. dalek_field51_at a x s <=>
     read(memory :> bytes64 a) s = word(x 0) /\
     read(memory :> bytes64(word_add a (word 8))) s = word(x 1) /\
     read(memory :> bytes64(word_add a (word 16))) s = word(x 2) /\
     read(memory :> bytes64(word_add a (word 24))) s = word(x 3) /\
     read(memory :> bytes64(word_add a (word 32))) s = word(x 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_field51_at] THEN
  CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[WORD_ADD_0;ARITH]);;
let DALEK_FIELD51_RAW_WORD = prove
 (`!x z i. x i <2 EXP 52 /\ z i <2 EXP 52 ==>
    (word_sub (word_add (word(x i)) (word(dalek_field51_bias i))) (word(z i)):int64) = word(dalek_field51_raw x z i) /\
    (word_add (word_sub (word(x i)) (word(z i))) (word(dalek_field51_bias i)):int64) = word(dalek_field51_raw x z i) /\
    dalek_field51_raw x z i < 2 EXP 56`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[dalek_field51_raw] THEN
  SUBGOAL_THEN `z i <= dalek_field51_bias i + x i /\ (dalek_field51_bias i + x i) - z i < 2 EXP 56`
    STRIP_ASSUME_TAC THENL [REWRITE_TAC[dalek_field51_bias] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_SUB;WORD_ADD] THEN CONJ_TAC THEN CONV_TAC WORD_RULE);;

let DALEK_FIELD51_WORD_BITS = prove
 (`!a. a<2 EXP 56 ==>
    word_and (word a:int64) (word 2251799813685247) = word(a MOD 2 EXP 51) /\
    word_ushr (word a:int64) 51 = word(a DIV 2 EXP 51) /\
    val(word_zx(word(a DIV 2 EXP 51):int64):int32) = a DIV 2 EXP 51 /\
    val(word(a MOD 2 EXP 51):int64) = a MOD 2 EXP 51`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `a < 2 EXP 64 /\ a DIV 2 EXP 51 < 2 EXP 32 /\ a DIV 2 EXP 51 < 2 EXP 64 /\
               a MOD 2 EXP 51 < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ;EXP_EQ_0;ARITH_EQ] THEN
    MP_TAC(SPECL [`a:num`;`2 EXP 51`] MOD_LT_EQ_LT) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`word a:int64`;`51`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
  ASM_SIMP_TAC[word_ushr;word_zx;VAL_WORD;DIMINDEX_64;DIMINDEX_32;MOD_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;
let dalek_field51_number = new_definition
 `dalek_field51_number f = dalek_field51_value (f 0) (f 1) (f 2) (f 3) (f 4)`;;

let DALEK_FIELD51_SUM = prove
 (`!x z. dalek_field51_number (\i. x i + z i) = dalek_field51_number x + dalek_field51_number z`,
  REWRITE_TAC[dalek_field51_number;dalek_field51_value] THEN CONV_TAC NUM_RING);;

(* Carrying into the next limb preserves the numeral, except for the last
   carry. Folding that carry with 19 differs by a multiple of 2^255-19. *)
let DALEK_FIELD51_CARRY = prove
 (`!x z. dalek_field51_number (dalek_field51_diff x z) +
          (2 EXP 255-19) * (dalek_field51_raw x z 4 DIV 2 EXP 51) =
         dalek_field51_number (dalek_field51_raw x z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_field51_number;dalek_field51_value;dalek_field51_diff] THEN
  MAP_EVERY (fun i -> MP_TAC(SPECL [mk_comb(`dalek_field51_raw x z`,mk_small_numeral i);`2 EXP 51`] DIVISION))
    (0--4) THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let DALEK_FIELD51_BIAS = prove
 (`!x z. (!i. i<5 ==> z i < 2 EXP 52) ==>
   dalek_field51_number (dalek_field51_raw x z) + dalek_field51_number z =
   dalek_field51_number x + 16*(2 EXP 255-19)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[dalek_field51_number;dalek_field51_value;dalek_field51_raw;dalek_field51_bias] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (MP_TAC o C SPEC th o mk_small_numeral) (0--4)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let DALEK_FIELD51_DIFFERENCE = prove
 (`!x z. (!i. i<5 ==> z i < 2 EXP 52) ==>
    (dalek_field51_number (dalek_field51_diff x z) + dalek_field51_number z) MOD (2 EXP 255-19) =
      dalek_field51_number x MOD (2 EXP 255-19)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:num->num`;`z:num->num`] DALEK_FIELD51_CARRY) THEN
  MP_TAC(SPECL [`x:num->num`;`z:num->num`] DALEK_FIELD51_BIAS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(dalek_field51_number (dalek_field51_diff x z) + dalek_field51_number z) +
                (2 EXP 255-19)*(dalek_field51_raw x z 4 DIV 2 EXP 51) = dalek_field51_number x + 16*(2 EXP 255-19)`
    (MP_TAC o AP_TERM `\v. v MOD (2 EXP 255-19)`) THENL [ASM_ARITH_TAC;REWRITE_TAC[MOD_MULT_ADD]]);;

let DALEK_FIELD51_RANGES = prove
 (`!x z. (!i. i<5 ==> x i < 2 EXP 52 /\ z i < 2 EXP 52) ==>
         !i. i<5 ==> x i + z i < 2 EXP 53 /\ dalek_field51_diff x z i < 2 EXP 52`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. j<5 ==> dalek_field51_raw x z j DIV 2 EXP 51 < 32` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN SIMP_TAC[RDIV_LT_EQ;EXP_EQ_0;ARITH_EQ] THEN
    REWRITE_TAC[dalek_field51_raw;dalek_field51_bias] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x(i:num) < 2 EXP 52 /\ z i < 2 EXP 52` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[dalek_field51_diff] THEN
  MP_TAC(SPECL [`dalek_field51_raw x z i`;`2 EXP 51`] MOD_LT_EQ_LT) THEN
  FIRST_ASSUM(fun th -> if can (find_term (aconv `dalek_field51_raw`)) (concl th)
       then MAP_EVERY (MP_TAC o C SPEC th) [`4`;`i-1`] else failwith "carry") THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;
let DALEK_FIELD_SETUP_TAC =
  let normalize = CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias] in
  let calculate x z bound i =
    let i = mk_small_numeral i in
    let limb = MP (SPECL [x;z;i] DALEK_FIELD51_RAW_WORD) (bound i) in
    let reduced = el 2 (CONJUNCTS limb) in
    MAP_EVERY (ASSUME_TAC o normalize)
      (CONJUNCTS limb @ CONJUNCTS(MP (SPEC (lhand(concl reduced)) DALEK_FIELD51_WORD_BITS) reduced)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUM_LIST(fun hs -> let bounds = find (is_forall o concl) hs in
    let bound j i =
      let th = SPEC i bounds in
      let hs = CONJUNCTS(MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))))) in CONJ (el j hs) (el (j+1) hs) in
    MAP_EVERY (calculate `x:num->num` `z:num->num` (bound 0)) (0--4) THEN
    MAP_EVERY (calculate `u:num->num` `w:num->num` (bound 2)) (0--4)) THEN
  REWRITE_TAC[C_ARGUMENTS;DALEK_FIELD51_AT_COMPONENTS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CANDIDATE_DALEK_FIELD_SETUP_LOADED) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_FIELD_SETUP_EXEC (1--95) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[dalek_field51_diff] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;ADD_SYM;MULT_SYM] THEN
  REWRITE_TAC[WORD_ADD;GSYM (WORD_REDUCE_CONV `word_neg(word 776:int64)`)] THEN CONV_TAC WORD_RULE;;

let CANDIDATE_DALEK_FIELD_SETUP = prove
 (`!pc sp p q difference x z u w.
    aligned 16 sp /\ nonoverlapping (sp,880) (word pc,960) /\
    nonoverlapping (sp,880) (p,80) /\ nonoverlapping (sp,880) (q,80) /\
    (!i. i<5 ==> x i < 2 EXP 52 /\ z i < 2 EXP 52 /\ u i < 2 EXP 52 /\ w i < 2 EXP 52)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc /\ read PC s = word pc /\
          read SP s = word_add sp (word 880) /\ C_ARGUMENTS [p;q;difference] s /\
          dalek_field51_at p x s /\ dalek_field51_at (word_add p (word 40)) z s /\
          dalek_field51_at q u s /\ dalek_field51_at (word_add q (word 40)) w s)
     (\s. read PC s = word_sub (word pc) (word 776) /\ read X30 s = word(pc+380) /\
          read SP s = sp /\ read X19 s = q /\ read X20 s = p /\ read X21 s = difference /\
          C_ARGUMENTS [word_add sp (word 56);word 1] s /\ read X8 s = word_add sp (word 216) /\
          dalek_field51_at (word_add sp (word 56)) (\i. x i + z i) s /\
          dalek_field51_at (word_add sp (word 96)) (dalek_field51_diff x z) s /\
          dalek_field51_at (word_add sp (word 136)) (\i. u i + w i) s /\
          dalek_field51_at (word_add sp (word 176)) (dalek_field51_diff u w) s)
     (MAYCHANGE [PC;SP;X0;X1;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X24;X25;X26;X29;X30] ,,
      MAYCHANGE [memory :> bytes(sp,880)] ,, MAYCHANGE [events])`,
  DALEK_FIELD_SETUP_TAC);;
(* The stored sum is exact as a natural number. The stored difference plus
   the subtrahend has the minuend's field residue. These bounds permit the
   following squarings to take mildly unreduced inputs. *)
let dalek_field51_sum_difference = new_definition
 `dalek_field51_sum_difference a b x z s <=>
    ?sum diff. dalek_field51_at a sum s /\ dalek_field51_at b diff s /\
       dalek_field51_number sum = dalek_field51_number x + dalek_field51_number z /\
       (dalek_field51_number diff + dalek_field51_number z) MOD (2 EXP 255-19) =
         dalek_field51_number x MOD (2 EXP 255-19) /\
       (!i. i<5 ==> sum i < 2 EXP 53 /\ diff i < 2 EXP 52)`;;

let DALEK_FIELD51_PAIR = prove
 (`!a b x z s. (!i. i<5 ==> x i < 2 EXP 52 /\ z i < 2 EXP 52) /\
    dalek_field51_at a (\i. x i + z i) s /\ dalek_field51_at b (dalek_field51_diff x z) s ==>
    dalek_field51_sum_difference a b x z s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[dalek_field51_sum_difference] THEN
  MAP_EVERY EXISTS_TAC [`\i:num. x i + z i`;`dalek_field51_diff x z`] THEN
  ASM_SIMP_TAC[DALEK_FIELD51_SUM;DALEK_FIELD51_RANGES] THEN
  MATCH_MP_TAC DALEK_FIELD51_DIFFERENCE THEN ASM_SIMP_TAC[]);;

let CANDIDATE_DALEK_DIFFERENTIAL_FIELD_INPUTS =
  let setup = SPEC_ALL CANDIDATE_DALEK_FIELD_SETUP in
  let bounds,goal = dest_imp(concl setup) in
  let ens,args = strip_comb goal in
  let s,raw = dest_abs(el 2 args) in
  let regs = filter (fun t -> fst(strip_comb t) <> `dalek_field51_at`) (conjuncts raw) in
  let pairs =
    [`dalek_field51_sum_difference (word_add sp (word 56)) (word_add sp (word 96)) x z s`;
     `dalek_field51_sum_difference (word_add sp (word 136)) (word_add sp (word 176)) u w s`] in
  let post = mk_abs(s,list_mk_conj(regs @ pairs)) in
  GEN_ALL(prove(mk_imp(bounds,list_mk_comb(ens,[el 0 args;el 1 args;post;el 3 args])),
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 args) THEN
    CONJ_TAC THENL
     [BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DALEK_FIELD51_PAIR THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC bounds THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC setup THEN ASM_REWRITE_TAC[]]));;
