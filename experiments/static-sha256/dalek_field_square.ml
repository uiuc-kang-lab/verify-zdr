let candidate_dalek_pow2k_mc = define_word_list "candidate_dalek_pow2k_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_DALEK_POW2K_BIN")));;
let CANDIDATE_DALEK_POW2K_EXEC = ARM_MK_EXEC_RULE candidate_dalek_pow2k_mc;;
let DALEK_SQUARE_ADC = prove
 (`!x y. word_add (word_add (word(x DIV 2 EXP 64)) (word(y DIV 2 EXP 64)))
     (word(bitval(2 EXP 64 <= val(word x:int64) + val(word y:int64)))):int64 =
     word((x+y) DIV 2 EXP 64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64;bitval;GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
let DALEK_SQUARE_JOIN = prove
 (`!n. word_join (word(n DIV 2 EXP 64):int64) (word n:int64):int128 = word n`,
  GEN_TAC THEN MP_TAC(SPEC `word n:int128` (prove
   (`!w:int128. word_join (word_subword w (64,64):int64) (word_subword w (0,64):int64):int128=w`,CONV_TAC WORD_BLAST))) THEN
  SIMP_TAC[WORD_SUBWORD_WORD;DIMINDEX_128;ARITH;CONJUNCT1 EXP;DIV_1;REWRITE_RULE[DIMINDEX_64](INST_TYPE [`:64`,`:N`] WORD_MOD_SIZE)]);;
let DALEK_SQUARE_EXTRACT = prove
 (`(!n. word_subword(word n:int128) (63,64):int64 = word((2*n) DIV 2 EXP 64)) /\
   (!n. word_subword(word n:int128) (51,64):int64 = word(n DIV 2 EXP 51))`,
  let modw = REWRITE_RULE[DIMINDEX_64](INST_TYPE [`:64`,`:N`] WORD_MOD_SIZE) in
  CONJ_TAC THEN GEN_TAC THEN
  SIMP_TAC[WORD_SUBWORD_WORD;DIMINDEX_128;ARITH;modw;CONV_RULE NUM_REDUCE_CONV modw] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 64=2*2 EXP 63`;
    ARITH_RULE `18446744073709551616=2*9223372036854775808`] THEN
  SIMP_TAC[DIV_MULT2;ARITH]);;
let DALEK_SQUARE_CARRY_WORD = prove
 (`(!x y. (x DIV 2 EXP 64 + y DIV 2 EXP 64)+bitval(2 EXP 64 <= val(word x:int64)+val(word y:int64)) =
      (x+y) DIV 2 EXP 64) /\
   (!x y. (x DIV 2 EXP 64 + y DIV 2 EXP 64)+bitval(2 EXP 64 <= val(word y:int64)+val(word x:int64)) =
      (y+x) DIV 2 EXP 64)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64;bitval] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
(* The native squaring loop computes the five folded schoolbook coefficients
   before its carry chain. B^5 is congruent to 19 in this field. *)
let dalek_square_coeffs = new_definition
 `dalek_square_coeffs (f:num->num) i =
  if i=0 then f 0*f 0 + 38*(f 1*f 4+f 2*f 3) else
  if i=1 then 2*(f 0*f 1+19*f 2*f 4)+19*f 3*f 3 else
  if i=2 then 2*(f 0*f 2+19*f 3*f 4)+f 1*f 1 else
  if i=3 then 2*(f 0*f 3+f 1*f 2)+19*f 4*f 4 else
  2*(f 0*f 4+f 1*f 3)+f 2*f 2`;;
let DALEK_SQUARE_COEFFICIENTS = prove
 (`!f. dalek_field51_number (dalek_square_coeffs f) MOD (2 EXP 255-19) =
       dalek_field51_number f EXP 2 MOD (2 EXP 255-19)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `dalek_field51_number f EXP 2 =
    dalek_field51_number (dalek_square_coeffs f) + (2 EXP 255-19) *
    (2*(f 1*f 4+f 2*f 3) + 2 EXP 51*(2*f 2*f 4+f 3*f 3) +
     2 EXP 102*(2*f 3*f 4) + 2 EXP 153*(f 4*f 4))`
    SUBST1_TAC THENL
   [REWRITE_TAC[dalek_field51_number;dalek_field51_value;dalek_square_coeffs] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING;
    ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD]]);;
let dalek_square_carry = new_recursive_definition num_RECURSION
 `(dalek_square_carry c 0 = c 0) /\
  (dalek_square_carry c (SUC i) = c (SUC i) + dalek_square_carry c i DIV 2 EXP 51)`;;
let dalek_square_fold = new_definition
 `dalek_square_fold c = c 0 MOD 2 EXP 51 + 19*(dalek_square_carry c 4 DIV 2 EXP 51)`;;
let dalek_square_limbs = new_definition
 `dalek_square_limbs c i = if i=0 then dalek_square_fold c MOD 2 EXP 51
  else if i=1 then dalek_square_carry c 1 MOD 2 EXP 51 + dalek_square_fold c DIV 2 EXP 51
  else dalek_square_carry c i MOD 2 EXP 51`;;
let DALEK_SQUARE_CARRY = prove
 (`!c. dalek_field51_number (dalek_square_limbs c) +
       (2 EXP 255-19)*(dalek_square_carry c 4 DIV 2 EXP 51) = dalek_field51_number c`,
  GEN_TAC THEN REWRITE_TAC[dalek_field51_number;dalek_field51_value;dalek_square_limbs] THEN
  MAP_EVERY (fun n -> MP_TAC(SPECL [mk_comb(`dalek_square_carry c`,mk_small_numeral n);`2 EXP 51`] DIVISION)) (0--4) THEN
  MP_TAC(SPECL [`dalek_square_fold c`;`2 EXP 51`] DIVISION) THEN
  REWRITE_TAC[dalek_square_fold] THEN
  MAP_EVERY (fun n -> let ith = INST [mk_small_numeral(n-1),`i:num`] (CONJUNCT2 dalek_square_carry) in
     MP_TAC(CONV_RULE NUM_REDUCE_CONV ith)) [4;3;2;1] THEN
  REWRITE_TAC[CONJUNCT1 dalek_square_carry] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let DALEK_SQUARE_RESIDUE = prove
 (`!f. dalek_field51_number(dalek_square_limbs(dalek_square_coeffs f)) MOD (2 EXP 255-19) =
       dalek_field51_number f EXP 2 MOD (2 EXP 255-19)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM DALEK_SQUARE_COEFFICIENTS] THEN
  MP_TAC(AP_TERM `\u. u MOD (2 EXP 255-19)` (SPEC `dalek_square_coeffs f` DALEK_SQUARE_CARRY)) THEN
  REWRITE_TAC[MOD_MULT_ADD]);;
let DALEK_SQUARE_COEFFICIENT_BOUNDS = prove
 (`!f. (!i. i<5 ==> f i < 2 EXP 53) ==>
    (!i. i<5 ==> dalek_square_coeffs f i < 2 EXP 113) /\ dalek_square_coeffs f 4 < 2 EXP 109`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i j. i<5 /\ j<5 ==> f i * f j < 2 EXP 106` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 106 = 2 EXP 53 * 2 EXP 53`] THEN
    MATCH_MP_TAC LT_MULT2 THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun (i,j) -> let fact=SPECL [mk_small_numeral i;mk_small_numeral j] th in
     ASSUME_TAC(MP fact (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl fact)))))) (allpairs (fun i j->i,j) (0--4) (0--4))) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[dalek_square_coeffs] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM MULT_ASSOC;LEFT_ADD_DISTRIB] THEN ASM_ARITH_TAC);;
let DALEK_SQUARE_CARRY_BOUNDS = prove
 (`!c. (!i. i<5 ==> c i < 2 EXP 113) /\ c 4 < 2 EXP 109 ==>
    (!i. i<5 ==> dalek_square_carry c i < 2 EXP 114) /\
    dalek_square_carry c 4 < 2 EXP 110 /\ dalek_square_fold c < 2 EXP 64 /\
    (!i. i<5 ==> dalek_square_limbs c i < 2 EXP 52)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if not(is_forall(concl th)) then failwith "coefficient bounds" else
   MAP_EVERY (fun j -> let fact=SPEC(mk_small_numeral j) th in
    ASSUME_TAC(MP fact(EQT_ELIM(NUM_REDUCE_CONV(lhand(concl fact)))))) (0--4)) THEN
  ASSUME_TAC(CONJUNCT1 dalek_square_carry) THEN
  MAP_EVERY (fun n -> ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV
       (INST [mk_small_numeral(n-1),`i:num`] (CONJUNCT2 dalek_square_carry)))) [1;2;3;4] THEN
  REWRITE_TAC[dalek_square_limbs;dalek_square_fold] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[CONJUNCT1 dalek_square_carry;ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
(* Register allocation at the boundary between the schoolbook square and carry propagation. *)
let dalek_square_coeff_registers = new_definition
 `dalek_square_coeff_registers c s <=>
    read X18 s=word(c 0) /\ read X17 s=word(c 0 DIV 2 EXP 51) /\
    read X0 s=word(c 1) /\ read X2 s=word(c 1 DIV 2 EXP 64) /\
    read X15 s=word(c 2) /\ read X12 s=word(c 2 DIV 2 EXP 64) /\
    read X13 s=word(c 3) /\ read X16 s=word(c 3 DIV 2 EXP 64) /\
    read X11 s=word(c 4) /\ read X10 s=word(c 4 DIV 2 EXP 64)`;;
let CANDIDATE_DALEK_SQUARE_COEFFICIENTS = prove
 (`!pc f. (!i. i<5 ==> f i < 2 EXP 53) ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_pow2k_mc /\ read PC s=word(pc+40) /\
      read X13 s=word(f 0) /\ read X11 s=word(f 1) /\ read X10 s=word(f 2) /\ read X12 s=word(f 3) /\
      read X14 s=word(f 4) /\ read X9 s=word 19)
      (\s. read PC s=word(pc+272) /\ dalek_square_coeff_registers (dalek_square_coeffs f) s)
      (MAYCHANGE [PC;X0;X2;X3;X4;X5;X6;X7;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;dalek_square_coeff_registers;dalek_square_coeffs] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun i -> let instance=SPEC (mk_small_numeral i) th in
    ASSUME_TAC(MP instance(EQT_ELIM(NUM_REDUCE_CONV(lhand(concl instance)))))) (0--4)) THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_DALEK_POW2K_EXEC (1--58) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word(f 0):int64)=f 0 /\ val(word(f 1):int64)=f 1 /\ val(word(f 2):int64)=f 2 /\
    val(word(f 3):int64)=f 3 /\ val(word(f 4):int64)=f 4 /\ val(word(f 3*19):int64)=f 3*19 /\
    val(word(f 4*19):int64)=f 4*19` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[DALEK_SQUARE_CARRY_WORD;DALEK_SQUARE_ADC;GSYM WORD_ADD;WORD_SHL_WORD;DALEK_SQUARE_JOIN;DALEK_SQUARE_EXTRACT;ARITH] THEN
  REWRITE_TAC(map (CONV_RULE NUM_REDUCE_CONV) [DALEK_SQUARE_CARRY_WORD;DALEK_SQUARE_ADC;DALEK_SQUARE_JOIN;DALEK_SQUARE_EXTRACT;GSYM WORD_ADD]) THEN
  REPEAT CONJ_TAC THEN REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN CONV_TAC NUM_RING);;
