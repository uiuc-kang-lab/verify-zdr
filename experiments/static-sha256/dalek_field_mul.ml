let candidate_dalek_fieldmul_mc = define_word_list "candidate_dalek_fieldmul_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_DALEK_FIELDMUL_BIN")));;
let CANDIDATE_DALEK_FIELDMUL_EXEC = ARM_MK_EXEC_RULE candidate_dalek_fieldmul_mc;;
(* Coefficients follow the order of the 128-bit accumulator chains in Dalek.
   The four wrapped terms of limb zero arise from powers B^5 and higher. *)
let dalek_mul_coeffs = new_definition
 `dalek_mul_coeffs (a:num->num) (b:num->num) i =
  if i=0 then (((a 4*(b 1*19) + b 0*a 0) + a 3*(b 2*19)) + a 2*(b 3*19)) + a 1*(b 4*19) else
  if i=1 then (((a 4*(b 2*19) + a 0*b 1) + a 3*(b 3*19)) + a 2*(b 4*19)) + a 1*b 0 else
  if i=2 then (((a 4*(b 3*19) + a 0*b 2) + a 3*(b 4*19)) + a 2*b 0) + a 1*b 1 else
  if i=3 then (((a 4*(b 4*19) + a 0*b 3) + a 3*b 0) + a 2*b 1) + a 1*b 2 else
              (((a 4*b 0 + a 0*b 4) + a 3*b 1) + a 2*b 2) + a 1*b 3`;;
let DALEK_MUL_RESIDUE = prove
 (`!a b. dalek_field51_number(dalek_square_limbs(dalek_mul_coeffs a b)) MOD (2 EXP 255-19) =
         (dalek_field51_number a * dalek_field51_number b) MOD (2 EXP 255-19)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `dalek_field51_number a * dalek_field51_number b =
    dalek_field51_number(dalek_mul_coeffs a b) + (2 EXP 255-19) *
      (a 4*b 1+a 3*b 2+a 2*b 3+a 1*b 4 +
       2 EXP 51*(a 4*b 2+a 3*b 3+a 2*b 4) +
       2 EXP 102*(a 4*b 3+a 3*b 4) + 2 EXP 153*(a 4*b 4))` SUBST1_TAC THENL
   [REWRITE_TAC[dalek_field51_number;dalek_field51_value;dalek_mul_coeffs] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING;
    MP_TAC(AP_TERM `\n. n MOD (2 EXP 255-19)` (SPEC `dalek_mul_coeffs a b` DALEK_SQUARE_CARRY)) THEN
    REWRITE_TAC[MOD_MULT_ADD]]);;
let DALEK_MUL_COEFFICIENT_BOUNDS = prove
 (`!a b. (!i. i<5 ==> a i < 2 EXP 53 /\ b i < 2 EXP 53) ==>
    (!i. i<5 ==> dalek_mul_coeffs a b i < 2 EXP 113) /\ dalek_mul_coeffs a b 4 < 2 EXP 109`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i j. i<5 /\ j<5 ==> a i * b j < 2 EXP 106` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 106=2 EXP 53*2 EXP 53`] THEN MATCH_MP_TAC LT_MULT2 THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun (i,j) -> let fact=SPECL [mk_small_numeral i;mk_small_numeral j] th in
    ASSUME_TAC(MP fact (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl fact)))))) (allpairs (fun i j->i,j) (0--4) (0--4))) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[dalek_mul_coeffs;ARITH] THEN
  REWRITE_TAC[NUM_RING `a*(b*19)=19*(a*b)`;SPECL [`(b:num->num) 0`;`(a:num->num) 0`] MULT_SYM] THEN ASM_ARITH_TAC);;
let CANDIDATE_DALEK_FIELDMUL = prove
 (`!pc sp left right dst a b lr. aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,224)] [(word pc,664);(left,40);(right,40);(dst,40)] /\
    nonoverlapping (dst,40) (word pc,664) /\ (!i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53) ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_fieldmul_mc /\ read PC s=word pc /\
           read SP s=word_add sp (word 224) /\ read X0 s=left /\ read X1 s=right /\ read X8 s=dst /\
           read X30 s=lr /\ dalek_field51_at left a s /\ dalek_field51_at right b s)
      (\s. read PC s=lr /\ dalek_field51_at dst (dalek_square_limbs(dalek_mul_coeffs a b)) s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,224);memory :> bytes(dst,40)] ,, MAYCHANGE [events])`,
  let norm=CONV_RULE NUM_REDUCE_CONV in
  let c=`dalek_mul_coeffs a b` in
  let carry n=mk_comb(mk_comb(`dalek_square_carry`,c),mk_small_numeral n) in
  let scaled n=mk_binary "*" (mk_comb(`b:num->num`,mk_small_numeral n),`19`) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;DALEK_FIELD51_AT_COMPONENTS] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if not(is_forall(concl th)) then failwith "limb bound" else
    MAP_EVERY (fun n -> let fact=SPEC (mk_small_numeral n) th in
      let facts=CONJUNCTS(MP fact(EQT_ELIM(NUM_REDUCE_CONV(lhand(concl fact))))) in
      MAP_EVERY ASSUME_TAC facts) (0--4)) THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN (mk_eq(mk_comb(`val:int64->num`,mk_comb(`word:num->int64`,t)),t)) ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;ALL_TAC])
    ((map (fun n -> mk_comb(`a:num->num`,mk_small_numeral n)) (0--4)) @
     (map (fun n -> mk_comb(`b:num->num`,mk_small_numeral n)) (0--4)) @ map scaled (1--4)) THEN
  MP_TAC(SPEC c DALEK_SQUARE_CARRY_BOUNDS) THEN ANTS_TAC THENL
   [MATCH_MP_TAC DALEK_MUL_COEFFICIENT_BOUNDS THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let app n = mk_comb(c,mk_small_numeral n) in
  let coeff n = norm(REWRITE_CONV[dalek_mul_coeffs](app n)) in
  let carr n = norm(INST [c,`c:num->num`;mk_small_numeral(n-1),`i:num`] (CONJUNCT2 dalek_square_carry)) in
  let base = INST[c,`c:num->num`] (CONJUNCT1 dalek_square_carry) in
  MAP_EVERY (fun n ->
    let q=mk_binary "DIV" (carry n,`2 EXP 51`) in
    SUBGOAL_THEN (mk_binary "<" (q,`2 EXP 64`)) (fun bound ->
      let valq=MP (SPEC q (REWRITE_RULE[DIMINDEX_64](INST_TYPE [`:64`,`:N`] VAL_WORD_EQ))) bound in
      ASSUME_TAC(norm valq) THEN if n=4 then ALL_TAC else
      let add=MP(SPECL [app(n+1);q] DALEK_SQUARE_ADD_CARRY) bound in
      MAP_EVERY (ASSUME_TAC o norm o REWRITE_RULE[base]) [add;REWRITE_RULE[valq] add;REWRITE_RULE[valq;GSYM WORD_ADD] add;REWRITE_RULE[GSYM WORD_ADD] add])
    THENL [MATCH_MP_TAC(ARITH_RULE `x<2 EXP 114 ==> x DIV 2 EXP 51<2 EXP 64`) THEN ASM_SIMP_TAC[ARITH];ALL_TAC]) (0--4) THEN
  SUBGOAL_THEN `val(word(dalek_mul_coeffs a b 0 MOD 2 EXP 51):int64)=dalek_mul_coeffs a b 0 MOD 2 EXP 51 /\
    val(word(dalek_square_fold(dalek_mul_coeffs a b)):int64)=dalek_square_fold(dalek_mul_coeffs a b)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THENL [ARITH_TAC;ASM_REWRITE_TAC[]];ALL_TAC] THEN
  let folds=GSYM(norm(REWRITE_RULE[MULT_SYM](INST[c,`c:num->num`] dalek_square_fold))) in
  let rules=map GSYM(map coeff (0--4)) @ map (GSYM o REWRITE_RULE[base] o carr) (1--4) @
       (map norm [DALEK_SQUARE_CARRY_WORD;DALEK_SQUARE_ADC;DALEK_SQUARE_JOIN;DALEK_SQUARE_EXTRACT;DALEK_SQUARE_MASK]) @
       [folds;GSYM WORD_ADD;ADD_CLAUSES;ARITH] in
  RULE_ASSUM_TAC(norm o REWRITE_RULE[base]) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC ("saved_"^fst(dest_const r)) r)
    [`X19`;`X20`;`X21`;`X22`;`X23`;`X24`;`X25`;`X26`;`X27`;`X28`] THEN
  ENSURES_INIT_TAC "s0" THEN
  let isread t = is_const t && fst(dest_const t)="read" in
  let clean = ASSUM_LIST(fun hs -> let rew=filter(fun th -> is_eq(concl th) && not(can(find_term isread)(concl th))) hs in
    RULE_ASSUM_TAC(fun th -> match concl th with Comb(Comb(Const("=",_),l),_) when can(find_term(fun t -> is_const t && fst(dest_const t)="read")) l ->
      CONV_RULE (RAND_CONV (REWRITE_CONV(rules@rew))) th | _ -> th)) in
  ARM_STEPS_TAC CANDIDATE_DALEK_FIELDMUL_EXEC (1--65) THEN clean THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_FIELDMUL_EXEC (66--85) THEN clean THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_FIELDMUL_EXEC (86--106) THEN clean THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_FIELDMUL_EXEC (107--123) THEN clean THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_FIELDMUL_EXEC (124--142) THEN clean THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_FIELDMUL_EXEC (143--155) THEN clean THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_FIELDMUL_EXEC (156--166) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC(dalek_square_limbs::word_ushr::ARITH::rules) THEN
  ASM_REWRITE_TAC(dalek_square_fold::MULT_SYM::ARITH::rules));;
let CANDIDATE_DALEK_FIELDMUL_FIELD = prove
 (`!pc sp left right dst a b lr. aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,224)] [(word pc,664);(left,40);(right,40);(dst,40)] /\
    nonoverlapping (dst,40) (word pc,664) /\ (!i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53) ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_fieldmul_mc /\ read PC s=word pc /\
           read SP s=word_add sp (word 224) /\ read X0 s=left /\ read X1 s=right /\ read X8 s=dst /\
           read X30 s=lr /\ dalek_field51_at left a s /\ dalek_field51_at right b s)
      (\s. read PC s=lr /\ ?g. dalek_field51_at dst g s /\ (!i. i<5 ==> g i<2 EXP 52) /\
           dalek_field51_number g MOD (2 EXP 255-19) =
           (dalek_field51_number a * dalek_field51_number b) MOD (2 EXP 255-19))
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,224);memory :> bytes(dst,40)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`left:int64`;`right:int64`;`dst:int64`;`a:num->num`;`b:num->num`;`lr:int64`] CANDIDATE_DALEK_FIELDMUL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  MP_TAC(SPEC `dalek_mul_coeffs a b` DALEK_SQUARE_CARRY_BOUNDS) THEN
  ANTS_TAC THENL [MATCH_MP_TAC DALEK_MUL_COEFFICIENT_BOUNDS THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  EXISTS_TAC `dalek_square_limbs(dalek_mul_coeffs a b)` THEN ASM_REWRITE_TAC[DALEK_MUL_RESIDUE]);;
