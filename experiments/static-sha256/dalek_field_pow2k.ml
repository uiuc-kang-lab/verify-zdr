let DALEK_SQUARE_ADD_CARRY = prove
 (`!x y. y<2 EXP 64 ==>
   (if val(word x:int64) + val(word y:int64) < 2 EXP 64 then word(x DIV 2 EXP 64)
    else word_add (word(x DIV 2 EXP 64)) (word 1)):int64 = word((x+y) DIV 2 EXP 64)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:num`;`y:num`] (CONJUNCT1 DALEK_SQUARE_CARRY_WORD)) THEN ASM_SIMP_TAC[DIV_LT;ADD_CLAUSES] THEN
  REWRITE_TAC[bitval;GSYM NOT_LT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD;ADD_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;
let DALEK_SQUARE_MASK = prove
 (`!x. word_and (word x:int64) (word 2251799813685247) = word(x MOD 2 EXP 51)`,
  GEN_TAC THEN MP_TAC(ISPECL [`word x:int64`;`51`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
  REWRITE_TAC[VAL_WORD;DIMINDEX_64;MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;
let DALEK_SQUARE_COUNTER = prove
 (`!k. 0<k /\ k<2 EXP 32 ==>
    word_zx(word_sub (word_zx(word k:int64):int32) (word 1)):int64= word(k-1) /\
    (val(word_sub (word_zx(word k:int64):int32) (word 1))=0 <=> k=1)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word k:int64)=k /\ val(word(k-1):int32)=k-1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64;DIMINDEX_32] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `word_sub(word k:int32)(word 1)=word(k-1)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_SUB] THEN ASM_SIMP_TAC[ARITH_RULE `0<k ==> 1<=k`];ALL_TAC] THEN
  ASM_REWRITE_TAC[word_zx] THEN ASM_ARITH_TAC);;
let dalek_square_limb_registers = new_definition
 `dalek_square_limb_registers f s <=>
    read X13 s=word(f 0) /\ read X11 s=word(f 1) /\ read X10 s=word(f 2) /\
    read X12 s=word(f 3) /\ read X14 s=word(f 4)`;;
let CANDIDATE_DALEK_SQUARE_REDUCE = prove
 (`!pc c k. 0<k /\ k<2 EXP 32 /\
    (!i. i<5 ==> dalek_square_carry c i < 2 EXP 114) /\ dalek_square_fold c < 2 EXP 64 ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_pow2k_mc /\ read PC s=word(pc+272) /\
           read X1 s=word k /\ read X9 s=word 19 /\ dalek_square_coeff_registers c s)
      (\s. read PC s=word(pc+356) /\ read X1 s=word(k-1) /\ (read ZF s <=> k=1) /\
           dalek_square_limb_registers (dalek_square_limbs c) s)
      (MAYCHANGE [PC;X1;X10;X11;X12;X13;X14;X15;X16;X17] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;dalek_square_coeff_registers;dalek_square_limb_registers] THEN
  let norm = CONV_RULE NUM_REDUCE_CONV in
  let curry i = norm(INST [mk_small_numeral(i-1),`i:num`] (CONJUNCT2 dalek_square_carry)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i<5 ==> dalek_square_carry c i DIV 2 EXP 51 < 2 EXP 64` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `dalek_square_carry c i < 2 EXP 114` ASSUME_TAC THENL [ASM_SIMP_TAC[];ASM_ARITH_TAC];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun n -> let i=mk_small_numeral n in
     let d=SPEC i th in let bound=MP d(EQT_ELIM(NUM_REDUCE_CONV(lhand(concl d)))) in
     let q=lhand(concl bound) in let valq=MP (SPEC q (REWRITE_RULE[DIMINDEX_64](INST_TYPE [`:64`,`:N`] VAL_WORD_EQ))) bound in
     ASSUME_TAC(norm valq) THEN
     if n=4 then ALL_TAC else
       let add=MP (SPECL [mk_comb(`c:num->num`,mk_small_numeral(n+1));q] DALEK_SQUARE_ADD_CARRY) bound in
       MAP_EVERY (ASSUME_TAC o norm) [add; REWRITE_RULE[valq] add;REWRITE_RULE[valq;GSYM WORD_ADD] add;REWRITE_RULE[GSYM WORD_ADD] add]) (0--4)) THEN
  SUBGOAL_THEN `val(word(c 0 MOD 2 EXP 51):int64)=c 0 MOD 2 EXP 51 /\
      val(word(dalek_square_fold c):int64)=dalek_square_fold c` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC(norm) THEN
  MP_TAC(SPEC `k:num` DALEK_SQUARE_COUNTER) THEN ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_POW2K_EXEC (1--21) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[dalek_square_limbs;ARITH] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 dalek_square_carry]) THEN
  let carries = map (GSYM o REWRITE_RULE[CONJUNCT1 dalek_square_carry] o curry) [1;2;3;4] in
  let fold = GSYM(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[MULT_SYM] dalek_square_fold)) in
  ASM_REWRITE_TAC(carries @ [GSYM WORD_ADD;norm DALEK_SQUARE_JOIN;norm DALEK_SQUARE_EXTRACT;
     norm DALEK_SQUARE_MASK;fold;word_ushr;GSYM WORD_ADD]) THEN
  ASM_REWRITE_TAC(carries @ [GSYM WORD_ADD;norm DALEK_SQUARE_JOIN;norm DALEK_SQUARE_EXTRACT;
     norm DALEK_SQUARE_MASK;fold;word_ushr;GSYM WORD_ADD]) THEN
  ASM_REWRITE_TAC[dalek_square_fold;MULT_SYM;ARITH]);;
let CANDIDATE_DALEK_SQUARE_BODY =
 let expand=REWRITE_RULE[SOME_FLAGS;dalek_square_limb_registers;dalek_square_coeff_registers] in
 let call th=MP_TAC (expand th) THEN ANTS_TAC THENL
  [ASM_REWRITE_TAC[];DISCH_THEN(fun concrete ->
      (MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(rand(concl concrete)) THEN
       CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;MATCH_ACCEPT_TAC concrete]) ORELSE
      (MP_TAC concrete THEN ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ(fst CANDIDATE_DALEK_POW2K_EXEC) TRUTH] "s0" "s1" THEN ASM_REWRITE_TAC[]))] in
 prove
 (`!pc f k. (!i. i<5 ==> f i<2 EXP 53) /\ 0<k /\ k<2 EXP 32 ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_pow2k_mc /\ read PC s=word(pc+40) /\
          read X1 s=word k /\ read X9 s=word 19 /\ dalek_square_limb_registers f s)
      (\s. read PC s=word(pc+356) /\ read X1 s=word(k-1) /\ (read ZF s <=> k=1) /\
          dalek_square_limb_registers (dalek_square_limbs(dalek_square_coeffs f)) s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS;dalek_square_limb_registers] THEN
  MP_TAC(SPEC `dalek_square_coeffs f` DALEK_SQUARE_CARRY_BOUNDS) THEN
  ANTS_TAC THENL [MATCH_MP_TAC DALEK_SQUARE_COEFFICIENT_BOUNDS THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc+272`
    `\s. read X1 s=word k /\ read X9 s=word 19 /\ dalek_square_coeff_registers (dalek_square_coeffs f) s` THEN
  REWRITE_TAC[dalek_square_coeff_registers] THEN CONJ_TAC THENL
   [call(SPECL [`pc:num`;`f:num->num`] CANDIDATE_DALEK_SQUARE_COEFFICIENTS);
    call(SPECL [`pc:num`;`dalek_square_coeffs f`;`k:num`] CANDIDATE_DALEK_SQUARE_REDUCE)]);;
let dalek_pow2k_limbs = new_recursive_definition num_RECURSION
 `(dalek_pow2k_limbs f 0 = f) /\
  (dalek_pow2k_limbs f (SUC i) = dalek_square_limbs(dalek_square_coeffs(dalek_pow2k_limbs f i)))`;;
let DALEK_POW2K_LIMBS = prove
 (`!f n. (!i. i<5 ==> f i<2 EXP 53) ==>
    (!i. i<5 ==> dalek_pow2k_limbs f n i < 2 EXP 53) /\
    (0<n ==> !i. i<5 ==> dalek_pow2k_limbs f n i < 2 EXP 52) /\
    dalek_field51_number(dalek_pow2k_limbs f n) MOD (2 EXP 255-19) =
      dalek_field51_number f EXP (2 EXP n) MOD (2 EXP 255-19)`,
   GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[dalek_pow2k_limbs;ARITH;EXP_1];ALL_TAC] THEN
   DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `!i. i<5 ==> f i<2 EXP 53`)) THEN STRIP_TAC THEN
   MP_TAC(SPEC `dalek_square_coeffs(dalek_pow2k_limbs f n)` DALEK_SQUARE_CARRY_BOUNDS) THEN
   ANTS_TAC THENL [MATCH_MP_TAC DALEK_SQUARE_COEFFICIENT_BOUNDS THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
   REWRITE_TAC[dalek_pow2k_limbs;DALEK_SQUARE_RESIDUE] THEN REPEAT CONJ_TAC THENL
    [ASM_MESON_TAC[ARITH_RULE `x<2 EXP 52 ==> x<2 EXP 53`];ASM_MESON_TAC[];
     REWRITE_TAC[EXP;MULT_SYM;GSYM EXP_EXP] THEN CONV_TAC MOD_DOWN_CONV THEN
     ONCE_REWRITE_TAC[GSYM MOD_EXP_MOD] THEN ASM_REWRITE_TAC[] THEN CONV_TAC MOD_DOWN_CONV THEN REFL_TAC]);;
let CANDIDATE_DALEK_POW2K_CORE = prove
 (`!pc src f k. (!i. i<5 ==> f i < 2 EXP 53) /\ 0<k /\ k<2 EXP 32 ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_pow2k_mc /\ read PC s=word(pc+24) /\
          read X0 s=src /\ read X1 s=word k /\ dalek_field51_at src f s)
      (\s. read PC s=word(pc+360) /\ dalek_square_limb_registers (dalek_pow2k_limbs f k) s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS;DALEK_FIELD51_AT_COMPONENTS] THEN
   ENSURES_WHILE_PDOWN_TAC `k:num` `pc+40` `pc+356`
    `\i s. (read X9 s=word 19 /\ read X1 s=word i /\
            dalek_square_limb_registers (dalek_pow2k_limbs f (k-i)) s) /\ (read ZF s <=> i=0)` THEN
   REPEAT CONJ_TAC THENL
    [ASM_ARITH_TAC;
     REWRITE_TAC[dalek_square_limb_registers;SUB_REFL;dalek_pow2k_limbs] THEN ARM_SIM_TAC CANDIDATE_DALEK_POW2K_EXEC (1--4);
     X_GEN_TAC `i:num` THEN STRIP_TAC THEN
     SUBGOAL_THEN `k-i = SUC(k-(i+1)) /\ (i+1)-1=i /\ (i+1=1 <=> i=0)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
     MP_TAC(SPECL [`pc:num`;`dalek_pow2k_limbs f (k-(i+1))`;`i+1`] CANDIDATE_DALEK_SQUARE_BODY) THEN
     ANTS_TAC THENL [REPEAT CONJ_TAC THENL
      [ASM_MESON_TAC[DALEK_POW2K_LIMBS];ASM_ARITH_TAC;ASM_ARITH_TAC];ALL_TAC] THEN
     ASM_REWRITE_TAC[SOME_FLAGS;dalek_pow2k_limbs;dalek_square_limb_registers] THEN
     ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ(fst CANDIDATE_DALEK_POW2K_EXEC) TRUTH] "s0" "s1" THEN ASM_REWRITE_TAC[];
     REPEAT STRIP_TAC THEN REWRITE_TAC[dalek_square_limb_registers] THEN ARM_SIM_TAC CANDIDATE_DALEK_POW2K_EXEC [1] THEN CONV_TAC WORD_RULE;
     REWRITE_TAC[SUB_0;dalek_square_limb_registers] THEN ARM_SIM_TAC CANDIDATE_DALEK_POW2K_EXEC [1]]);;
let CANDIDATE_DALEK_POW2K = prove
 (`!pc sp src dst f k lr. aligned 16 sp /\
    nonoverlapping (sp,96) (word pc,400) /\ nonoverlapping (sp,96) (src,40) /\
    nonoverlapping (sp,96) (dst,40) /\ nonoverlapping (dst,40) (word pc,400) /\
    (!i. i<5 ==> f i < 2 EXP 53) /\ 0<k /\ k<2 EXP 32 ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_pow2k_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 96) /\ read X0 s=src /\ read X1 s=word k /\
          read X8 s=dst /\ read X30 s=lr /\ dalek_field51_at src f s)
      (\s. read PC s=lr /\ dalek_field51_at dst (dalek_pow2k_limbs f k) s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(dst,40)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS;DALEK_FIELD51_AT_COMPONENTS] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC ("saved_"^fst(dest_const r)) r)
    [`X19`;`X20`;`X21`;`X22`;`X23`;`X24`;`X25`;`X26`;`X27`;`X28`] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_DALEK_POW2K_EXEC (1--6) THEN
  MP_TAC(SPECL [`pc:num`;`src:int64`;`f:num->num`;`k:num`] CANDIDATE_DALEK_POW2K_CORE) THEN
  ASM_REWRITE_TAC[SOME_FLAGS;dalek_square_limb_registers;DALEK_FIELD51_AT_COMPONENTS] THEN
  ARM_BIGSTEP_TAC CANDIDATE_DALEK_POW2K_EXEC "s7" THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_POW2K_EXEC (8--17) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
let CANDIDATE_DALEK_POW2K_FIELD = prove
 (`!pc sp src dst f k lr. aligned 16 sp /\
    nonoverlapping (sp,96) (word pc,400) /\ nonoverlapping (sp,96) (src,40) /\
    nonoverlapping (sp,96) (dst,40) /\ nonoverlapping (dst,40) (word pc,400) /\
    (!i. i<5 ==> f i < 2 EXP 53) /\ 0<k /\ k<2 EXP 32 ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_pow2k_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 96) /\ read X0 s=src /\ read X1 s=word k /\
          read X8 s=dst /\ read X30 s=lr /\ dalek_field51_at src f s)
      (\s. read PC s=lr /\ ?g. dalek_field51_at dst g s /\ (!i. i<5 ==> g i<2 EXP 52) /\
           dalek_field51_number g MOD (2 EXP 255-19) =
           dalek_field51_number f EXP (2 EXP k) MOD (2 EXP 255-19))
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(dst,40)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`pc:num`;`sp:int64`;`src:int64`;`dst:int64`;`f:num->num`;`k:num`;`lr:int64`] CANDIDATE_DALEK_POW2K) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  ASM_MESON_TAC[DALEK_POW2K_LIMBS]);;
