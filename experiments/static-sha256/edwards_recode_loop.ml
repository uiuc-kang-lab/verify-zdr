let edwards_window_head = new_definition
 `edwards_window_head pc digits a i s <=>
   aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+if i<63 then 700 else 740) /\
   read X8 s=word(edwards_window_value a i) /\ read X9 s=word_add digits (word(i+1)) /\ read X10 s=word(63-i) /\
   read(memory :> bytes8(word_add digits (word i))) s=word(edwards_window_value a i) /\
   (!k. k<i ==> read(memory :> bytes8(word_add digits (word k))) s=edwards_recode_digit(edwards_window_value a k)) /\
   (!k. i<k /\ k<64 ==> read(memory :> bytes8(word_add digits (word k))) s=word(a k))`;;
let edwards_window_keep = new_definition
 `edwards_window_keep pc digits a i s <=>
   aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\
   (!k. k<i ==> read(memory :> bytes8(word_add digits (word k))) s=edwards_recode_digit(edwards_window_value a k)) /\
   (!k. SUC i<k /\ k<64 ==> read(memory :> bytes8(word_add digits (word k))) s=word(a k))`;;
let edwards_window_frame =
 `MAYCHANGE [PC;X8;X9;X10;X11;X12;X13] ,, MAYCHANGE SOME_FLAGS ,,
  MAYCHANGE [memory :> bytes(digits,64)] ,, MAYCHANGE [events]`;;
let edwards_window_local_frame =
 `MAYCHANGE [PC;X8;X9;X10;X11;X12;X13] ,, MAYCHANGE SOME_FLAGS ,,
  MAYCHANGE [memory :> bytes(word_add digits (word i),2)] ,, MAYCHANGE [events]`;;
let EDWARDS_WINDOW_KEEP =
 let areas=`[(word_add digits (word i):int64,2)]` in
 let keep=dalek_framed_read edwards_window_local_frame [SOME_FLAGS] areas `memory :> bytes8 p` `1` in
 let code=dalek_framed_read edwards_window_local_frame [SOME_FLAGS] areas `memory :> bytes(p:int64,1556)` `1556` in
 let size=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_edwards_scalar_mul_mc) in
 let unchanged = X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `read(memory :> bytes8(word_add digits (word k))) t = read(memory :> bytes8(word_add digits (word k))) s`
    SUBST1_TAC THENL
   [MATCH_MP_TAC(INST[`word_add digits (word k):int64`,`p:int64`] keep) THEN
    ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;
    ASM_SIMP_TAC[]] in
 GEN_ALL(prove(vsubst[edwards_window_local_frame,`frame:armstate->armstate->bool`]
  `i<63 /\ nonoverlapping (digits,64) (word pc,1556) ==>
   !s t. edwards_window_keep pc digits a i s /\ frame s t ==> edwards_window_keep pc digits a i t`,
  STRIP_TAC THEN REWRITE_TAC[edwards_window_keep;DALEK_CODE_AS_MEMORY;size] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST[`word pc:int64`,`p:int64`] code) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN ANTS_TAC THENL
   [NONOVERLAPPING_TAC;DISCH_TAC] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [unchanged;unchanged]));;
let CANDIDATE_EDWARDS_WINDOW_STEP =
 let at t=vsubst[t,`n:num`] `word_add digits (word n):int64` in
 let th=INST [at `i+1`,`ptr:int64`;at `i:num`,`prev:int64`;`edwards_window_value a i`,`n:num`;
               `a(SUC i):num`,`m:num`;`62-i`,`j:num`] (SPEC_ALL CANDIDATE_EDWARDS_RECODE) in
 GEN_ALL(prove(vsubst[edwards_window_frame,`frame:armstate->armstate->bool`]
  `nonoverlapping (digits,64) (word pc,1556) /\ (!j. a j<16) /\ i<63 ==>
   ensures arm (edwards_window_head pc digits a i) (edwards_window_head pc digits a (SUC i)) frame`,
  STRIP_TAC THEN MP_TAC th THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;ASM_SIMP_TAC[] THEN NO_TAC;
      ACCEPT_TAC (CONJUNCT2(SPEC `i:num`(MP(SPEC `a:num->num` EDWARDS_WINDOW_BOUNDS)(ASSUME `!j:num. a j<16`)))) THEN NO_TAC;
      ASM_ARITH_TAC;
      REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN NO_TAC; NONOVERLAPPING_TAC];ALL_TAC] THEN
  DISCH_THEN(fun step->let stable=MP(SPEC_ALL EDWARDS_WINDOW_KEEP)(CONJ(ASSUME`i<63`)(ASSUME`nonoverlapping (digits:int64,64) (word pc,1556)`)) in
    let leaf=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable step)) in
    let _,parts=strip_comb(concl leaf) in MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
    MAP_EVERY EXISTS_TAC[el 1 parts;el 2 parts] THEN CONJ_TAC THENL
     [REWRITE_TAC[edwards_window_head;edwards_window_keep] THEN BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM ADD1;ARITH_RULE `i<63 ==> SUC(62-i)=63-i /\ SUC i<64 /\ i<SUC i`] THEN ASM_MESON_TAC[ARITH_RULE `SUC i<k ==> i<k`];ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[edwards_window_head;edwards_window_keep] THEN BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(62-i=0 <=> ~(SUC i<63)) /\ 63-SUC i=62-i` STRIP_ASSUME_TAC THENL[ASM_ARITH_TAC;ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[edwards_window_value;GSYM ADD1;ARITH_RULE `(a+b)+c=a+(b+c)`]) THEN
      ASM_REWRITE_TAC[edwards_window_value;edwards_window_carry;GSYM ADD1;WORD_ADD_ASSOC_CONSTS;ARITH_RULE `(a+b)+c=a+(b+c)`] THEN
      ASM_CASES_TAC `SUC i<63` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
       [REWRITE_TAC[ADD1] THEN CONV_TAC WORD_RULE;
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_CASES_TAC `k:num=i` THENL
         [ASM_REWRITE_TAC[edwards_window_value];
          SUBGOAL_THEN `k<i` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[edwards_window_value]]]];ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (el 3 parts) THEN CONJ_TAC THENL
     [REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC leaf])));;
let CANDIDATE_EDWARDS_WINDOW_63 =
 GEN_ALL(prove(vsubst[edwards_window_frame,`frame:armstate->armstate->bool`]
  `nonoverlapping (digits,64) (word pc,1556) /\ (!j. a j<16) ==>
   ensures arm (edwards_window_head pc digits a 0) (edwards_window_head pc digits a 63) frame`,
  STRIP_TAC THEN SUBGOAL_THEN (vsubst[edwards_window_frame,`frame:armstate->armstate->bool`]
   `!i. i<63 ==> ensures arm (edwards_window_head pc digits a 0) (edwards_window_head pc digits a (SUC i)) frame`) MP_TAC THENL
   [INDUCT_TAC THEN DISCH_TAC THENL[MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_WINDOW_STEP) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC `edwards_window_head pc digits a (SUC i)` THEN CONJ_TAC THENL
     [REWRITE_TAC[SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `SUC i<63 ==> i<63`];
      MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_WINDOW_STEP) THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `62`) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]]));;
