(* The addition-chain caller carries a reduced field value and a bound for every stored limb. *)
let DALEK_FIELD51_REP_INPUT = prove
 (`!a v s. dalek_field51_rep a v s ==>
    ?f. dalek_field51_at a f s /\ (!i. i<5 ==> f i<2 EXP 53) /\
         dalek_field51_number f MOD (2 EXP 255-19)=v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_field51_rep;dalek_field51_read] THEN STRIP_TAC THEN
  EXISTS_TAC `\i. val(read (memory :> bytes64(word_add a (word(8*i)))) s)` THEN
  REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;dalek_field51_number;WORD_VAL] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
let DALEK_FIELD51_REP_OUTPUT = prove
 (`!a f v s. dalek_field51_at a f s /\ (!i. i<5 ==> f i<2 EXP 52) /\
      dalek_field51_number f MOD (2 EXP 255-19)=v ==> dalek_field51_rep a v s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;dalek_field51_number;
    dalek_field51_rep;dalek_field51_read] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `x<4503599627370496 ==> x<2 EXP 64`]);;
let CANDIDATE_DALEK_POW2K_REP = prove
 (`!pc sp src dst v k lr. aligned 16 sp /\
    nonoverlapping (sp,96) (word pc,400) /\ nonoverlapping (sp,96) (src,40) /\
    nonoverlapping (sp,96) (dst,40) /\ nonoverlapping (dst,40) (word pc,400) /\
    0<k /\ k<2 EXP 32 ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_pow2k_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 96) /\ read X0 s=src /\ read X1 s=word k /\
          read X8 s=dst /\ read X30 s=lr /\ dalek_field51_rep src v s)
      (\s. read PC s=lr /\ dalek_field51_rep dst (v EXP (2 EXP k) MOD (2 EXP 255-19)) s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(dst,40)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`src:int64`;`v:num`;`s0:armstate`] DALEK_FIELD51_REP_INPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`src:int64`;`dst:int64`;`f:num->num`;`k:num`;`lr:int64`] CANDIDATE_DALEK_POW2K_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate` o REWRITE_RULE[ensures]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DALEK_FIELD51_REP_OUTPUT THEN EXISTS_TAC `g:num->num` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MOD_EXP_MOD] THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_DALEK_FIELDMUL_REP = prove
 (`!pc sp left right dst u v lr. aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,224)] [(word pc,664);(left,40);(right,40);(dst,40)] /\
    nonoverlapping (dst,40) (word pc,664) ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_fieldmul_mc /\ read PC s=word pc /\
           read SP s=word_add sp (word 224) /\ read X0 s=left /\ read X1 s=right /\ read X8 s=dst /\
           read X30 s=lr /\ dalek_field51_rep left u s /\ dalek_field51_rep right v s)
      (\s. read PC s=lr /\ dalek_field51_rep dst ((u*v) MOD (2 EXP 255-19)) s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,224);memory :> bytes(dst,40)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
  MAP_EVERY (fun (p,n,f) -> MP_TAC(SPECL [p;n;`s0:armstate`] DALEK_FIELD51_REP_INPUT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN f STRIP_ASSUME_TAC)) [`left:int64`,`u:num`,`a:num->num`;`right:int64`,`v:num`,`b:num->num`] THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`left:int64`;`right:int64`;`dst:int64`;`a:num->num`;`b:num->num`;`lr:int64`] CANDIDATE_DALEK_FIELDMUL_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s0:armstate` o REWRITE_RULE[ensures]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DALEK_FIELD51_REP_OUTPUT THEN EXISTS_TAC `g:num->num` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MOD_MULT_MOD2] THEN ASM_REWRITE_TAC[]);;
