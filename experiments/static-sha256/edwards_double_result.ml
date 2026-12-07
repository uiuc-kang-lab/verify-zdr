let EDWARDS_SUB_RAW_WORD =
 let h=SPEC_ALL DALEK_FIELD51_RAW_WORD in let _,q=dest_imp(concl h) in
 GEN_ALL(prove(mk_imp(`(x:num->num) i<2 EXP 53 /\ z i<2 EXP 53`,q),
  STRIP_TAC THEN REWRITE_TAC[dalek_field51_raw] THEN
  SUBGOAL_THEN `z i<=dalek_field51_bias i+x i /\ (dalek_field51_bias i+x i)-z i<2 EXP 56` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[dalek_field51_bias] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_SUB;WORD_ADD] THEN CONJ_TAC THEN CONV_TAC WORD_RULE));;
let CANDIDATE_EDWARDS_DOUBLE_RESULT =
 let s=`s:armstate` in
 let bounds=`!i. i<5 ==> xx i<2 EXP 52 /\ yy i<2 EXP 52 /\ ss i<2 EXP 52 /\ zz i<2 EXP 52` in
 let pre=mk_abs(s,list_mk_conj[
 `aligned_bytes_loaded s (word pc) candidate_edwards_double_mc /\ read PC s=word(pc+172) /\
   read SP s=sp /\ read X29 s=word_add sp (word 224) /\ read X19 s=out /\
   dalek_field51_at (word_add sp (word 8)) xx s /\ dalek_field51_at (word_add sp (word 48)) yy s /\
   dalek_field51_at (word_add sp (word 176)) ss s`;edwards_double_twice_z;edwards_save_slots edwards_double_slots]) in
 let post=mk_abs(s,mk_conj(
 `read PC s=lr /\ read SP s=word_add sp (word 320) /\
   dalek_field51_at out (dalek_field51_diff ss (\i. xx i+yy i)) s /\
   dalek_field51_at (word_add out (word 40)) (\i. xx i+yy i) s /\
   dalek_field51_at (word_add out (word 80)) (dalek_field51_diff yy xx) s /\
   dalek_field51_at (word_add out (word 120)) (dalek_field51_diff (\i. 2*zz i) (dalek_field51_diff yy xx)) s`,
   edwards_save_arguments edwards_double_slots)) in
 let normalize=CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias] in
 let limb a b ha hb j=let i=mk_small_numeral j in
  let at f=let th=SPEC i f in MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))) in
  let g=BETA_RULE(INST[a,`x:num->num`;b,`z:num->num`;i,`i:num`] (SPEC_ALL EDWARDS_SUB_RAW_WORD)) in
  let w=MP g(CONJ(at ha)(at hb)) in let u=el 2(CONJUNCTS w) in
  let facts=CONJUNCTS w @ CONJUNCTS(MP(SPEC(lhand(concl u))DALEK_FIELD51_WORD_BITS) u) in
  MAP_EVERY(fun f->let th=normalize f in ASSUME_TAC th THEN
    ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[dalek_field51_diff;GSYM WORD_ADD;ARITH] th)))facts in
 let a=`xx:num->num` and b=`yy:num->num` and q=`ss:num->num` and cc=`\i:num. zz i*2` in
 let ab=`\i:num. xx i+yy i` and ba=`dalek_field51_diff yy xx` in
 let specbound f = let var=`j:num` in
  mk_forall(var,mk_imp(mk_binop `(<):num->num->bool` var `5`,
              mk_binop `(<):num->num->bool` (rhs(concl(DEPTH_CONV BETA_CONV(mk_comb(f,var))))) `2 EXP 53`)) in
 let collect pair=let u,v=pair in let su=specbound u and sv=specbound v in
  let add guard=SUBGOAL_THEN guard ASSUME_TAC THENL
   [DALEK_DIFFERENTIAL_BOUND_TAC ORELSE (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
       MP_TAC(last(CONJUNCTS(MP (SPEC `j:num` (ASSUME bounds)) (ASSUME `j<5`)))) THEN ARITH_TAC);ALL_TAC] in
  add su THEN add sv THEN MAP_EVERY(limb u v (ASSUME su)(ASSUME sv))(0--4) in
 GEN_ALL(prove(mk_imp(mk_conj(`aligned 16 (sp:int64) /\ nonoverlapping (sp,320) (out,160) /\ nonoverlapping (out,160) (word pc,568)`,bounds),
  vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `ensures arm P Q (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;
    X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
    MAYCHANGE[memory :> bytes(out,160)] ,, MAYCHANGE[events])`),
 STRIP_TAC THEN MAP_EVERY collect [b,a;q,ab;cc,ba] THEN
 SUBGOAL_THEN `word_add (word(dalek_field51_raw yy xx 4 DIV 2251799813685248 * 19))
   (word(dalek_field51_raw yy xx 0 MOD 2251799813685248)):int64 = word(dalek_field51_diff yy xx 0)`
  ASSUME_TAC THENL [REWRITE_TAC[dalek_field51_diff;ARITH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM WORD_ADD;MULT_SYM;ADD_SYM] THEN NO_TAC;ALL_TAC] THEN
 REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
 ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_DOUBLE_EXEC (1--99) THEN ENSURES_FINAL_STATE_TAC THEN
 ASM_REWRITE_TAC[dalek_field51_diff;ARITH;GSYM WORD_ADD;MULT_SYM] THEN
 CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
 ASM_REWRITE_TAC[GSYM WORD_ADD;ADD_SYM;MULT_SYM] THEN
 REWRITE_TAC[WORD_ADD] THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE));;
