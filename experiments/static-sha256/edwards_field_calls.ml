(* The numerator Z+Y can have 53-bit limbs. It is a valid mul operand,
   while the representation used for returned field values has 52-bit limbs. *)
let CANDIDATE_EDWARDS_FIELDMUL_LIMBS_REP = prove
 (`!pc sp left right dst f v lr.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,224)] [(word pc,664);(left,40);(right,40);(dst,40)] /\
    nonoverlapping (dst,40) (word pc,664) /\ (!i. i<5 ==> f i<2 EXP 53) ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_fieldmul_mc /\ read PC s=word pc /\
           read SP s=word_add sp (word 224) /\ read X0 s=left /\ read X1 s=right /\ read X8 s=dst /\
           read X30 s=lr /\ dalek_field51_at left f s /\ dalek_field51_rep right v s)
      (\s. read PC s=lr /\ dalek_field51_rep dst ((dalek_field51_number f*v) MOD (2 EXP 255-19)) s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,224);memory :> bytes(dst,40)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`right:int64`;`v:num`;`s0:armstate`] DALEK_FIELD51_REP_INPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`left:int64`;`right:int64`;`dst:int64`;`f:num->num`;`b:num->num`;`lr:int64`] CANDIDATE_DALEK_FIELDMUL_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s0:armstate` o REWRITE_RULE[ensures]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DALEK_FIELD51_REP_OUTPUT THEN EXISTS_TAC `g:num->num` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MOD_MULT_RMOD]);;
let CANDIDATE_EDWARDS_ENCODE_REP =
 let th=SPEC_ALL CANDIDATE_EDWARDS_ENCODE in
 let guard,statement=dest_imp(concl th) in let head,parts=strip_comb statement in
 let s,p=dest_abs(el 1 parts) and _,q=dest_abs(el 2 parts) in
 let regs,reads=chop_list 5 (conjuncts p) in
 let pre=mk_abs(s,list_mk_conj(regs @ [dalek_power_rep `src:int64` `v:num`])) in
 let post=mk_abs(s,mk_conj(hd(conjuncts q),mk_eq(lhs(last(conjuncts q)),`v:num`))) in
 let ghost=INST(map(fun t->vsubst [`s0:armstate`,s] (lhs t),rhs t) reads) th in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[hd parts;pre;post;el 3 parts])),
  REWRITE_TAC[dalek_field51_rep;dalek_field51_read] THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN MP_TAC ghost THEN ASM_REWRITE_TAC[ensures] THEN
  DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_TO_MONT_INPUT_REP =
 let th=SPEC_ALL CANDIDATE_EDWARDS_TO_MONT_INPUTS in
 let guard,g=dest_imp(concl th) in let h,args=strip_comb g in let s,q=dest_abs(el 2 args) in
 let _,f=strip_comb `dalek_field51_at (word_add sp (word 40)) (dalek_field51_diff z y) s` in
 let old=list_mk_comb(`dalek_field51_at`,f) and value=`dalek_field51_number(dalek_field51_diff z y) MOD (2 EXP 255-19)` in
 let newq=mk_abs(s,subst[dalek_power_rep(hd f)value,old] q) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd args;el 1 args;newq;el 3 args])),
  DISCH_THEN(fun h->ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC (el 2 args) THEN CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DALEK_FIELD51_REP_OUTPUT THEN EXISTS_TAC `dalek_field51_diff z y` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DALEK_FIELD51_RANGES];ASM_REWRITE_TAC[MP th (ASSUME guard)]]));;
