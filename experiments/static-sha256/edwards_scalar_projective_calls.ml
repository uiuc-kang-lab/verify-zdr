(* Before each doubling and before indexing the next signed addend, the
   same completed point is converted by three linked field multiplications. *)
let edwards_scalar_projective_live =
 `read SP s=sp /\ read X20 s=word_add sp (word 1632) /\ read X21 s=word_add sp (word 1792) /\
   read X29 s=word_add sp (word 1952)`;;
let edwards_scalar_inner_product k j =
 let sites=[0,0,3;1,1,2;2,2,3;3,0,1] in
 let d,l,r=el j sites and loc=852+112*k+16*j in
 let at=edwards_select_offset `sp:int64` and s=`s:armstate` in
 let pre=mk_abs(s,mk_conj(vsubst[mk_small_numeral loc,`lo:num`]
   `aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+lo)`,edwards_scalar_projective_live)) in
 let post=mk_abs(s,list_mk_conj[`read PC s=word 0xb45f20`;
   vsubst[mk_small_numeral(loc+16),`hi:num`;at(1792+40*d),`dst:int64`;at(1632+40*l),`left:int64`;at(1632+40*r),`right:int64`]
    `read X30 s=word(pc+hi) /\ read X8 s=dst /\ read X0 s=left /\ read X1 s=right`]) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `pc=0xb47268 ==> ensures arm P Q (MAYCHANGE[PC;X0;X1;X8;X30] ,, MAYCHANGE[events])`,
  DISCH_THEN(fun base->ARM_SIM_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--4) THEN
   REWRITE_TAC[base;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_RULE))));;
let edwards_scalar_inner_family j =
 let cases=map(fun k->SPEC_ALL(edwards_scalar_inner_product k j))(0--4) and off=852+16*j in
 let lift n=mk_comb(mk_comb(`(+):num->num->num`,mk_small_numeral n),`112*k`),mk_small_numeral n in
 let goal=subst[lift off;lift(off+16)](concl(hd cases)) in
 GEN_ALL(prove(mk_forall(`k:num`,mk_imp(`k<5`,goal)),
   CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
   REWRITE_TAC[GSYM CONJ_ASSOC] THEN REPEAT CONJ_TAC THEN FIRST(map(ACCEPT_TAC o REWRITE_RULE[GSYM CONJ_ASSOC] o CONV_RULE NUM_REDUCE_CONV)cases)));;
let CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_X = edwards_scalar_inner_family 0;;
let CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_Y = edwards_scalar_inner_family 1;;
let CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_Z = edwards_scalar_inner_family 2;;
let CANDIDATE_EDWARDS_SCALAR_EXTENDED_T = edwards_scalar_inner_product 4 3;;
let CANDIDATE_EDWARDS_SCALAR_LOOP_START = prove
 (`!pc sp. ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+844) /\ read SP s=sp)
    (\s. read PC s=word(pc+852) /\ read X22 s=word 62 /\ read X23 s=word_add sp (word 1280))
    (MAYCHANGE[PC;X22;X23] ,, MAYCHANGE[events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--2));;
