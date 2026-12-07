let CANDIDATE_EDWARDS_SELECT_SIGN_CALL = prove
 (`!pc neg mag. pc=0xb4653c /\ mag<9 /\ (neg ==> 0<mag) ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_select_mc /\ read PC s=word(pc+332) /\
         read X24 s=word_zx(edwards_select_signed neg mag))
    (\s. read PC s=word 0xb46528 /\ read X30 s=word(pc+340) /\ read X0 s=word(bitval neg))
    (MAYCHANGE[PC;X0;X30] ,, MAYCHANGE[events])`,
 REPEAT GEN_TAC THEN DISCH_THEN(fun h->let loc,rest=CONJ_PAIR h in STRIP_ASSUME_TAC rest THEN
  ARM_SIM_TAC CANDIDATE_EDWARDS_SELECT_EXEC (1--2) THEN
  ASM_REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REPEAT CONJ_TAC THEN FIRST[CONV_TAC WORD_RULE THEN NO_TAC;
   (fun ((_,w) as goal)->let n=`mag:num` and b=`neg:bool` in
    let f=mk_forall(b,mk_forall(n,mk_imp(`mag<9`,mk_imp(`neg ==> 0<mag`,w)))) in
    let checked=prove(f,GEN_TAC THEN BOOL_CASES_TAC b THEN REWRITE_TAC[edwards_select_signed;BITVAL_CLAUSES] THEN
     CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
     CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV))) in
    ACCEPT_TAC(MP(MP(SPECL[b;n]checked)(ASSUME`mag<9`))(ASSUME`neg ==> 0<mag`))goal)]));;
