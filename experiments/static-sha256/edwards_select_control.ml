(* Signed lookup compares the low 16 bits of a sign-corrected magnitude
   against each row number. Both comparisons go through the same linked
   five-instruction black-box routine as the Montgomery ladder. *)
let edwards_select_sign = new_definition
 `edwards_select_sign neg:int32 = if neg then word_not(word 0) else word 0`;;
let edwards_select_signed = new_definition
 `edwards_select_signed neg mag:int32 = if neg then word_neg(word mag) else word mag`;;
let edwards_select_equal = new_definition
 `edwards_select_equal neg mag j <=>
   (word_zx(word_xor (word_add(edwards_select_sign neg)(edwards_select_signed neg mag)) (word j)):int16) =
   word_zx(edwards_select_sign neg)`;;
let EDWARDS_SELECT_EQUAL = prove
 (`!neg. !mag. mag<9 ==> !j. j<9 ==> (edwards_select_equal neg mag j <=> j=mag)`,
  GEN_TAC THEN BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[edwards_select_equal;edwards_select_sign;edwards_select_signed] THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)));;
let CANDIDATE_EDWARDS_SELECT_EQUAL_CALL = prove
 (`!pc neg mag j. pc=0xb4653c /\ mag<9 /\ j<9 ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_select_mc /\ read PC s=word(pc+112) /\
         read X25 s=word_zx(edwards_select_sign neg) /\
         read X26 s=word_zx(word_add(edwards_select_sign neg)(edwards_select_signed neg mag)) /\ read X28 s=word j)
    (\s. read PC s=word 0xb46528 /\ read X30 s=word(pc+132) /\ read X0 s=word(bitval(j=mag)))
    (MAYCHANGE[PC;X0;X8;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE[events])`,
  let finite (hs,w as goal)=
   let j=`j:num` and mag=`mag:num` and neg=`neg:bool` in
   let statement=mk_forall(neg,mk_forall(mag,mk_imp(`mag<9`,mk_forall(j,mk_imp(`j<9`,w))))) in
   let th=prove(statement,GEN_TAC THEN BOOL_CASES_TAC `neg:bool` THEN
    REWRITE_TAC[edwards_select_sign;edwards_select_signed;BITVAL_CLAUSES;WORD_BITVAL] THEN
    CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[]) in
   ACCEPT_TAC(MP(SPEC j(MP(SPECL[neg;mag]th)(ASSUME `mag<9`)))(ASSUME `j<9`))goal in
  REPEAT GEN_TAC THEN DISCH_THEN(fun g->let loc,range=CONJ_PAIR g in STRIP_ASSUME_TAC range THEN
   REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC CANDIDATE_EDWARDS_SELECT_EXEC (1--5) THEN
   REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
   REPEAT CONJ_TAC THEN FIRST[CONV_TAC WORD_RULE THEN NO_TAC;finite]));;
