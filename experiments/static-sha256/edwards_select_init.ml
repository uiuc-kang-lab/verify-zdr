let edwards_select_slots=map(fun(n,o')->n,o'-128) edwards_add_slots;;
let edwards_select_identity =
 `\i:num. if i=0 \/ i=5 \/ i=10 then word 1:int64 else word 0`;;
let edwards_select_live =
 `read SP s=sp /\ read X19 s=out /\ read X29 s=word_add sp (word 128) /\
   read X24 s=word_zx(edwards_select_signed neg mag) /\ read X25 s=word_zx(edwards_select_sign neg) /\
   read X26 s=word_zx(word_add(edwards_select_sign neg)(edwards_select_signed neg mag))`;;
let CANDIDATE_EDWARDS_SELECT_INIT =
 let s=`s:armstate` and image=`aligned_bytes_loaded s (word pc) candidate_edwards_select_mc` in
 let pre=mk_abs(s,list_mk_conj[image;`read PC s=word pc /\ read SP s=word_add sp (word 224) /\
   read X0 s=out /\ read X1 s=table /\ read X2 s=word_zx(word_zx(edwards_select_signed neg mag):byte) /\
   read(memory :> bytes128(word 0x200510)) s=word 1`;edwards_save_arguments edwards_select_slots]) in
 let post=mk_abs(s,list_mk_conj[`read PC s=word(pc+112) /\ read X27 s=word_add table (word 128) /\ read X28 s=word 1`;
    edwards_select_live;edwards_select_acc `sp:int64` edwards_select_identity;edwards_save_slots edwards_select_slots]) in
 let finite (hs,w as goal)=let mag=`mag:num` and neg=`neg:bool` in
  let f=mk_forall(neg,mk_forall(mag,mk_imp(`mag<9`,mk_imp(`neg ==> 0<mag`,w)))) in
  let th=prove(f,GEN_TAC THEN BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[edwards_select_sign;edwards_select_signed] THEN
   CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[]) in
  ACCEPT_TAC(MP(MP(SPECL[neg;mag]th)(ASSUME `mag<9`))(ASSUME `neg ==> 0<mag`))goal in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `pc=0xb4653c /\ mag<9 /\ (neg ==> 0<mag) /\ aligned 16 (sp:int64) /\
   ALLPAIRS nonoverlapping [(sp,224)] [(word pc,628);(word 0x200510,16)] ==>
   ensures arm P Q (MAYCHANGE[PC;SP;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29] ,,
    MAYCHANGE[Q0] ,, MAYCHANGE[memory :> bytes(sp,224)] ,, MAYCHANGE[events])`,
  DISCH_THEN(fun g->let loc,rest=CONJ_PAIR g in STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] rest) THEN
   BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_SELECT_EXEC (1--12) THEN
   RULE_ASSUM_TAC(fun h->if is_eq(concl h) && lhs(concl h)=`read X8 s12` then
     CONV_RULE(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) (REWRITE_RULE[loc;GSYM WORD_ADD;GSYM WORD_SUB] h)
    else h) THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_SELECT_EXEC (13--28) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH;GSYM WORD_ADD] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
   REPEAT CONJ_TAC THEN FIRST[CONV_TAC WORD_RULE THEN NO_TAC;finite])));;
