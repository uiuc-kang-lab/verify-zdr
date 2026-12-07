(* Four consecutive doublings copy 120 bytes of projective coordinates into
   the same argument buffer before branching to the real doubling routine. *)
let edwards_scalar_projective_words = new_definition
 `edwards_scalar_projective_words sp off (pairs:num->int128) (last:int64) s <=>
   (!i. i<7 ==> read(memory :> bytes128(word_add sp (word(off+16*i)))) s=pairs i) /\
   read(memory :> bytes64(word_add sp (word(off+112)))) s=last`;;
let edwards_scalar_double_dispatch offset =
 let start=mk_small_numeral offset and after=mk_small_numeral(offset+64) in
 GEN_ALL(prove(vsubst[start,`start:num`;after,`after:num`]
  `pc=0xb47268 /\ aligned 16 (sp:int64) /\ nonoverlapping(sp,2016)(word pc,1556) ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+start) /\
         read SP s=sp /\ read X29 s=word_add sp (word 1952) /\ edwards_scalar_projective_words sp 1792 v last s)
    (\s. read PC s=word 0xb467b0 /\ read X30 s=word(pc+after) /\
         read SP s=sp /\ read X0 s=word_add sp (word 1344) /\ read X8 s=word_add sp (word 1632) /\
         edwards_scalar_projective_words sp 1344 v last s)
    (MAYCHANGE[PC;X0;X8;X30] ,, MAYCHANGE[Q0;Q1;Q2] ,,
     MAYCHANGE[memory :> bytes(word_add sp (word 1344),120)] ,, MAYCHANGE[events])`,
  DISCH_THEN(fun g->let loc,r=CONJ_PAIR g in STRIP_ASSUME_TAC r THEN
  REWRITE_TAC[edwards_scalar_projective_words;ARITH] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun h->if is_forall(concl h) then
   MAP_EVERY(fun n->ASSUME_TAC(REWRITE_RULE[ARITH](SPEC(mk_small_numeral n)h)))(0--6) else failwith "pairs") THEN
  ARM_STEPS_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--16) THEN ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN ASM_REWRITE_TAC[loc;WORD_ADD_ASSOC_CONSTS;ARITH;GSYM WORD_ADD;GSYM WORD_SUB] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_RULE))));;
let CANDIDATE_EDWARDS_SCALAR_DOUBLE_DISPATCHES = map edwards_scalar_double_dispatch [900;1012;1124;1236];;
let CANDIDATE_EDWARDS_SCALAR_FOUR_DOUBLE_CALLS =
 let cases=map SPEC_ALL CANDIDATE_EDWARDS_SCALAR_DOUBLE_DISPATCHES in
 let statement=subst[`900+112*k`,`900`;`964+112*k`,`964`](concl(hd cases)) in
 let finite=mk_forall(`k:num`,mk_imp(`k<4`,statement)) in
 GEN_ALL(prove(finite,CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
   REPEAT CONJ_TAC THEN FIRST(map(ACCEPT_TAC o CONV_RULE NUM_REDUCE_CONV)cases)));;
