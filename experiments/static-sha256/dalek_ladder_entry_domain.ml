(* The raw clamp writes its input and frame; the first swap also uses the
   volatile helper's 16-byte frame. All differential instructions and the five
   limbs of 121666 survive those writes. *)
let CANDIDATE_DALEK_ENTRY_CODE_STABLE =
  let _,ens = dest_imp(concl(SPEC_ALL CANDIDATE_DALEK_LADDER_FROM_CLAMP_LIVE)) in
  let _,args = strip_comb ens in
  dalek_differential_frame_stable (el 3 args) [SOME_FLAGS]
    `[(sp:int64,400);(seed:int64,32);(bb:int64,16)]`;;

let CANDIDATE_DALEK_LADDER_FROM_CLAMP_DOMAIN =
  let stable = SPEC_ALL CANDIDATE_DALEK_ENTRY_CODE_STABLE
  and run = SPEC_ALL CANDIDATE_DALEK_LADDER_FROM_CLAMP_LIVE in
  let guard = mk_conj(fst(dest_imp(concl run)),fst(dest_imp(concl stable))) in
  let parts = CONJ_PAIR(ASSUME guard) in
  GEN_ALL(DISCH guard (BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT
    (CONJ (MP stable (snd parts)) (MP run (fst parts))))));;

let dalek_raw_return_frame = new_definition
 `dalek_raw_return_frame sp output fp lr r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 s <=>
    aligned_bytes_loaded s (word 0xb45518) candidate_dalek_clamp_mc /\
    read (memory :> bytes64 sp) s=output /\
    read (memory :> bytes64(word_add sp (word 256))) s=word_add sp (word 384) /\
    read (memory :> bytes64(word_add sp (word 264))) s=word 0xb45550 /\
    read (memory :> bytes64(word_add sp (word 272))) s=r28 /\ read (memory :> bytes64(word_add sp (word 280))) s=r27 /\
    read (memory :> bytes64(word_add sp (word 288))) s=r26 /\ read (memory :> bytes64(word_add sp (word 296))) s=r25 /\
    read (memory :> bytes64(word_add sp (word 304))) s=r24 /\ read (memory :> bytes64(word_add sp (word 312))) s=r23 /\
    read (memory :> bytes64(word_add sp (word 320))) s=r22 /\ read (memory :> bytes64(word_add sp (word 328))) s=r21 /\
    read (memory :> bytes64(word_add sp (word 336))) s=r20 /\ read (memory :> bytes64(word_add sp (word 344))) s=r19 /\
    read (memory :> bytes64(word_add sp (word 384))) s=fp /\ read (memory :> bytes64(word_add sp (word 392))) s=lr`;;

let CANDIDATE_X25519_RAW_LADDER_ENTRY =
  let entry = SPEC_ALL CANDIDATE_DALEK_LADDER_FROM_CLAMP_DOMAIN in
  let guard,ens=dest_imp(concl entry) in let h,args=strip_comb ens in
  let pre = `\s. (dalek_loop_call 0xb461b8 sp (word_add sp (word 352)) (dalek_clamped_scalar seedvalue)
        raw T 254 (SND(dalek_native_initial raw),FST(dalek_native_initial raw)) s /\ dalek_differential_code s) /\
        dalek_raw_return_frame sp output fp lr r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 s` in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd args;el 1 args;pre;el 3 args])),DISCH_TAC THEN
   MP_TAC(MATCH_MP entry (ASSUME guard)) THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
   GEN_TAC THEN REWRITE_TAC[dalek_loop_call;dalek_loop_state;dalek_loop_live;dalek_raw_return_frame;
     dalek_native_initial;FST;SND;BITVAL_CLAUSES] THEN
   CONV_TAC(DEPTH_CONV NUM_RED_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV) THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_DALEK_RAW_FRAME_STABLE =
  let frame = `dalek_full_loop_frame bb sp scratch n` in
  let defs = [dalek_full_loop_frame;dalek_loop_caller_frame;SOME_FLAGS] in
  let areas = mk_list(dest_list dalek_intercall_writes @ [`(scratch:int64,n:num)`],`:int64#num`) in
  let image = dalek_framed_read frame defs areas `memory :> bytes(p:int64,span)` `span:num`
  and slot = dalek_framed_read frame defs areas `memory :> bytes64(p:int64)` `8` in
  let nbytes = CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` candidate_dalek_clamp_mc) in
  let use th = MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
  GEN_ALL(prove(`ALLPAIRS nonoverlapping [(bb:int64,16);(scratch:int64,n)]
                  [(sp:int64,400);(word 0xb45518:int64,68)] /\ nonoverlapping (sp,400) (word 0xb45518:int64,68)
    ==> !s t. dalek_raw_return_frame sp output fp lr r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 s /\
              dalek_full_loop_frame bb sp scratch n s t
          ==> dalek_raw_return_frame sp output fp lr r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 t`,
    REWRITE_TAC[ALLPAIRS;ALL;dalek_raw_return_frame;DALEK_CODE_AS_MEMORY;nbytes] THEN
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    use(INST [`word 0xb45518:int64`,`p:int64`;`68`,`span:num`] image) THEN
    MAP_EVERY (fun k -> let a=if k=0 then `sp:int64` else
      mk_binop `word_add:int64->int64->int64` `sp:int64` (mk_comb(`word:num->int64`,mk_small_numeral k)) in
      use(INST [a,`p:int64`] slot)) [0;256;264;272;280;288;296;304;312;320;328;336;344;384;392] THEN
    ASM_REWRITE_TAC[]));;

let CANDIDATE_DALEK_CLAMP_RETURN = prove
 (`!pc sp fp lr. aligned 16 sp ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_dalek_clamp_mc /\ read PC s = word(pc+56) /\
         read SP s = word_add sp (word 352) /\
         read (memory :> bytes64(word_add sp (word 384))) s = fp /\
         read (memory :> bytes64(word_add sp (word 392))) s = lr)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 400) /\ read X29 s=fp /\ read X30 s=lr)
    (MAYCHANGE [PC;SP;X29;X30] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_DALEK_CLAMP_EXEC (1--3));;
