(* The detached caller observes X19 and X22 at RET. Track their actual
   saved words across the repeated bulk block and recover them on exit. *)
let snow_stream_keep_slots run writes =
 let frame=chacha20_run_frame run in
 let same=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes64(p:int64)` `8` in
 let keep=`\s:armstate. read(memory :> bytes64(word_add sp (word 88)))s=saved19 /\
                      read(memory :> bytes64(word_add sp (word 64)))s=saved22` in
 let guard=dalek_region_layout writes `[(sp:int64,96)]` in
 let stable=GEN_ALL(prove(mk_imp(guard,
   list_mk_forall([`s:armstate`;`t:armstate`],mk_imp(mk_conj(mk_comb(keep,`s:armstate`),list_mk_comb(frame,[`s:armstate`;`t:armstate`])),mk_comb(keep,`t:armstate`)))),
   BETA_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   chacha20_stream_read_slot same `word_add sp (word 88):int64` `8` THEN
   chacha20_stream_read_slot same `word_add sp (word 64):int64` `8` THEN ASM_REWRITE_TAC[])) in
 chacha20_apply_stable run stable;;

let CANDIDATE_SNOW_STREAM_ALIGNED_RESTORE = prove
 (`!pc sp core lr saved19 saved22.
    aligned 16 sp /\ nonoverlapping (sp,96) (word_add core (word 128),1) /\
    nonoverlapping (word pc,908) (word_add core (word 128),1) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+420) /\
          read SP s=sp /\ read X19 s=core /\ read X22 s=word 0 /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr /\
          read(memory :> bytes64(word_add sp (word 88)))s=saved19 /\ read(memory :> bytes64(word_add sp (word 64)))s=saved22)
     (\s. read PC s=lr /\ read X19 s=saved19 /\ read X22 s=saved22 /\ read SP s=word_add sp (word 96) /\
          read (memory :> bytes8(word_add core (word 128))) s=word 0)
     (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X29;X30] ,,
      MAYCHANGE [memory :> bytes(word_add core (word 128),1)] ,, MAYCHANGE [events])`,
   REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_STREAM_EMPTY_CALL_EXEC [1] THEN
   ARM_STEPS_TAC AEAD_STREAM_RETURN_EXEC (2--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_SNOW_STREAM_SOURCE = chacha20_apply_stable
 CANDIDATE_SNOW_TRANSPORT_STREAM_SAVE CANDIDATE_CHACHA20_STREAM_SOURCE_STABLE;;

let CANDIDATE_SNOW_STREAM_BULK_CONTEXT = snow_stream_keep_slots CANDIDATE_CHACHA20_STREAM_BULK_CONTEXT
 `[(word_sub sp (word 176):int64,176);(dst:int64,64*q);(word_add core (word 48):int64,4)]`;;

let CANDIDATE_SNOW_STREAM_EXIT_OUTPUT = chacha20_apply_stable
 CANDIDATE_SNOW_STREAM_ALIGNED_RESTORE CANDIDATE_CHACHA20_STREAM_OUTPUT_STABLE;;

let CANDIDATE_SNOW_STREAM_FULL_BLOCKS =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let len=`64*q` and n=`q:num` in let ctr=mk_comb(`chacha20_counter`,v) in
  let prefix=INST[len,`n:num`;len,`amount:num`;ctr,`ctr:int32`] (SPEC_ALL CANDIDATE_SNOW_STREAM_SOURCE)
  and bulk=INST[len,`amount:num`] (SPEC_ALL CANDIDATE_SNOW_STREAM_BULK_CONTEXT)
  and exit=SPEC_ALL CANDIDATE_SNOW_STREAM_EXIT_OUTPUT in
  let guard=`pc=0xb44cd4 /\ 0<q /\ 64*q<2 EXP 63 /\
      q<=2 EXP 32-1-val(chacha20_counter v) /\ chacha20_stream_geometry pc sp core dst (64*q)` in
  let rules=[chacha20_stream_geometry;chacha20_bulk_geometry;chacha20_stream_source;chacha20_stream_context;
    chacha20_stream_output;ALLPAIRS;ALL;WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64 = sp`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64 = word_add sp (word 24)`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 8):int64 = word_add sp (word 16)`;
    prove(`((64*q+63) DIV 64=q) /\ ((64*q) DIV 64=q) /\ ((64*q) MOD 64=0)`, SIMP_TAC[DIV_MULT_ADD;DIV_MULT;MOD_MULT; ARITH_RULE `~(64=0)`;ARITH_RULE `63 DIV 64=0`;ADD_CLAUSES])] in
  let ready th=let cond=fst(dest_imp(concl th)) in
    let g=prove(mk_imp(guard,cond),REWRITE_TAC rules THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT STRIP_TAC THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      FIRST[ASM_ARITH_TAC THEN NO_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]) in
    MP th (MP g (ASSUME guard)) in
  let framed (goal,tac)=TAC_PROOF((["",ASSUME guard],goal),tac) in
  let connect left right =
    let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
    let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),
      MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
       [BETA_TAC THEN REWRITE_TAC rules THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ACCEPT_TAC right]) in
    MATCH_MP ENSURES_TRANS (CONJ left at) in
  let run=connect (connect (ready prefix) (ready bulk)) (ready exit) in
  let h,args=strip_comb(concl run) in
  let entry=`\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\
     aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\ read PC s=word pc /\
     read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word(64*q) /\
     read X19 s=saved19 /\ read X22 s=saved22 /\ read X30 s=lr /\ read (memory :> bytes8(word_add core (word 128))) s=word 0 /\
     chacha20_words_at core v s /\ (!j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j) (msg j) s)` in
  GEN_ALL(DISCH guard(framed(list_mk_comb(h,[hd args;entry;el 2 args;el 3 args]),
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 args) THEN CONJ_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[chacha20_stream_source] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[CHACHA20_STREAM_WORDS_COUNTER];ACCEPT_TAC run])));;
