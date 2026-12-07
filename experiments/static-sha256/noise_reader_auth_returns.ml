(* The error and success continuations run to the public Noise reader return.
   The success input is the 32-byte transcript digest after its hash call. *)
let noise_reader_exit_compose goal cuts =
  let rules=[ALLPAIRS;ALL;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC NOISE_READER_AUTH_STATUS_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    EVERY (mapi(fun i th->apply ("s"^string_of_int(i+1)) th) cuts) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY MONOTONE_MAYCHANGE_TAC));;

let CANDIDATE_NOISE_READER_AUTH_REJECT_RETURN =
  let pc = `0xb06660` in
  let rejected = INST [`F`,`ok:bool`] (SPEC_ALL CANDIDATE_NOISE_READER_AUTH_RETIRE) in
  let key = SPEC_ALL(SPEC pc CANDIDATE_NOISE_READER_REJECT_DROP_KEY)
  and ret = SPEC_ALL(SPEC pc CANDIDATE_NOISE_READER_SHARED_DROP_RETURN) in
  noise_reader_exit_compose
   `aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,656);(obj,32);(out,1)]
            [(word 0xb06660,2136);(word 0xb41e90,12);(state,64)] /\
     nonoverlapping (sp,656) (obj,32) /\ nonoverlapping (sp,656) (out,1) /\ nonoverlapping (obj,32) (out,1)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc /\
            aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\ read PC s = word(0xb06660+844) /\
            read SP s = sp /\ read X29 s = word_add sp (word 560) /\ read X23 s = obj /\ read X28 s = word 0xb41e90 /\
            read X19 s = out /\ read X21 s = packet /\ read X22 s = adapter /\
            read (memory :> bytes128(word 0x202d38)) s = word 0 /\ read (memory :> bytes128(word 0x202d48)) s = word 0 /\
            read (memory :> bytes8(word_add sp (word 352))) s = word 1 /\
            read (memory :> bytes64(word_add sp (word 568))) s = lr /\ read (memory :> bytes(state,64)) s = oldstate)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 656) /\ read (memory :> bytes8 out) s = word 0 /\
            read (memory :> bytes(state,64)) s = oldstate /\ read (memory :> bytes256 obj) s = word 0 /\
            read (memory :> bytes256(word_add sp (word 496))) s = word 0 /\
            read (memory :> bytes256(word_add sp (word 160))) s = word 0 /\ read (memory :> bytes256(word_add sp (word 192))) s = word 0)
       (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,560);memory :> bytes(obj,32);memory :> bytes(out,1)])`
   [rejected;key;ret];;

let CANDIDATE_NOISE_READER_AUTH_ACCEPT_RETURN =
  let pc = `0xb06660` in
  let commit=SPEC_ALL(SPEC pc CANDIDATE_NOISE_READER_AUTH_COMMIT)
  and key=SPEC_ALL(SPEC pc CANDIDATE_NOISE_READER_ACCEPT_DROP_KEY)
  and ret=SPEC_ALL(SPEC pc CANDIDATE_NOISE_READER_SHARED_DROP_RETURN) in
  let guard,ens=dest_imp(concl commit) in
  let h,a=strip_comb ens in
  let s,before=dest_abs(el 1 a) and _,after=dest_abs(el 2 a) in
  let pre=mk_conj(before,vsubst[s,`s:armstate`] `read (memory :> bytes64(word_add sp (word 568))) s = lr`) in
  let more = vsubst[s,`s:armstate`] `read PC s = lr /\ read SP s = word_add sp (word 656) /\
    read (memory :> bytes256(word_add sp (word 496))) s = word 0 /\
    read (memory :> bytes256(word_add sp (word 160))) s = word 0 /\ read (memory :> bytes256(word_add sp (word 192))) s = word 0` in
  let post=mk_conj(list_mk_conj(tl(conjuncts after)),more) in
  let frame= `MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,,
               MAYCHANGE [memory :> bytes(sp,560);memory :> bytes(state,64);memory :> bytes(out,33)] ,, MAYCHANGE [events]` in
  let geom=mk_conj(guard,`ALLPAIRS nonoverlapping [(sp:int64,656)] [(word 0xb06660:int64,2136);(out,33);(state,64)]`) in
  noise_reader_exit_compose (mk_imp(geom,list_mk_comb(h,[hd a;mk_abs(s,pre);mk_abs(s,post);frame]))) [commit;key;ret];;
