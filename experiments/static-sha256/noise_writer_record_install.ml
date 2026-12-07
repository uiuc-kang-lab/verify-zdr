(* The first HKDF output is copied to the future chaining-key slot. The
   temporary wipes and copy start at +96 and end before the return spill. *)
let CANDIDATE_NOISE_WRITER_RECORD_KEY_COPY =
  writer_after_hkdf_proof (fun (statement,tac)->
    let vs,body=strip_forall statement in let guard,e=dest_imp body in
    let h,a=strip_comb e in
    let extra at pred=let s,p=dest_abs pred in let address n=mk_icomb(mk_icomb(`word_add:int64->int64->int64`,`sp:int64`),
      mk_comb(`word:num->int64`,mk_small_numeral n)) in
      let pair=vsubst[s,`s:armstate`;address at,`a:int64`;address(at+16),`b:int64`]
        `read(memory :> bytes128 a) s=firstlo /\ read(memory :> bytes128 b) s=firsthi` in
      mk_abs(s,mk_conj(p,pair)) in
    let frame=subst[`(word_add sp (word 96):int64,160)`,`(sp:int64,400)`] (el 3 a) in
    prove(list_mk_forall(vs@[`firstlo:int128`;`firsthi:int128`],mk_imp(guard,
      list_mk_comb(h,[hd a;extra 256(el 1 a);extra 96(el 2 a);frame]))),tac));;

(* Stop immediately after the setter returns. X22, X23 and X25 supply the
   receiver and method table for the subsequent encrypt and retire calls. *)
let CANDIDATE_NOISE_WRITER_RECORD_CIPHER_INSTALL = prove
 (`!pc sp receiver cipher lo hi.
   aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,400);(cipher,32)]
    [(word pc,1364);(word 0xb41e90,12);(receiver,56);(word 0xbae518,8)] /\
   nonoverlapping (sp,400)(cipher,32) ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\
         aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
         read PC s=word(pc+460) /\ read SP s=sp /\ read X29 s=word_add sp (word 304) /\
         read X21 s=receiver /\ read X1 s=word_add sp (word 256) /\
         read(memory :> bytes64(word_add receiver (word 40))) s=cipher /\
         read(memory :> bytes64(word_add receiver (word 48))) s=word 0xbae4f8 /\
         read(memory :> bytes64(word 0xbae518)) s=word 0xb41e90 /\
         read(memory :> bytes128(word_add sp (word 128))) s=lo /\
         read(memory :> bytes128(word_add sp (word 144))) s=hi)
    (\s. read PC s=word(pc+488) /\ read SP s=sp /\ read X22 s=cipher /\
         read X23 s=word 0xbae4f8 /\ read X25 s=word 0xb41e90 /\
         read(memory :> bytes128 cipher) s=lo /\ read(memory :> bytes128(word_add cipher (word 16))) s=hi)
    (MAYCHANGE [PC;X0;X1;X22;X23;X25;X30] ,, MAYCHANGE [Q0;Q1] ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 224),64);memory :> bytes(cipher,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CIPHER_WRITE_KEY_EXEC (1--7) THEN
  MP_TAC(SPECL[`0xb41e90`;`cipher:int64`;`word_add sp (word 256):int64`;`lo:int128`;`hi:int128`;
       `word(pc+488):int64`] CANDIDATE_NOISE_CIPHER_SET) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN REWRITE_TAC[NATIVE_CIPHER_SET_IMAGE] THEN
  ARM_BIGSTEP_TAC CIPHER_WRITE_KEY_EXEC "s8" THEN TRY(ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
