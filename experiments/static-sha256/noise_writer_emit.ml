(* At the transcript hash return the writer emits the ephemeral public key
   and authentication tag, installs the next symmetric state and returns true. *)
let NOISE_WRITER_RECORD_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_writer_record_mc" 596 28;;
let NOISE_WRITER_COMMIT_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_writer_commit_mc" 624 272;;
let NOISE_WRITER_RETURN_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_writer_return_mc" 896 432;;

let noise_writer_split256 th =
  STRIP_ASSUME_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV 1 THENC NUM_REDUCE_CONV) th);;

let CANDIDATE_NOISE_WRITER_RECORD = prove
 (`!pc sp dst pub tag ck. aligned 16 sp /\
    ALLPAIRS nonoverlapping [(dst,48);(word_add sp (word 160),32)] [(word pc,1364)] /\
    nonoverlapping (dst,48) (sp,400)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s = word(pc+596) /\
          read SP s = sp /\ read X29 s = word_add sp (word 304) /\ read X20 s = dst /\
          read (memory :> bytes256 sp) s = pub /\ read (memory :> bytes128(word_add sp (word 224))) s = tag /\
          read (memory :> bytes256(word_add sp (word 96))) s = ck)
     (\s. read PC s = word(pc+624) /\ read X0 s = word 1 /\
          read (memory :> bytes256 dst) s = pub /\ read (memory :> bytes128(word_add dst (word 32))) s = tag /\
          read (memory :> bytes256(word_add sp (word 160))) s = ck)
     (MAYCHANGE [PC;X0] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(dst,48);memory :> bytes(word_add sp (word 160),32)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`pub:int256` then noise_writer_split256 th else failwith "public key") THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`ck:int256` then noise_writer_split256 th else failwith "chaining key") THEN
  ARM_STEPS_TAC NOISE_WRITER_RECORD_EXEC (1--7) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC (READ_MEMORY_SPLIT_CONV 1) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_NOISE_WRITER_COMMIT = prove
 (`!pc sp state ck h. aligned 16 sp /\ nonoverlapping (state,64) (word pc,1364) /\ nonoverlapping (state,64) (sp,400)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s = word(pc+624) /\
          read X19 s = state /\ read X29 s = word_add sp (word 304) /\
          read (memory :> bytes256(word_add sp (word 160))) s = ck /\
          read (memory :> bytes256(word_add sp (word 192))) s = h)
     (\s. read PC s = word(pc+896) /\ read (memory :> bytes256 state) s = ck /\
          read (memory :> bytes256(word_add state (word 32))) s = h)
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(state,64)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun data -> FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=data then noise_writer_split256 th else failwith "state words")) [`ck:int256`;`h:int256`] THEN
  ARM_STEPS_TAC NOISE_WRITER_COMMIT_EXEC (1--68) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC (READ_MEMORY_SPLIT_CONV 1) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_NOISE_WRITER_RETURN = prove
 (`!pc sp lr. aligned 16 sp /\ nonoverlapping (sp,400) (word pc,1364)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s = word(pc+896) /\
          read SP s = sp /\ read X29 s = word_add sp (word 304) /\ read (memory :> bytes64(word_add sp (word 312))) s = lr)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 400) /\
          read (memory :> bytes256(word_add sp (word 256))) s = word 0 /\
          read (memory :> bytes512(word_add sp (word 32))) s = word 0)
     (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X28;X29;X30] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 32),64);memory :> bytes(word_add sp (word 256),32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC NOISE_WRITER_RETURN_EXEC (1--105) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC (READ_MEMORY_SPLIT_CONV 5);CONV_TAC (READ_MEMORY_SPLIT_CONV 6)] THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_NOISE_WRITER_EMIT_RETURN = prove
 (`!pc sp state dst pub tag ck h lr. aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,400);(state,64);(dst,48)] [(word pc,1364)] /\
    ALLPAIRS nonoverlapping [(sp,400)] [(state,64);(dst,48)] /\ nonoverlapping (state,64) (dst,48)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s = word(pc+596) /\
          read SP s = sp /\ read X29 s = word_add sp (word 304) /\ read X19 s = state /\ read X20 s = dst /\
          read (memory :> bytes64(word_add sp (word 312))) s = lr /\
          read (memory :> bytes256 sp) s = pub /\ read (memory :> bytes128(word_add sp (word 224))) s = tag /\
          read (memory :> bytes256(word_add sp (word 96))) s = ck /\
          read (memory :> bytes256(word_add sp (word 192))) s = h)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 400) /\ read X0 s = word 1 /\
          read (memory :> bytes256 dst) s = pub /\ read (memory :> bytes128(word_add dst (word 32))) s = tag /\
          read (memory :> bytes256 state) s = ck /\ read (memory :> bytes256(word_add state (word 32))) s = h /\
          read (memory :> bytes256(word_add sp (word 256))) s = word 0 /\
          read (memory :> bytes512(word_add sp (word 32))) s = word 0)
     (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(dst,48);memory :> bytes(state,64);memory :> bytes(word_add sp (word 160),32);
                 memory :> bytes(word_add sp (word 32),64);memory :> bytes(word_add sp (word 256),32)])`,
  let invoke st th = MP_TAC(REWRITE_RULE[ALL;ALLPAIRS] (SPEC_ALL th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ARM_BIGSTEP_TAC NOISE_WRITER_RECORD_EXEC st THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  invoke "s1" CANDIDATE_NOISE_WRITER_RECORD THEN invoke "s2" CANDIDATE_NOISE_WRITER_COMMIT THEN
  invoke "s3" CANDIDATE_NOISE_WRITER_RETURN THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
