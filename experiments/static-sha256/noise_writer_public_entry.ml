(* The writer first obtains its ephemeral public key in the bottom 32 bytes
   of its own frame. It then mixes that value with the old transcript. *)
let NOISE_WRITER_PUBLIC_ENTRY_EXEC =
  let size,steps = cipher_caller_exec cipher_write_handshake_mc "noise_writer_public_entry_mc" 0 92 in
  size,Array.map (Option.map (REWRITE_RULE[ADD_CLAUSES])) steps;;

let CANDIDATE_NOISE_WRITER_PUBLIC_ENTRY = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (SPEC `0xb06eb8` (prove
 (`!pc sp adapter state private peer dst lr. aligned 16 sp /\
     nonoverlapping (sp,400) (word pc,1364)
  ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\
          read PC s=word pc /\ read SP s=word_add sp (word 400) /\ read X30 s=lr /\
          C_ARGUMENTS [adapter;state;private;peer;dst] s)
     (\s. read PC s=word(pc+32436) /\ read X30 s=word(pc+64) /\
          read SP s=sp /\ read X29 s=word_add sp (word 304) /\ read X8 s=sp /\
          read X19 s=state /\ read X20 s=dst /\ read X21 s=adapter /\
          read X22 s=peer /\ read X23 s=private /\ C_ARGUMENTS [adapter;private] s /\
          read(memory :> bytes64(word_add sp (word 312))) s=lr)
     (MAYCHANGE [PC;SP;X1;X8;X19;X20;X21;X22;X23;X29;X30] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 304),96)] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC (1--16) THEN CONV_TAC NUM_REDUCE_CONV)));;

let CANDIDATE_NOISE_WRITER_MIX_PUBLIC_CALL = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (SPEC `0xb06eb8` (prove
 (`!pc sp adapter state. ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\
          read PC s=word(pc+64) /\ read SP s=sp /\ read X19 s=state /\ read X21 s=adapter)
     (\s. read PC s=word(pc+32164) /\ read X30 s=word(pc+92) /\
          read SP s=sp /\ read X8 s=word_add sp (word 32) /\
          C_ARGUMENTS [adapter;word_add state (word 32);word 32;sp;word 32] s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC (1--7) THEN
  CONV_TAC NUM_REDUCE_CONV)));;
