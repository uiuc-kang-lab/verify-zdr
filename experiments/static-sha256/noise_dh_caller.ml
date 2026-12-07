let noise_dh_mask = new_definition
 `noise_dh_mask = word 0x80402010080402018040201008040201:int128`;;

(* Concrete call arguments, returned option tags, and both 128-bit loads
   preceding the SIMD all-zero test in the two linked Noise callers. *)

let NOISE_WRITER_DH_CALLER_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_write_dh_caller_mc" 92 48;;
let CANDIDATE_WRITER_DH_CALL = prove
 (`!pc sp adapter private peer. pc=0xb06eb8 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s=word(pc+92) /\
         read SP s=sp /\ read X29 s=word_add sp (word 304) /\ read X21 s=adapter /\ read X22 s=peer /\ read X23 s=private)
    (\s. read PC s=word 0xb0ea80 /\ read X30 s=word(pc+112) /\ read X8 s=word_add sp (word 160) /\
         C_ARGUMENTS [adapter;private;peer] s)
    (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun phys -> REWRITE_TAC[C_ARGUMENTS] THEN
    ARM_SIM_TAC NOISE_WRITER_DH_CALLER_EXEC (1--5) THEN REWRITE_TAC[phys] THEN
    CONV_TAC NUM_REDUCE_CONV));;
let CANDIDATE_WRITER_DH_TAG = prove
 (`!pc sp some. ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s=word(pc+112) /\
         read X29 s=word_add sp (word 304) /\
         read (memory :> bytes8(word_add sp (word 160))) s=(if some then word 1 else word 0))
    (\s. read PC s=(if some then word(pc+120) else word(pc+1028)))
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `some:bool` THEN ASM_REWRITE_TAC[] THEN
  ARM_SIM_TAC NOISE_WRITER_DH_CALLER_EXEC (1--2));;
let CANDIDATE_WRITER_DH_PAYLOAD = prove
 (`!pc sp lo hi. pc=0xb06eb8 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s=word(pc+120) /\
         read X29 s=word_add sp (word 304) /\
         read (memory :> bytes128(word_add sp (word 161))) s=lo /\
         read (memory :> bytes128(word_add sp (word 177))) s=hi /\
         read (memory :> bytes128(word 0x2006f0)) s=noise_dh_mask)
    (\s. read PC s=word(pc+140) /\ read Q0 s=lo /\ read Q1 s=hi /\ read Q4 s=noise_dh_mask)
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [Q0;Q1;Q4] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun phys ->
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NOISE_WRITER_DH_CALLER_EXEC (1--4) THEN
    SUBGOAL_THEN `read X8 s4 = word 0x200000` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[phys] THEN CONV_TAC(DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV));
      DISCARD_ASSUMPTIONS_TAC (fun th -> let c=concl th in is_eq c && lhs c = `read X8 s4` && vfree_in `pc:num` c) THEN
      ARM_STEPS_TAC NOISE_WRITER_DH_CALLER_EXEC [5] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]));;

let NOISE_READER_DH_CALLER_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_read_dh_caller_mc" 96 48;;
let CANDIDATE_READER_DH_CALL = prove
 (`!pc sp adapter private. pc=0xb06660 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word(pc+96) /\
         read SP s=sp /\ read X29 s=word_add sp (word 560) /\ read X22 s=adapter /\ read X23 s=private)
    (\s. read PC s=word 0xb0ea80 /\ read X30 s=word(pc+116) /\ read X8 s=word_add sp (word 352) /\
         C_ARGUMENTS [adapter;private;word_add sp (word 128)] s)
    (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun phys -> REWRITE_TAC[C_ARGUMENTS] THEN
    ARM_SIM_TAC NOISE_READER_DH_CALLER_EXEC (1--5) THEN REWRITE_TAC[phys] THEN
    CONV_TAC NUM_REDUCE_CONV));;
let CANDIDATE_READER_DH_TAG = prove
 (`!pc sp some. ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word(pc+116) /\
         read X29 s=word_add sp (word 560) /\
         read (memory :> bytes8(word_add sp (word 352))) s=(if some then word 1 else word 0))
    (\s. read PC s=(if some then word(pc+124) else word(pc+1140)))
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `some:bool` THEN ASM_REWRITE_TAC[] THEN
  ARM_SIM_TAC NOISE_READER_DH_CALLER_EXEC (1--2));;
let CANDIDATE_READER_DH_PAYLOAD = prove
 (`!pc sp lo hi. pc=0xb06660 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word(pc+124) /\
         read X29 s=word_add sp (word 560) /\
         read (memory :> bytes128(word_add sp (word 353))) s=lo /\
         read (memory :> bytes128(word_add sp (word 369))) s=hi /\
         read (memory :> bytes128(word 0x2006f0)) s=noise_dh_mask)
    (\s. read PC s=word(pc+144) /\ read Q0 s=lo /\ read Q1 s=hi /\ read Q4 s=noise_dh_mask)
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [Q0;Q1;Q4] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun phys ->
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NOISE_READER_DH_CALLER_EXEC (1--4) THEN
    SUBGOAL_THEN `read X8 s4 = word 0x200000` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[phys] THEN CONV_TAC(DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV));
      DISCARD_ASSUMPTIONS_TAC (fun th -> let c=concl th in is_eq c && lhs c = `read X8 s4` && vfree_in `pc:num` c) THEN
      ARM_STEPS_TAC NOISE_READER_DH_CALLER_EXEC [5] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]));;
