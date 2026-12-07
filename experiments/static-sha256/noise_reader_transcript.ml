(* The first HKDF result is kept in 29 register-sized spills and three
   callee-saved registers while the cipher and transcript hash use their frames. *)
let noise_reader_saved_ck = new_definition
 `noise_reader_saved_ck (ck:256 word) sp s <=>
   (!i. i < 29 ==> read (memory :> bytes32(word_add sp (word(124-4*i)))) s = word_zx(word_subword ck (8*i,8):byte)) /\
   read X26 s = word_zx(word_subword ck (232,8):byte) /\
   read X24 s = word_zx(word_subword ck (240,8):byte) /\
   read X27 s = word_zx(word_subword ck (248,8):byte)`;;

let NOISE_READER_RESTORE_CK_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_restore_ck_mc" 1204 192;;
let NOISE_READER_CLEAR_STATE_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_clear_state_mc" 1396 256;;

let CANDIDATE_NOISE_READER_RESTORE_CK = prove
 (`!pc sp ck. aligned 16 sp /\ nonoverlapping (sp,560) (word pc,2136)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word(pc+1204) /\
           read SP s = sp /\ read X29 s = word_add sp (word 560) /\ noise_reader_saved_ck ck sp s)
      (\s. read PC s = word(pc+1396) /\ read X8 s = word 1 /\ read (memory :> bytes256(word_add sp (word 352))) s = ck)
      (MAYCHANGE [PC;X8;X9;X10] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 352),32)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_reader_saved_ck] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) then
    MAP_EVERY (fun i -> ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral i) th))) (0--28) else failwith "saved bytes") THEN
  ARM_STEPS_TAC NOISE_READER_RESTORE_CK_EXEC (1--48) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let CANDIDATE_NOISE_READER_CLEAR_OLD_STATE = prove
 (`!pc state. nonoverlapping (state,64) (word pc,2136)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word(pc+1396) /\ read X20 s = state)
      (\s. read PC s = word(pc+1652) /\ read(memory :> bytes512 state) s = word 0)
      (MAYCHANGE [PC] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(state,64)])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC NOISE_READER_CLEAR_STATE_EXEC (1--64) THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 6) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;
(* Once the native transcript hash returns, the caller reconstructs the first
   HKDF output, erases its old state, commits both 32-byte values, and returns
   the peer public key from the received packet. *)
let NOISE_READER_WORD256 = GEN_ALL(READ_MEMORY_SPLIT_CONV 1
  `read (memory :> bytes256 p) s = (x:256 word)`);;

let CANDIDATE_NOISE_READER_COMMIT_TRANSCRIPT =
  let pc=`0xb06660` in
  let half x n=mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,x),mk_pair(mk_small_numeral n,`128`)) in
  let halves x a b=[half x 0,a;half x 128,b] in
  let ret=INST (halves `ck:256 word` `ck0:int128` `ck1:int128` @ halves `digest:256 word` `h0:int128` `h1:int128` @
                halves `peer:256 word` `p0:int128` `p1:int128`) (SPEC_ALL CANDIDATE_NOISE_READER_AUTH_ACCEPT_RETURN) in
  let restore=SPEC_ALL(SPEC pc CANDIDATE_NOISE_READER_RESTORE_CK)
  and clear=SPEC_ALL(SPEC pc CANDIDATE_NOISE_READER_CLEAR_OLD_STATE) in
  let g=`aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,656)] [(out,33);(state,64);(word 0xb06660,2136)] /\
       ALLPAIRS nonoverlapping [(out,33);(state,64)] [(word 0xb06660,2136)] /\ nonoverlapping (state,64) (out,33)
       ==> ensures arm
        (\s. aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc /\ read PC s=word(0xb06660+1204) /\
             read SP s=sp /\ read X29 s=word_add sp (word 560) /\ read X20 s=state /\ read X19 s=out /\
             noise_reader_saved_ck ck sp s /\ read (memory :> bytes64(word_add sp (word 568))) s=lr /\
             read (memory :> bytes256(word_add sp (word 384))) s=digest /\ read(memory :> bytes256(word_add sp (word 128))) s=peer)
        (\s. read PC s=lr /\ read SP s=word_add sp (word 656) /\ read (memory :> bytes8 out) s=word 1 /\
             read (memory :> bytes256 state) s=ck /\ read (memory :> bytes256(word_add state (word 32))) s=digest /\
             read (memory :> bytes256(word_add out (word 1))) s=peer /\
             read (memory :> bytes256(word_add sp (word 496))) s=word 0 /\
             read (memory :> bytes256(word_add sp (word 160))) s=word 0 /\ read (memory :> bytes256(word_add sp (word 192))) s=word 0)
        (MAYCHANGE [PC;SP;X8;X9;X10;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,,
         MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,560);memory :> bytes(out,33);memory :> bytes(state,64)])` in
  let split=REWRITE_CONV[NOISE_READER_WORD256;WORD_SUBWORD_0] in
  let proof=noise_reader_exit_compose (rhs(concl(split g)))
    (map (CONV_RULE split) [restore;clear;ret]) in
  GEN_ALL(EQ_MP(SYM(split g)) (SPEC_ALL proof));;
