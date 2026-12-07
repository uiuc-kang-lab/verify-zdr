(* Full linked write_u32 call and successful return, including Vec::write_all
   and musl memcpy. The five public headers all have this one-byte encoding. *)
let nsm_complete_compact_header major count octet =
 let cimg = nsm_writer_code_image `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC
 and wimg = nsm_writer_code_image `nsm_write_all_mc:byte list` NSM_WRITE_ALL_EXEC in
 let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
            MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
 let addr = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC] in
 let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE (addr@[ALLPAIRS;ALL;wimg;cimg]@abi) th) in
 let args = [mk_small_numeral major,`kind:num`;mk_small_numeral count,`count:num`;
             mk_small_numeral octet,`octet:num`] in
 let append = normalize(SPECL [`pc+3064`;`ms:int64`;`vec:int64`;`buf:int64`;`word_add ms (word 64):int64`;
                      `word_add ms (word 120):int64`;`1`;`used:num`;`cap:num`;`initial:num`;mk_small_numeral octet;
                      `word(pc+80):int64`] CANDIDATE_CBOR_WRITE_IN_CAPACITY) in
 prove (vsubst args
  `!pc ms vec buf out used cap initial lr.
    used+1<=cap /\ cap<2 EXP 63 /\ val buf+cap<2 EXP 64 /\ val ms+128<2 EXP 64 /\ aligned 16 ms /\
    nonoverlapping (ms,128) (buf,cap) /\ nonoverlapping (ms,128) (vec,24) /\ nonoverlapping (ms,128) (out,8) /\
    nonoverlapping (vec,24) (buf,cap) /\ nonoverlapping (out,8) (buf,cap) /\ nonoverlapping (out,8) (vec,24) /\
    ALLPAIRS nonoverlapping [(ms,128);(vec,24);(buf,cap);(out,8)]
      [(word pc,296);(word(pc+3064),148);(word(pc+343640),188)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_wire_u32_mc /\
         aligned_bytes_loaded s (word(pc+3064)) nsm_write_all_mc /\ aligned_bytes_loaded s (word(pc+343640)) candidate_memcpy_mc /\
         read PC s = word pc /\ read SP s = word_add ms (word 128) /\ read X30 s = lr /\ read X0 s = out /\
         read X1 s = vec /\ read X2 s = word kind /\ read X3 s = word count /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\ read (memory :> bytes(buf,used)) s = initial)
    (\s. read PC s = lr /\ read SP s = word_add ms (word 128) /\ read (memory :> bytes64 out) s = word_not(word 0) /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word(used+1) /\
         read (memory :> bytes(buf,used+1)) s = initial+2 EXP(8*used)*octet)
    (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,128);memory :> bytes(out,8);memory :> bytes(word_add vec (word 16),8);
                memory :> bytes(word_add buf (word used),1)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC([ALLPAIRS;ALL;wimg;cimg]@abi) THEN STRIP_TAC THEN
   ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
   MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c) [`X19`;`X29`] THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_WIRE_U32_EXEC (1--20) THEN
   SUBGOAL_THEN (vsubst args `read (memory :> bytes(word_add ms (word 120),1)) s20 = octet`) ASSUME_TAC THENL
    [REWRITE_TAC[READ_MEMORY_BYTES_BYTES8] THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV);ALL_TAC] THEN
   MP_TAC append THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NSM_WIRE_U32_EXEC "s21" THEN
   TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ARM_STEPS_TAC NSM_WIRE_U32_EXEC (22--30) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let CANDIDATE_NSM_ATTESTATION_HEADER_COMMITTED = nsm_complete_compact_header 3 11 0x6b;;
let CANDIDATE_NSM_THREE_FIELDS_COMMITTED = nsm_complete_compact_header 5 3 0xa3;;
let CANDIDATE_NSM_USER_DATA_NAME_HEADER_COMMITTED = nsm_complete_compact_header 3 9 0x69;;
let CANDIDATE_NSM_NONCE_NAME_HEADER_COMMITTED = nsm_complete_compact_header 3 5 0x65;;
let CANDIDATE_NSM_PUBLIC_KEY_NAME_HEADER_COMMITTED = nsm_complete_compact_header 3 10 0x6a;;
