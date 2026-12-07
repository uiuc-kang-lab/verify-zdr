(* The boundary's HKDF is inlined in the handshake writer. Each theorem
   ends at the linked HMAC entry and identifies its return address. *)
let candidate_write_handshake_mc = define_word_list "candidate_write_handshake_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_WRITE_HANDSHAKE_BIN")));;
(* Lift the 26 decoded instructions to the full symbol. Other paths contain
   NEON instructions outside this proof and do not need decode rules. *)
let CANDIDATE_WRITE_HKDF_EXEC =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:(byte list)->num` candidate_write_handshake_mc) in
  let _,slice,exec = mk_sublist_of_mc "candidate_write_hkdf_code"
    candidate_write_handshake_mc (`204`,`104`) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_write_handshake_mc slice 204)) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  Array.iteri (fun i -> function None -> () | Some th ->
    let code = MATCH_MP (SPECL [`s:armstate`;`pc+204`] th) loaded in
    decoded.(204+i) <- Some(GENL [`s:armstate`;`pc:num`] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL code))))) (snd exec);
  size,decoded;;

let CANDIDATE_HKDF_WRITE_EXTRACT_CALL = prove
 (`!pc sp adapter ck.
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_write_handshake_mc /\ read PC s = word(pc+204) /\
          read SP s = sp /\ read X29 s = word_add sp (word 304) /\
          read X21 s = adapter /\ read X19 s = ck)
     (\s. read PC s = word(pc+1364) /\ read X30 s = word(pc+228) /\ read SP s = sp /\
          C_ARGUMENTS [word_add sp (word 224);adapter;ck;word_add sp (word 64);word 32] s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CANDIDATE_WRITE_HKDF_EXEC (1--6));;

let CANDIDATE_HKDF_WRITE_EXPAND1_CALL = prove
 (`!pc sp adapter extracted.
    nonoverlapping (word pc,1364) (sp,400)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_write_handshake_mc /\ read PC s = word(pc+228) /\
          read SP s = sp /\ read X29 s = word_add sp (word 304) /\ read X21 s = adapter /\
          read (memory :> bytes256(word_add sp (word 224))) s = extracted)
     (\s. read PC s = word(pc+1364) /\ read X30 s = word(pc+260) /\ read SP s = sp /\
          C_ARGUMENTS [word_add sp (word 256);adapter;word_add sp (word 224);word_add sp (word 288);word 1] s /\
          read (memory :> bytes256(word_add sp (word 224))) s = extracted /\
          read (memory :> bytes8(word_add sp (word 288))) s = word 1)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [memory :> bytes8(word_add sp (word 288))] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CANDIDATE_WRITE_HKDF_EXEC (1--8));;

let CANDIDATE_HKDF_EXPAND2_BYTES = prove
 (`!a s. read (memory :> bytes(a,33)) s =
    val(read (memory :> bytes256 a) s) + 2 EXP 256 * val(read (memory :> bytes8(word_add a (word 32))) s)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ARITH_RULE `33 = 32+1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE;BYTES256_WBYTES;BYTES8_WBYTES;
              VAL_READ_WBYTES;DIMINDEX_256;DIMINDEX_8;ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;

let hkdf_write_expand2_call check = check
 (`!pc sp adapter extracted first.
    nonoverlapping (word pc,1364) (sp,400)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_write_handshake_mc /\ read PC s = word(pc+260) /\
          read SP s = sp /\ read X29 s = word_add sp (word 304) /\ read X21 s = adapter /\
          read (memory :> bytes256(word_add sp (word 224))) s = extracted /\
          read (memory :> bytes256(word_add sp (word 256))) s = first)
     (\s. read PC s = word(pc+1364) /\ read X30 s = word(pc+308) /\ read SP s = sp /\
          C_ARGUMENTS [word_add sp (word 128);adapter;word_add sp (word 224);word_add sp (word 160);word 33] s /\
          read (memory :> bytes256(word_add sp (word 224))) s = extracted /\
          read (memory :> bytes(word_add sp (word 160),33)) s = val first + 2 EXP 256 * 2)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X24;X30] ,, MAYCHANGE [Q0;Q1] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 160),33)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;CANDIDATE_HKDF_EXPAND2_BYTES;WORD_ADD_ASSOC_CONSTS] THEN
  ENSURES_INIT_TAC "s0" THEN MEMORY_SPLIT_TAC 0 THEN ARM_STEPS_TAC CANDIDATE_WRITE_HKDF_EXEC (1--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS;
                                             VAL_WORD;DIMINDEX_8;ARITH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EQ_ADD_RCANCEL;VAL_EQ] THEN CONV_TAC WORD_BLAST);;

let CANDIDATE_HKDF_WRITE_EXPAND2_CALL = hkdf_write_expand2_call prove;;

(* All three branches land at the separately bound candidate HMAC address. *)
let CANDIDATE_HKDF_WRITE_LINKED_CALLS =
  end_itlist CONJ (map (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) o SPEC `0xb06eb8`)
    [CANDIDATE_HKDF_WRITE_EXTRACT_CALL;CANDIDATE_HKDF_WRITE_EXPAND1_CALL;
     CANDIDATE_HKDF_WRITE_EXPAND2_CALL]);;
