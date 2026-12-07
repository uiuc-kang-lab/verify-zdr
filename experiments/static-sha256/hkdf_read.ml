(* The boundary's HKDF is inlined in the handshake reader. Each theorem
   ends at the linked HMAC entry and identifies its return address. *)
let candidate_read_handshake_mc = define_word_list "candidate_read_handshake_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_READ_HANDSHAKE_BIN")));;
(* Lift the 25 decoded instructions to the full symbol. Other paths contain
   NEON instructions outside this proof and do not need decode rules. *)
let CANDIDATE_READ_HKDF_EXEC =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:(byte list)->num` candidate_read_handshake_mc) in
  let _,slice,exec = mk_sublist_of_mc "candidate_read_hkdf_code"
    candidate_read_handshake_mc (`208`,`100`) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_read_handshake_mc slice 208)) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  Array.iteri (fun i -> function None -> () | Some th ->
    let code = MATCH_MP (SPECL [`s:armstate`;`pc+208`] th) loaded in
    decoded.(208+i) <- Some(GENL [`s:armstate`;`pc:num`] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL code))))) (snd exec);
  size,decoded;;

let CANDIDATE_HKDF_READ_EXTRACT_CALL = prove
 (`!pc sp adapter ck.
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_read_handshake_mc /\ read PC s = word(pc+208) /\
          read SP s = sp /\ read X29 s = word_add sp (word 560) /\
          read X22 s = adapter /\ read X20 s = ck)
     (\s. read PC s = word(pc+3500) /\ read X30 s = word(pc+232) /\ read SP s = sp /\
          C_ARGUMENTS [word_add sp (word 424);adapter;ck;word_add sp (word 192);word 32] s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CANDIDATE_READ_HKDF_EXEC (1--6));;

let CANDIDATE_HKDF_READ_EXPAND1_CALL = prove
 (`!pc sp adapter extracted.
    nonoverlapping (word pc,2136) (sp,656)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_read_handshake_mc /\ read PC s = word(pc+232) /\
          read SP s = sp /\ read X29 s = word_add sp (word 560) /\ read X22 s = adapter /\
          read (memory :> bytes256(word_add sp (word 424))) s = extracted)
     (\s. read PC s = word(pc+3500) /\ read X30 s = word(pc+264) /\ read SP s = sp /\
          C_ARGUMENTS [word_add sp (word 464);adapter;word_add sp (word 424);word_add sp (word 460);word 1] s /\
          read (memory :> bytes256(word_add sp (word 424))) s = extracted /\
          read (memory :> bytes8(word_add sp (word 460))) s = word 1)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [memory :> bytes8(word_add sp (word 460))] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CANDIDATE_READ_HKDF_EXEC (1--8));;

let CANDIDATE_HKDF_READ_EXPAND2_CALL = prove
 (`!pc sp adapter extracted first.
    nonoverlapping (word pc,2136) (sp,656)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_read_handshake_mc /\ read PC s = word(pc+264) /\
          read SP s = sp /\ read X29 s = word_add sp (word 560) /\ read X22 s = adapter /\
          read (memory :> bytes256(word_add sp (word 424))) s = extracted /\
          read (memory :> bytes256(word_add sp (word 464))) s = first)
     (\s. read PC s = word(pc+3500) /\ read X30 s = word(pc+308) /\ read SP s = sp /\
          C_ARGUMENTS [word_add sp (word 384);adapter;word_add sp (word 424);word_add sp (word 496);word 33] s /\
          read (memory :> bytes256(word_add sp (word 424))) s = extracted /\
          read (memory :> bytes(word_add sp (word 496),33)) s = val first + 2 EXP 256 * 2)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [Q0;Q1] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 496),33)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;CANDIDATE_HKDF_EXPAND2_BYTES;WORD_ADD_ASSOC_CONSTS] THEN
  ENSURES_INIT_TAC "s0" THEN MEMORY_SPLIT_TAC 0 THEN ARM_STEPS_TAC CANDIDATE_READ_HKDF_EXEC (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS;
                                             VAL_WORD;DIMINDEX_8;ARITH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EQ_ADD_RCANCEL;VAL_EQ] THEN CONV_TAC WORD_BLAST);;

(* All three branches land at the separately bound candidate HMAC address. *)
let CANDIDATE_HKDF_READ_LINKED_CALLS =
  end_itlist CONJ (map (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) o SPEC `0xb06660`)
    [CANDIDATE_HKDF_READ_EXTRACT_CALL;CANDIDATE_HKDF_READ_EXPAND1_CALL;
     CANDIDATE_HKDF_READ_EXPAND2_CALL]);;
