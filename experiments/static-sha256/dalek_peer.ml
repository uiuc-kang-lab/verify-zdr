(* Peer-coordinate decoding at entry to the linked Dalek Montgomery multiply.
   The ladder consumes the five radix-2^51 limbs starting at frame offset 8. *)
let candidate_dalek_mul_mc = define_word_list "candidate_dalek_mul_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_DALEK_MUL_BIN")));;
let _,candidate_dalek_peer_mc,CANDIDATE_DALEK_PEER_EXEC =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:(byte list)->num` candidate_dalek_mul_mc) in
  mk_sublist_of_mc "candidate_dalek_peer_mc" candidate_dalek_mul_mc
    (`0`,`140`) size;;
let DALEK_PEER_LOADED = REWRITE_RULE[ADD_CLAUSES]
  (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_dalek_mul_mc candidate_dalek_peer_mc 0);;

let DALEK_PEER_LOAD = prove
 (`!peer (raw:int256) i s.
    i + 8 <= 32 /\ read (memory :> bytes(peer,32)) s = val raw
    ==> read (memory :> bytes64(word_add peer (word i))) s =
        (word_subword raw (8*i,64):int64)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_SUBWORD;DIMINDEX_64;ARITH_RULE `MIN 64 64 = 64`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ARITH_RULE `2 EXP 64 = 2 EXP (8*8)`] THEN
  REWRITE_TAC[READ_BYTES_DIV;READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i+8 <= 32 ==> MIN (32-i) 8 = 8`] THEN
  REWRITE_TAC[prove(`!n. read asword n = (word n:int64)`,REWRITE_TAC[asword;through;read]);
              VAL_WORD;DIMINDEX_64;ARITH_RULE `2 EXP 64 = 2 EXP (8*8)`;READ_BYTES_MOD_LEN]);;

let dalek_peer_limbs = new_definition
 `dalek_peer_limbs sp (raw:int256) s <=>
    !i. i < 5 ==> read (memory :> bytes64(word_add sp (word(8+8*i)))) s =
                     (word_subword raw (51*i,51):int64)`;;

let CANDIDATE_DALEK_PEER_DECODE = prove
 (`!pc sp peer (raw:int256).
    aligned 16 sp /\ nonoverlapping (sp,352) (word pc,716) /\
    nonoverlapping (sp,352) (peer,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 352) /\
           read X0 s = peer /\ read (memory :> bytes(peer,32)) s = val raw)
      (\s. read PC s = word(pc+140) /\ read SP s = sp /\ dalek_peer_limbs sp raw s)
      (MAYCHANGE [PC;SP;X0;X8;X9;X10;X11;X12;X20;X21;X22;X29] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [memory :> bytes(sp,352)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[dalek_peer_limbs] THEN
  CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun i -> MP_TAC (SPECL [`peer:int64`;`raw:int256`;mk_small_numeral i;`s0:armstate`]
      DALEK_PEER_LOAD) THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_TAC) [0;6;12;19;24] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP DALEK_PEER_LOADED) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_PEER_EXEC (1--35) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let dalek_peer_number = new_definition
 `dalek_peer_number sp s = nsum {i | i < 5}
    (\i. (2 EXP 51) EXP i * val(read (memory :> bytes64(word_add sp (word(8+8*i)))) s))`;;

let DALEK_PEER_RADIX = prove
 (`!sp (raw:int256) s. dalek_peer_limbs sp raw s
    ==> dalek_peer_number sp s = val raw MOD 2 EXP 255`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_peer_number;dalek_peer_limbs] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2 EXP 51`;`val(raw:int256)`;`5`] DIGITSUM_WORKS_GEN) THEN
  REWRITE_TAC[EXP_EXP;ARITH_RULE `51*5 = 255`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC NSUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[VAL_WORD_SUBWORD;DIMINDEX_64;ARITH_RULE `MIN 51 64 = 51`]);;

(* The raw limb integer can be noncanonical (p through p+18). Its residue is
   the X25519 field input specified by CryptoVerif's curve25519 red map. *)
let CANDIDATE_DALEK_PEER_RED = prove
 (`!pc sp peer (raw:int256).
    aligned 16 sp /\ nonoverlapping (sp,352) (word pc,716) /\
    nonoverlapping (sp,352) (peer,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 352) /\
           read X0 s = peer /\ read (memory :> bytes(peer,32)) s = val raw)
      (\s. read PC s = word(pc+140) /\ read SP s = sp /\
           dalek_peer_number sp s = val raw MOD 2 EXP 255 /\
           dalek_peer_number sp s MOD (2 EXP 255 - 19) =
           (val raw MOD 2 EXP 255) MOD (2 EXP 255 - 19))
      (MAYCHANGE [PC;SP;X0;X8;X9;X10;X11;X12;X20;X21;X22;X29] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [memory :> bytes(sp,352)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC
   `\s:armstate. read PC s = word(pc+140) /\ read SP s = sp /\ dalek_peer_limbs sp raw s` THEN
  CONJ_TAC THENL [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[DALEK_PEER_RADIX];
                  MATCH_MP_TAC CANDIDATE_DALEK_PEER_DECODE THEN ASM_REWRITE_TAC[]]);;
