(* RFC 8439 section 2.5. The linked object stores s in the first 16
   bytes, followed by five radix-2^26 r limbs and five accumulator limbs. *)
let candidate_poly_key_mc = define_word_list "candidate_poly_key_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_POLY_KEY_BIN")));;
let CANDIDATE_POLY_KEY_EXEC = ARM_MK_EXEC_RULE candidate_poly_key_mc;;

let poly1305_r = new_definition
 `poly1305_r (raw:int128) = word_and raw (word 0x0ffffffc0ffffffc0ffffffc0fffffff)`;;

let POLY1305_LOAD32 = prove
 (`!base (raw:int128) i s.
    i + 4 <= 16 /\ read (memory :> bytes(base,16)) s = val raw
    ==> read (memory :> bytes32(word_add base (word i))) s =
        (word_subword raw (8*i,32):int32)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_SUBWORD;DIMINDEX_32;ARITH_RULE `MIN 32 32 = 32`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[bytes32;READ_COMPONENT_COMPOSE] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ARITH_RULE `2 EXP 32 = 2 EXP (8*4)`] THEN
  REWRITE_TAC[READ_BYTES_DIV;READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i+4 <= 16 ==> MIN (16-i) 4 = 4`] THEN
  REWRITE_TAC[prove(`!n. read asword n = (word n:int32)`,REWRITE_TAC[asword;through;read]);
              VAL_WORD;DIMINDEX_32;ARITH_RULE `2 EXP 32 = 2 EXP (8*4)`;READ_BYTES_MOD_LEN]);;

let CANDIDATE_POLY1305_KEY = prove
 (`!pc key obj lr raw pad. nonoverlapping (obj,56) (word pc,96)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_poly_key_mc /\ read PC s = word pc /\
           read X0 s = key /\ read X8 s = obj /\ read X30 s = lr /\
           read (memory :> bytes(key,16)) s = val(raw:int128) /\
           read (memory :> bytes128(word_add key (word 16))) s = pad)
      (\s. read PC s = lr /\ read (memory :> bytes128 obj) s = pad /\
           read (memory :> bytes32(word_add obj (word 16))) s = word_subword (poly1305_r raw) (0,26) /\
           read (memory :> bytes32(word_add obj (word 20))) s = word_subword (poly1305_r raw) (26,26) /\
           read (memory :> bytes32(word_add obj (word 24))) s = word_subword (poly1305_r raw) (52,26) /\
           read (memory :> bytes32(word_add obj (word 28))) s = word_subword (poly1305_r raw) (78,26) /\
           read (memory :> bytes32(word_add obj (word 32))) s = word_subword (poly1305_r raw) (104,26) /\
           read (memory :> bytes32(word_add obj (word 36))) s = word 0 /\
           read (memory :> bytes32(word_add obj (word 40))) s = word 0 /\
           read (memory :> bytes32(word_add obj (word 44))) s = word 0 /\
           read (memory :> bytes32(word_add obj (word 48))) s = word 0 /\
           read (memory :> bytes32(word_add obj (word 52))) s = word 0)
      (MAYCHANGE [PC;X9;X10;X11;X12;X13] ,, MAYCHANGE [Q0] ,,
       MAYCHANGE [memory :> bytes(obj,56)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun i -> MP_TAC(SPECL [`key:int64`;`raw:int128`;mk_small_numeral i;`s0:armstate`] POLY1305_LOAD32) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC) [0;3;6;9;12] THEN
  ARM_STEPS_TAC CANDIDATE_POLY_KEY_EXEC (1--24) THEN
  MEMORY_SPLIT_TAC 2 THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[poly1305_r] THEN CONV_TAC WORD_BLAST);;
