let owned_loader_mc = define_word_list "owned_loader_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_MODEL_LOADER_BIN")));;
let OWNED_LOADER_EXEC = ARM_MK_EXEC_RULE owned_loader_mc;;

let OWNED_LOADER_SHA_CALL = prove
 (`!pc lp owner n. aligned 16 lp ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) owned_loader_mc /\ read PC s=word(pc+384) /\ read SP s=lp /\
           read(memory :> bytes64(word_add lp(word 16))) s=owner /\
           read(memory :> bytes64(word_add lp(word 24))) s=word n)
      (\s. read PC s=word(pc+(2 EXP 64-15344)) /\ read X30 s=word(pc+396) /\
           C_ARGUMENTS [word_add lp(word 32);owner;word n] s)
      (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS] THEN REPEAT STRIP_TAC THEN ARM_SIM_TAC OWNED_LOADER_EXEC (1--3) THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

let OWNED_LOADER_BYTES_WORD = prove
 (`!p s. read(memory :> bytes(p,32)) s=val(read(memory :> bytes256 p) s)`,
  REWRITE_TAC[bytes256;READ_COMPONENT_COMPOSE;asword;through;read;VAL_WORD;DIMINDEX_256;
              GSYM(ARITH_RULE `8*32=256`);READ_BYTES_MOD_LEN]);;

(* The caller checks all 32 octets. Equal snapshots take every success edge,
   then the loader restores its incoming stack and returns the owned result. *)
let OWNED_LOADER_EQUAL_RETURN = prove
 (`!pc lp expected out owner len cap lr value.
    aligned 16 lp /\ nonoverlapping(lp,192)(word pc,1148) /\
    nonoverlapping(out,56)(word pc,1148) /\ nonoverlapping(out,56)(lp,192)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) owned_loader_mc /\ read PC s=word(pc+396) /\ read SP s=lp /\
          read X22 s=out /\ read X23 s=expected /\
          read(memory :> bytes256(word_add lp(word 32))) s=value /\ read(memory :> bytes256 expected) s=value /\
          read(memory :> bytes64(word_add lp(word 8))) s=cap /\
          read(memory :> bytes64(word_add lp(word 16))) s=owner /\
          read(memory :> bytes64(word_add lp(word 24))) s=len /\
          read(memory :> bytes64(word_add lp(word 136))) s=lr)
     (\s. read PC s=lr /\ read SP s=word_add lp(word 192) /\
          read(memory :> bytes64 out) s=cap /\
          read(memory :> bytes64(word_add out(word 8))) s=owner /\
          read(memory :> bytes64(word_add out(word 16))) s=len /\
          read(memory :> bytes256(word_add out(word 24))) s=value)
     (MAYCHANGE [PC;SP;X8;X9;X10;X19;X20;X21;X22;X23;X24;X29;X30] ,,
      MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(word_add lp(word 80),40);memory :> bytes(out,56)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  EVERY_ASSUM(fun th->try
    let th'=CONV_RULE(READ_MEMORY_SPLIT_CONV 5) th in
    STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) th')
   with Failure _ -> ALL_TAC) THEN
  ARM_STEPS_TAC OWNED_LOADER_EXEC (1--129) THEN
  MEMORY_SPLIT_TAC 0 THEN MEMORY_SPLIT_TAC 1 THEN
  MP_TAC(READ_MEMORY_MERGE_CONV 1 `read(memory :> bytes128(word_add lp(word 8))) s129`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC OWNED_LOADER_EXEC (130--135) THEN MEMORY_SPLIT_TAC 1 THEN
  MAP_EVERY (fun addr->MP_TAC(READ_MEMORY_MERGE_CONV 1 addr) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`read(memory :> bytes128(word_add lp(word 80))) s135`;`read(memory :> bytes128(word_add lp(word 96))) s135`] THEN
  ARM_STEPS_TAC OWNED_LOADER_EXEC (136--141) THEN MEMORY_SPLIT_TAC 1 THEN
  ARM_STEPS_TAC OWNED_LOADER_EXEC (142--146) THEN ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV (READ_MEMORY_MERGE_CONV 2 o check (fun t -> t = `read(memory :> bytes256(word_add out(word 24))) s146`))) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN CONV_TAC WORD_BLAST);;
