(* Decode only through the final black_box call. The final vectorized selection
   uses additional opcodes beyond these ladder cutpoints. *)
let _,candidate_dalek_ladder_mc,CANDIDATE_DALEK_LADDER_EXEC =
  let n = CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_dalek_mul_mc) in
  mk_sublist_of_mc "candidate_dalek_ladder_mc" candidate_dalek_mul_mc (`0`,`580`) n;;
let DALEK_LADDER_LOADED = REWRITE_RULE[ADD_CLAUSES]
  (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_dalek_mul_mc candidate_dalek_ladder_mc 0);;

let candidate_dalek_black_box_mc = define_word_list "candidate_dalek_black_box_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_DALEK_BLACK_BOX_BIN")));;
let CANDIDATE_DALEK_BLACK_BOX_EXEC = ARM_MK_EXEC_RULE candidate_dalek_black_box_mc;;
let candidate_dalek_nth_mc = define_word_list "candidate_dalek_nth_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_DALEK_NTH_BIN")));;
let CANDIDATE_DALEK_NTH_EXEC = ARM_MK_EXEC_RULE candidate_dalek_nth_mc;;

let CANDIDATE_DALEK_CHOICE_ID = prove
 (`!pc sp lr (choice:byte).
    aligned 16 sp /\ nonoverlapping (sp,16) (word pc,20)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_black_box_mc /\ read PC s = word pc /\
           read SP s = word_add sp (word 16) /\ read X30 s = lr /\ read X0 s = word_zx choice)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 16) /\ read X0 s = word_zx choice)
      (MAYCHANGE [PC;SP;X0] ,, MAYCHANGE [memory :> bytes(sp,16)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_DALEK_BLACK_BOX_EXEC (1--5) THEN
  CONV_TAC WORD_BLAST);;

(* Each Montgomery projective point comprises two five-limb field elements. *)
let dalek_ladder_point = new_definition
 `dalek_ladder_point (sp:int64) off (p:num->int64) s <=>
    !i. i < 10 ==> read (memory :> bytes64(word_add sp (word(off+8*i)))) s = p i`;;

let CANDIDATE_DALEK_LADDER_SWAP = prove
 (`!pc sp (swap:bool) p q.
    aligned 16 sp /\ nonoverlapping (sp,352) (word pc,716)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+260) /\
           read SP s = sp /\ read X21 s = word 0 /\ read X0 s = word(bitval swap) /\
           dalek_ladder_point sp 48 p s /\ dalek_ladder_point sp 128 q s)
      (\s. read PC s = word_sub (word pc) (word 1756) /\ read X30 s = word(pc+520) /\
           read SP s = sp /\ C_ARGUMENTS [word_add sp (word 48);word_add sp (word 128);word_add sp (word 8)] s /\
           dalek_ladder_point sp 48 (if swap then q else p) s /\
           dalek_ladder_point sp 128 (if swap then p else q) s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                  X19;X24;X25;X26;X27;X28;X30] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 48),160)] ,, MAYCHANGE [events])`,
  let target = prove(`!pc. word(pc+18446744073709549860):int64 = word_sub (word pc) (word 1756)`,
    GEN_TAC THEN REWRITE_TAC[WORD_ADD;GSYM(WORD_REDUCE_CONV `word_neg(word 1756:int64)`)] THEN CONV_TAC WORD_RULE) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[dalek_ladder_point;C_ARGUMENTS] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP DALEK_LADDER_LOADED) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (1--65) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[target] THEN BOOL_CASES_TAC `swap:bool` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;
