(* The SHA-384 provider table selects SHA384_Update in this executable. *)
let client_sha384_update_mc = define_word_list "client_sha384_update_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_SHA384_UPDATE")));;
let CLIENT_SHA384_UPDATE_EXEC = ARM_MK_EXEC_RULE client_sha384_update_mc;;

let CLIENT_SHA384_UPDATE_EMPTY = prove
 (`!pc lr. ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha384_update_mc /\ read PC s = word pc /\
           read X2 s = word 0 /\ read X30 s = lr)
      (\s. read PC s = lr /\ read X0 s = word 1)
      (MAYCHANGE [PC;X0] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CLIENT_SHA384_UPDATE_EXEC (1--3));;

let SHA384_UPDATE_COUNTER_HALVES = prove
 (`!x y.
    word_add (word_add (word(x DIV 2 EXP 64)) (word(y DIV 2 EXP 64)))
      (word(bitval(2 EXP 64 <= val(word x:int64) + val(word y:int64)))):int64 =
    word((x+y) DIV 2 EXP 64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64;bitval;GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
let SHA384_UPDATE_HIGH_BITS = prove
 (`!n. n < 2 EXP 64 ==>
    word_ushr (word n:int64) 61 = word((8*n) DIV 2 EXP 64)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[word_ushr;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* The 64-byte saved-register frame begins at sp. The length field counts bits
   modulo 2^128 for every input length, including a carry from the low half. *)
let CLIENT_SHA384_UPDATE_LENGTH = prove
 (`!pc sp ctx buf n count.
    0 < n /\ n < 2 EXP 64 /\ aligned 16 sp /\ nonoverlapping (sp,64) (word pc,232) /\
    nonoverlapping (sp,64) (ctx,216) /\ nonoverlapping (ctx,216) (word pc,232)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha384_update_mc /\ read PC s = word pc /\
           read X0 s = ctx /\ read X1 s = buf /\ read X2 s = word n /\ read SP s = word_add sp (word 64) /\
           read (memory :> bytes64(word_add ctx (word 64))) s = word count /\
           read (memory :> bytes64(word_add ctx (word 72))) s = word(count DIV 2 EXP 64))
      (\s. read PC s = word(pc+60) /\ read SP s = sp /\ read X19 s = ctx /\
           read X1 s = buf /\ read X20 s = word n /\ read X21 s = word_add ctx (word 80) /\
           read (memory :> bytes64(word_add ctx (word 64))) s = word(count + 8*n) /\
           read (memory :> bytes64(word_add ctx (word 72))) s = word((count + 8*n) DIV 2 EXP 64))
      (MAYCHANGE [PC;SP;X8;X9;X10;X11;X19;X20;X21;X29] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,64); memory :> bytes(word_add ctx (word 64),16)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC(SOME_FLAGS::(!simulation_precanon_thms)) THEN
  SUBGOAL_THEN `~(val(word n:int64) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_SHA384_UPDATE_EXEC (1--15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SHA384_UPDATE_HIGH_BITS;WORD_SHL_WORD;ARITH_RULE `2 EXP 3 = 8`;SHA384_UPDATE_COUNTER_HALVES] THEN
  REWRITE_TAC[GSYM WORD_ADD]);;
