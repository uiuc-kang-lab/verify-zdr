(* Linked BF16-to-FP32 expansion, using the stock AArch64 instruction model. *)
needs "arm/proofs/base.ml";;

let model_embedding_mc = define_word_list "model_embedding_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_EMBED_BIN")));;
let MODEL_EMBED_EXEC = ARM_MK_EXEC_RULE model_embedding_mc;;

let model_bf16_bits = new_definition
 `model_bf16_bits (lo:byte) (hi:byte) :int32 =
    word_or (word_shl (word_zx lo) 16) (word_shl (word_zx hi) 24)`;;

let CANDIDATE_BF16_EMBED_LANE = prove
 (`!pc i row out lo hi.
     i < 1024 /\ nonoverlapping (word pc,568) (out,4)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) model_embedding_mc /\
            read PC s = word(pc+272) /\ read X0 s = word(2*i) /\
            read X1 s = word 2048 /\ read X10 s = word 2048 /\
            read X9 s = row /\ read X2 s = out /\
            read (memory :> bytes8(word_add row (word(2*i)))) s = lo /\
            read (memory :> bytes8(word_add row (word(2*i+1)))) s = hi)
       (\s. read PC s = word(pc+324) /\ read X0 s = word(2*(i+1)) /\
            read X2 s = word_add out (word 4) /\
            (read ZF s <=> i+1 = 1024) /\
            read (memory :> bytes32 out) s = model_bf16_bits lo hi)
       (MAYCHANGE [PC;X0;X2;X8;X11] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(out,4)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  VAL_INT64_TAC `2*i:num` THEN VAL_INT64_TAC `2*i+1:num` THEN
  VAL_INT64_TAC `2*i+2:num` THEN
  SUBGOAL_THEN `~(2048 <= 2*i) /\ ~(2048 <= 2*i+1) /\
                (2048 = 2*i+2 <=> i+1=1024)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(2048 <= val(word_add (word(2*i):int64) (word 1)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM WORD_ADD];ALL_TAC] THEN
  ARM_SIM_TAC MODEL_EMBED_EXEC (1--13) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;GSYM WORD_ADD_ASSOC;VAL_WORD_SUB_EQ_0;VAL_WORD_0;
    VAL_WORD;DIMINDEX_64;model_bf16_bits] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
   [AP_TERM_TAC THEN ARITH_TAC; ARITH_TAC; CONV_TAC WORD_BLAST]);;
