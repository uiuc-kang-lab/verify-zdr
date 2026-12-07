(* The ordinary-store loop and its tail use only stock ARM instructions.
   The decode rule starts at memset+232, after the DC capability dispatch. *)
needs "arm/proofs/base.ml";;
let large_zero_simd_mc = define_word_list "large_zero_simd_mc"
  (term_of_bytes(Bytes.sub (load_file(Sys.getenv "ZDR_LARGE_MEMSET_BIN")) 232 28));;
let LARGE_ZERO_SIMD_EXEC = ARM_MK_EXEC_RULE large_zero_simd_mc;;

let CANDIDATE_LARGE_ZERO_SIMD_ITERATION = prove
 (`!pc p count.
    nonoverlapping (word pc,28) (word_add p (word 32),64)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) large_zero_simd_mc /\ read PC s=word pc /\
           read X3 s=p /\ read X2 s=count /\ read Q0 s=word 0)
      (\s. read PC s=(if 64<val(count:int64) then word pc else word(pc+16)) /\
           read X3 s=word_add p (word 64) /\ read X2 s=word_sub count (word 64) /\
           read (memory :> bytes128(word_add p (word 32))) s=word 0 /\
           read (memory :> bytes128(word_add p (word 48))) s=word 0 /\
           read (memory :> bytes128(word_add p (word 64))) s=word 0 /\
           read (memory :> bytes128(word_add p (word 80))) s=word 0)
      (MAYCHANGE [PC;X2;X3] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add p (word 32),64)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_TAC THEN
   ARM_SIM_TAC LARGE_ZERO_SIMD_EXEC (1--4) THEN
   REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64] THEN
   CONV_TAC NUM_REDUCE_CONV THEN
   REWRITE_TAC[ARITH_RULE `64 <= n /\ ~(n=64) <=> 64<n`]);;

let large_zero_tail_mc = define_word_list "large_zero_tail_mc"
  (term_of_bytes(Bytes.sub (load_file(Sys.getenv "ZDR_LARGE_MEMSET_BIN")) 248 12));;
let LARGE_ZERO_TAIL_EXEC = ARM_MK_EXEC_RULE large_zero_tail_mc;;

let CANDIDATE_LARGE_ZERO_TAIL = prove
 (`!pc dst tail lr.
    nonoverlapping (word pc,12) (tail,64)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) large_zero_tail_mc /\ read PC s=word pc /\
           read X0 s=dst /\ read X4 s=word_add tail (word 64) /\ read Q0 s=word 0 /\ read X30 s=lr)
      (\s. read PC s=lr /\ read X0 s=dst /\
           read (memory :> bytes128 tail) s=word 0 /\
           read (memory :> bytes128(word_add tail (word 16))) s=word 0 /\
           read (memory :> bytes128(word_add tail (word 32))) s=word 0 /\
           read (memory :> bytes128(word_add tail (word 48))) s=word 0)
      (MAYCHANGE [PC] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(tail,64)])`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN ARM_SIM_TAC LARGE_ZERO_TAIL_EXEC (1--3));;
