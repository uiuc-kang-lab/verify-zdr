(* A finite byte view can be carried across a frame by the ordinary bytes
   memory component. The function on the right supplies the same local indices. *)
let chacha20_cached_encoding = new_definition
 `chacha20_cached_encoding (p:int64) n (f:num->byte) = read (bytes(p,n)) (\a:int64. f(val(word_sub a p)))`;;
let CHACHA20_CACHED_BYTE_IMAGE = prove
 (`!p n f s. n<64 ==> (chacha20_stream_bytes p n f s <=>
       read (memory :> bytes(p,n)) s = chacha20_cached_encoding p n f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[chacha20_cached_encoding;chacha20_stream_bytes;READ_COMPONENT_COMPOSE;
    BYTES8_ELEMENT;READ_ELEMENT;READ_BYTES_EQ;WORD_RULE `word_sub (word_add p i) p:int64=i`;VAL_WORD;DIMINDEX_64] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<n /\ n<64 ==> i<2 EXP 64`]);;

let CHACHA20_CACHED_CURSOR_RESULT = prove
 (`!(c:byte) (w:int64).
    (word_zx(word_zx(word_zx (word_add (word_zx(word_zx c:int64):int32) (word_zx w:int32)):int64):int32):byte) =
    word_add c (word_zx w)`,REPEAT GEN_TAC THEN SIMP_TAC[WORD_ZX_ZX;WORD_ZX_ADD;DIMINDEX_8;DIMINDEX_32;DIMINDEX_64;ARITH] THEN BINOP_TAC THEN CONV_TAC WORD_BLAST);;

let CANDIDATE_CHACHA20_STREAM_WITHIN_CACHE = prove
 (`!n pc sp core dst cache c ctr lr plain key.
    n<64 /\ 0<val(c:byte) /\ val c+n<64 /\
    cache=word_add (word_add core (word_zx c)) (word 64) /\ aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,96)] [(word pc,908);(core,129);(dst,n);(cache,n)] /\
    nonoverlapping (word pc,908) (word_add core (word 128),1) /\
    ALLPAIRS nonoverlapping [(dst,n)] [(word pc,908);(core,129);(cache,n)] ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) stream_tail_apply_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word n /\ read X30 s=lr /\
          read (memory :> bytes32(word_add core (word 48))) s=ctr /\ read (memory :> bytes8(word_add core (word 128))) s=c /\
          chacha20_stream_bytes dst n plain s /\ chacha20_stream_bytes cache n key s)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 96) /\
          read (memory :> bytes8(word_add core (word 128))) s=word(val c+n) /\
          chacha20_stream_bytes dst n (\i. word_xor (plain i) (key i)) s)
     (MAYCHANGE [PC;SP;X8;X9;X10;X11;X12;X13;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(dst,n);memory :> bytes(word_add core (word 128),1)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `n < val(word_sub (word 64) (word_zx(c:byte)):int64) /\ val(word n:int64)=n /\ val c<64` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES;VAL_WORD;VAL_WORD_ZX_GEN;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<64 ==> n<2 EXP 64`;ARITH_RULE `c+n<64 ==> c<2 EXP 64`;
      ARITH_RULE `c+n<64 ==> c<=64`] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  UNDISCH_THEN `cache = word_add (word_add core (word_zx (c:byte))) (word 64):int64` (fun address ->
  ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`core:int64`;`dst:int64`;`word n:int64`;`c:byte`;`ctr:int32`;`lr:int64`]
    CANDIDATE_CHACHA20_STREAM_CACHE_ENTRY) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC STREAM_TAIL_APPLY_EXEC "s1" THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`core:int64`;`dst:int64`;`cache:int64`;`word_zx(c:byte):int64`;`plain:num->byte`;`key:num->byte`]
    (MATCH_MP (SPEC `n:num` CANDIDATE_CHACHA20_CACHED_TO_CURSOR) (ASSUME `n<64`))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST [ACCEPT_TAC address;FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE;SOME_FLAGS] THEN ARM_BIGSTEP_TAC STREAM_TAIL_APPLY_EXEC "s2" THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC (3--10) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[CHACHA20_CACHED_CURSOR_RESULT;WORD_ADD;WORD_VAL] THEN
  SIMP_TAC[WORD_ZX_WORD_SIMPLE;DIMINDEX_8;DIMINDEX_64;ARITH]));;
