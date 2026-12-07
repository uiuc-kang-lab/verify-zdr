(* The linked SHA384_Update separates complete 128-byte blocks from a trailing
   partial block. Its bulk call uses a block count, its memcpy a byte count. *)
let client_sha384_update_size = CONV_RULE (RAND_CONV LENGTH_CONV)
  (AP_TERM `LENGTH:(byte list)->num` client_sha384_update_mc);;
let sha384_update_window name offset length =
  let _,mc,exec = mk_sublist_of_mc name client_sha384_update_mc
    (mk_small_numeral offset,mk_small_numeral length) client_sha384_update_size in mc,exec;;

let sha384_bulk_mc,SHA384_BULK_EXEC = sha384_update_window "sha384_bulk" 152 24;;
let CLIENT_SHA384_UPDATE_BULK_CALL = prove
 (`!pc ctx buf n. pc=0x45d3f8 /\ 128<=n /\ n<2 EXP 64 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_bulk /\ read PC s=word pc /\
        read X19 s=ctx /\ read X1 s=buf /\ read X20 s=word n)
   (\s. read PC s=word 0x45d480 /\ read X30 s=word(pc+24) /\ read X22 s=buf /\
        read X0 s=ctx /\ read X1 s=buf /\ read X2 s=word(n DIV 128))
   (MAYCHANGE [PC;X0;X2;X22;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
    STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    SUBGOAL_THEN `val(word n:int64)=n` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
    SUBGOAL_THEN `~(val(word n:int64)<128)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ARM_SIM_TAC SHA384_BULK_EXEC (1--6) THEN
    ASM_REWRITE_TAC[CONJUNCT1 h;word_ushr;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CLIENT_SHA384_UPDATE_SMALL = prove
 (`!pc n. n<128 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_bulk /\ read PC s=word pc /\ read X20 s=word n)
   (\s. read PC s=word(pc+36))
   (MAYCHANGE [PC] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int64)<128` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n<128 ==> n<2 EXP 64`];ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC SHA384_BULK_EXEC (1--2));;

let sha384_tail_mc,SHA384_TAIL_EXEC = sha384_update_window "sha384_tail" 176 16;;
let CLIENT_SHA384_UPDATE_REMAINDER = prove
 (`!pc buf n. n<2 EXP 64 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_tail /\ read PC s=word pc /\
        read X22 s=buf /\ read X20 s=word n)
   (\s. read PC s=word(pc+(if n MOD 128=0 then 32 else 16)) /\
        read X1 s=word_add buf (word(n - n MOD 128)) /\ read X20 s=word(n MOD 128))
   (MAYCHANGE [PC;X1;X8;X20] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_and (word n:int64) (word 127) = word(n MOD 128)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `127=2 EXP 7-1`;WORD_AND_MASK_WORD;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  SUBGOAL_THEN `val(word(n MOD 128):int64)=n MOD 128` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `n MOD 128<=n` ASSUME_TAC THENL [REWRITE_TAC[MOD_LE];ALL_TAC] THEN
  ARM_SIM_TAC SHA384_TAIL_EXEC (1--4) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `n MOD 128=0` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB;ARITH_RULE `0<=n`;WORD_RULE `word_sub (word_add x a) b=word_add x (word_sub a b):int64`]);;

let sha384_tail_call_mc,SHA384_TAIL_CALL_EXEC = sha384_update_window "sha384_tail_call" 192 12;;
let CLIENT_SHA384_UPDATE_TAIL_COPY = prove
 (`!pc buffer buf n. pc=0x45d420 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_tail_call /\ read PC s=word pc /\
        read X21 s=buffer /\ read X1 s=buf /\ read X20 s=word n)
   (\s. read PC s=word 0x56c2f0 /\ read X30 s=word(pc+12) /\
        read X0 s=buffer /\ read X1 s=buf /\ read X2 s=word n)
   (MAYCHANGE [PC;X0;X2;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun eq -> ARM_SIM_TAC SHA384_TAIL_CALL_EXEC (1--3) THEN
    REWRITE_TAC[eq] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let sha384_pending_mc,SHA384_PENDING_EXEC = sha384_update_window "sha384_pending" 60 20;;
let CLIENT_SHA384_UPDATE_PENDING_EMPTY = prove
 (`!pc. ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_pending /\ read PC s=word pc /\ read X8 s=word 0)
   (\s. read PC s=word(pc+92))
   (MAYCHANGE [PC] ,, MAYCHANGE [events])`,
  GEN_TAC THEN ARM_SIM_TAC SHA384_PENDING_EXEC [1]);;

let CLIENT_SHA384_UPDATE_PENDING = prove
 (`!pc u n. 0<u /\ u<128 /\ n<2 EXP 64 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_pending /\ read PC s=word pc /\
        read X8 s=word u /\ read X20 s=word n)
   (\s. read PC s=word(pc+(if n<128-u then 20 else 44)) /\
        read X22 s=word(128-u) /\ read X23 s=word_sub (word n) (word(128-u)))
   (MAYCHANGE [PC;X9;X22;X23] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word u:int32)=u /\ val(word u:int64)=u /\ val(word n:int64)=n`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_32;DIMINDEX_64;MOD_LT;ARITH_RULE `u<128 ==> u<2 EXP 32 /\ u<2 EXP 64`];ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word u:int32)=0) /\ u<=128 /\ 128-u<2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_zx(word u:int64):int32)=0)` ASSUME_TAC THENL
   [REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_32;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `u<128 ==> u<4294967296 /\ u<18446744073709551616`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word 128:int64) (word u)=word(128-u) /\ val(word(128-u):int64)=128-u` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[WORD_SUB]; ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]];ALL_TAC] THEN
  REWRITE_TAC(SOME_FLAGS::(!simulation_precanon_thms)) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC SHA384_PENDING_EXEC (1--4) THEN
  ARM_STEPS_TAC SHA384_PENDING_EXEC [5] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[WORD_ZX_WORD;VAL_WORD;DIMINDEX_32;DIMINDEX_64;MOD_LT;GSYM NOT_LT] THEN
  CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  ASM_CASES_TAC `n<128-u` THEN ASM_REWRITE_TAC[]);;

let sha384_short_copy_mc,SHA384_SHORT_COPY_EXEC = sha384_update_window "sha384_short_copy" 80 12;;
let CLIENT_SHA384_UPDATE_PENDING_COPY = prove
 (`!pc buffer buf u n. pc=0x45d3b0 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_short_copy /\ read PC s=word pc /\
        read X21 s=buffer /\ read X1 s=buf /\ read X8 s=word u /\ read X20 s=word n)
   (\s. read PC s=word 0x56c2f0 /\ read X30 s=word(pc+12) /\
        read X0 s=word_add buffer (word u) /\ read X1 s=buf /\ read X2 s=word n)
   (MAYCHANGE [PC;X0;X2;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun eq -> ARM_SIM_TAC SHA384_SHORT_COPY_EXEC (1--3) THEN
    REWRITE_TAC[eq] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let sha384_fill_mc,SHA384_FILL_EXEC = sha384_update_window "sha384_fill" 104 16;;
let CLIENT_SHA384_UPDATE_FILL_COPY = prove
 (`!pc buffer buf u. pc=0x45d3c8 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_fill /\ read PC s=word pc /\
        read X21 s=buffer /\ read X1 s=buf /\ read X8 s=word u /\ read X22 s=word(128-u))
   (\s. read PC s=word 0x56c2f0 /\ read X30 s=word(pc+16) /\ read X20 s=buf /\
        read X0 s=word_add buffer (word u) /\ read X1 s=buf /\ read X2 s=word(128-u))
   (MAYCHANGE [PC;X0;X2;X20;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun eq -> ARM_SIM_TAC SHA384_FILL_EXEC (1--4) THEN
    REWRITE_TAC[eq] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let sha384_buffer_block_mc,SHA384_BUFFER_BLOCK_EXEC = sha384_update_window "sha384_buffer_block" 120 24;;
let CLIENT_SHA384_UPDATE_BUFFER_BLOCK = prove
 (`!pc ctx buf u. pc=0x45d3d8 /\ nonoverlapping (word pc,24) (ctx,216) ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_buffer_block /\ read PC s=word pc /\
        read X19 s=ctx /\ read X21 s=word_add ctx (word 80) /\ read X20 s=buf /\ read X22 s=word(128-u))
   (\s. read PC s=word 0x45d480 /\ read X30 s=word(pc+24) /\
        read X0 s=ctx /\ read X1 s=word_add ctx (word 80) /\ read X2 s=word 1 /\
        read X20 s=word_add buf (word(128-u)) /\ read (memory :> bytes32(word_add ctx (word 208))) s=word 0)
   (MAYCHANGE [PC;X0;X1;X2;X20;X30] ,,
    MAYCHANGE [memory :> bytes(word_add ctx (word 208),4)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> ASSUME_TAC(CONJUNCT2 h) THEN
    ARM_SIM_TAC SHA384_BUFFER_BLOCK_EXEC (1--6) THEN REWRITE_TAC[CONJUNCT1 h] THEN
    CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let sha384_short_count_mc,SHA384_SHORT_COUNT_EXEC = sha384_update_window "sha384_short_count" 92 12;;
let CLIENT_SHA384_UPDATE_SHORT_COUNT = prove
 (`!pc ctx u n. u+n<128 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_short_count /\ read PC s=word pc /\ read X19 s=ctx /\
        read X20 s=word n /\ read (memory :> bytes32(word_add ctx (word 208))) s=word u)
   (\s. read PC s=word(pc+112) /\ read X20 s=word(u+n))
   (MAYCHANGE [PC;X8;X20] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SHA384_SHORT_COUNT_EXEC (1--3) THEN
  REWRITE_TAC[WORD_ZX_WORD;DIMINDEX_32;DIMINDEX_64;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `u+n<128 ==> u+n<4294967296 /\ u<4294967296 /\ n<4294967296 /\ u<18446744073709551616 /\ n<18446744073709551616`]);;

let sha384_count_store_mc,SHA384_COUNT_STORE_EXEC = sha384_update_window "sha384_count_store" 204 4;;
let CLIENT_SHA384_UPDATE_SET_USED = prove
 (`!pc ctx n. n<128 /\ nonoverlapping (word pc,4) (ctx,216) ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_count_store /\ read PC s=word pc /\ read X19 s=ctx /\ read X20 s=word n)
   (\s. read PC s=word(pc+4) /\ read (memory :> bytes32(word_add ctx (word 208))) s=word n)
   (MAYCHANGE [PC] ,, MAYCHANGE [memory :> bytes(word_add ctx (word 208),4)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SHA384_COUNT_STORE_EXEC [1] THEN
  REWRITE_TAC[WORD_ZX_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<128 ==> n<18446744073709551616`]);;

let sha384_update_return_mc,SHA384_UPDATE_RETURN_EXEC = sha384_update_window "sha384_update_return" 208 24;;
let CLIENT_SHA384_UPDATE_RETURN = prove
 (`!pc sp lr. aligned 16 sp ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_update_return /\ read PC s=word pc /\ read SP s=sp /\
        read (memory :> bytes64(word_add sp (word 8))) s=lr)
   (\s. read PC s=lr /\ read SP s=word_add sp (word 64) /\ read X0 s=word 1)
   (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SHA384_UPDATE_RETURN_EXEC (1--6));;

let sha384_after_buffer_mc,SHA384_AFTER_BUFFER_EXEC = sha384_update_window "sha384_after_buffer" 144 8;;
let CLIENT_SHA384_UPDATE_AFTER_BUFFER = prove
 (`!pc buf n. ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_after_buffer /\ read PC s=word pc /\ read X20 s=buf /\ read X23 s=word n)
   (\s. read PC s=word(pc+8) /\ read X1 s=buf /\ read X20 s=word n)
   (MAYCHANGE [PC;X1;X20] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC SHA384_AFTER_BUFFER_EXEC (1--2));;

let sha384_tail_test_mc,SHA384_TAIL_TEST_EXEC = sha384_update_window "sha384_tail_test" 188 4;;
let CLIENT_SHA384_UPDATE_TAIL_TEST = prove
 (`!pc n. n<128 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha384_tail_test /\ read PC s=word pc /\ read X20 s=word n)
   (\s. read PC s=word(pc+(if n=0 then 20 else 4)))
   (MAYCHANGE [PC] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SHA384_TAIL_TEST_EXEC [1] THEN
  REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<128 ==> n<18446744073709551616`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let CLIENT_SHA384_UPDATE_LENGTH_BUFFER = prove
 (`!pc sp ctx buf n count u lr.
    u<128 /\ 0 < n /\ n < 2 EXP 64 /\ aligned 16 sp /\ nonoverlapping (sp,64) (word pc,232) /\
    nonoverlapping (sp,64) (ctx,216) /\ nonoverlapping (ctx,216) (word pc,232)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha384_update_mc /\ read PC s = word pc /\
           read X0 s = ctx /\ read X1 s = buf /\ read X2 s = word n /\ read SP s = word_add sp (word 64) /\
           read X30 s=lr /\ read (memory :> bytes32(word_add ctx (word 208))) s=word u /\
           read (memory :> bytes64(word_add ctx (word 64))) s = word count /\
           read (memory :> bytes64(word_add ctx (word 72))) s = word(count DIV 2 EXP 64))
      (\s. read PC s = word(pc+60) /\ read SP s = sp /\ read X19 s = ctx /\
           read X1 s = buf /\ read X20 s = word n /\ read X21 s = word_add ctx (word 80) /\
           read X8 s=word u /\ read (memory :> bytes64(word_add sp (word 8))) s=lr /\
           read (memory :> bytes64(word_add ctx (word 64))) s = word(count + 8*n) /\
           read (memory :> bytes64(word_add ctx (word 72))) s = word((count + 8*n) DIV 2 EXP 64))
      (MAYCHANGE [PC;SP;X8;X9;X10;X11;X19;X20;X21;X29] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,64); memory :> bytes(word_add ctx (word 64),16)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC(SOME_FLAGS::(!simulation_precanon_thms)) THEN
  SUBGOAL_THEN `~(val(word n:int64) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_SHA384_UPDATE_EXEC (1--15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_WORD;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `u<128 ==> u<2 EXP 32`;SHA384_UPDATE_HIGH_BITS;WORD_SHL_WORD;ARITH_RULE `2 EXP 3 = 8`;SHA384_UPDATE_COUNTER_HALVES] THEN
  REWRITE_TAC[GSYM WORD_ADD]);;
