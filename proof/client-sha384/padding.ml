(* OpenSSL SHA512_Final appends the one bit before deciding whether this
   block still has space for the sixteen-byte big-endian length. *)
let client_sha512_pad_size = CONV_RULE(RAND_CONV LENGTH_CONV)
  (AP_TERM `LENGTH:(byte list)->num` client_sha512_final_mc);;
let _,client_sha512_pad_entry_mc,CLIENT_SHA512_PAD_ENTRY_EXEC =
  mk_sublist_of_mc "client_sha512_pad_entry" client_sha512_final_mc (mk_small_numeral 0,mk_small_numeral 52)
    client_sha512_pad_size;;
let SHA512_PAD_CARRY = prove
 (`!x:int32. ~((&(val x):int)- &112 = &(val(word_sub x (word 112)))) <=> val x<112`,
  GEN_TAC THEN REWRITE_TAC[INT_VAL_WORD_SUB_CASES;DIMINDEX_32] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[INT_OF_NUM_LE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let CLIENT_SHA512_PAD_ENTRY = prove
 (`!pc out ctx sp lr u.
    u<128 /\ aligned 16 sp /\ nonoverlapping (sp,48) (word pc,52) /\ nonoverlapping (sp,48) (ctx,216) /\
    nonoverlapping (ctx,216) (word pc,52)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_sha512_pad_entry /\ read PC s=word pc /\
         read X0 s=out /\ read X1 s=ctx /\ read X30 s=lr /\ read SP s=word_add sp (word 48) /\
         read (memory :> bytes32(word_add ctx (word 208))) s=word u)
    (\s. read PC s=word(pc+(if u<112 then 92 else 52)) /\ read SP s=sp /\
         read X19 s=out /\ read X20 s=ctx /\ read X21 s=word_add ctx (word 80) /\
         read X8 s=word(u+1) /\ read X9 s=word u /\
         read (memory :> bytes8(word_add ctx (word(80+u)))) s=word 128 /\
         read (memory :> bytes64(word_add sp (word 8))) s=lr)
    (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X29] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,48);memory :> bytes(word_add ctx (word(80+u)),1)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  SUBGOAL_THEN `(word_zx(word u:int32):int64) = word u /\ val(word u:int32)=u /\ val(word u:int64)=u`
   STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_32;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_SIMP_TAC[MOD_LT;ARITH_RULE `u<128 ==> u<4294967296 /\ u<18446744073709551616`];ALL_TAC] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CLIENT_SHA512_PAD_ENTRY_EXEC (1--10) THEN
  SUBGOAL_THEN `read X9 s10 = word u` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ARM_STEPS_TAC CLIENT_SHA512_PAD_ENTRY_EXEC (11--12) THEN
  ARM_STEPS_TAC CLIENT_SHA512_PAD_ENTRY_EXEC [13] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;WORD_ADD;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  REWRITE_TAC[SHA512_PAD_CARRY;word_zx;VAL_WORD;DIMINDEX_32;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `u<128 ==> u<4294967296 /\ u<18446744073709551616`] THEN
  ASM_CASES_TAC `u<112` THEN ASM_REWRITE_TAC[]);;

let sha512_final_window name offset length =
  let _,mc,exec = mk_sublist_of_mc name client_sha512_final_mc
    (mk_small_numeral offset,mk_small_numeral length) client_sha512_pad_size in mc,exec;;

let sha512_pad_long_mc,SHA512_PAD_LONG_EXEC = sha512_final_window "sha512_pad_long" 52 20;;
let CLIENT_SHA512_PAD_LONG_ZERO_CALL = prove
 (`!pc buffer u. pc=0x45cff8 /\ 112<=u /\ u<128 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_pad_long /\ read PC s=word pc /\
         read X21 s=buffer /\ read X8 s=word(u+1) /\ read X9 s=word u)
    (\s. read PC s=word 0x56c480 /\ read X30 s=word(pc+20) /\
         read X0 s=word_add buffer (word(u+1)) /\ read X1 s=word 0 /\ read X2 s=word(127-u))
    (MAYCHANGE [PC;X0;X1;X2;X10;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ARM_SIM_TAC SHA512_PAD_LONG_EXEC (1--5) THEN
    ASM_SIMP_TAC[CONJUNCT1 h;WORD_SUB;ARITH_RULE `u<128 ==> u<=127`] THEN
    CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let sha512_pad_first_mc,SHA512_PAD_FIRST_EXEC = sha512_final_window "sha512_pad_first" 72 16;;
let CLIENT_SHA512_PAD_FIRST_BLOCK_CALL = prove
 (`!pc ctx. pc=0x45d00c ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_pad_first /\ read PC s=word pc /\
         read X20 s=ctx /\ read X21 s=word_add ctx (word 80))
    (\s. read PC s=word 0x45d480 /\ read X30 s=word(pc+16) /\
         read X0 s=ctx /\ read X1 s=word_add ctx (word 80) /\ read X2 s=word 1)
    (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun eq -> ARM_SIM_TAC SHA512_PAD_FIRST_EXEC (1--4) THEN
    REWRITE_TAC[eq] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let sha512_pad_end_mc,SHA512_PAD_END_EXEC = sha512_final_window "sha512_pad_end" 92 20;;
let CLIENT_SHA512_PAD_LAST_ZERO_CALL = prove
 (`!pc buffer off. pc=0x45d020 /\ off<=112 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_pad_end /\ read PC s=word pc /\
         read X8 s=word off /\ read X21 s=buffer)
    (\s. read PC s=word 0x56c480 /\ read X30 s=word(pc+20) /\
         read X0 s=word_add buffer (word off) /\ read X1 s=word 0 /\ read X2 s=word(112-off))
    (MAYCHANGE [PC;X0;X1;X2;X9;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> ASSUME_TAC(CONJUNCT2 h) THEN
    ARM_SIM_TAC SHA512_PAD_END_EXEC (1--5) THEN ASM_SIMP_TAC[CONJUNCT1 h;WORD_SUB] THEN
    CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let sha512_pad_reset_mc,SHA512_PAD_RESET_EXEC = sha512_final_window "sha512_pad_reset" 88 4;;
let CLIENT_SHA512_PAD_SECOND_BLOCK = prove
 (`!pc. ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_pad_reset /\ read PC s=word pc)
    (\s. read PC s=word(pc+4) /\ read X8 s=word 0)
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [events])`,
  GEN_TAC THEN ARM_SIM_TAC SHA512_PAD_RESET_EXEC [1]);;
