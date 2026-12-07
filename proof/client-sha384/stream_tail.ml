(* After a bulk compression, the native input cursor skips exactly the
   consumed blocks. Copy the remaining bytes, set the cursor and return. *)
let CLIENT_SHA384_UPDATE_AFTER_BULK =
  let rem=`n MOD 128` in
  let tail=`word_add buf (word(n-n MOD 128)):int64` in
  let stable=`aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\ read SP s=sp /\ read X19 s=ctx /\
     read (memory :> bytes64(word_add sp (word 8))) s=lr` in
  let src=`read (memory :> bytes(word_add buf (word(n-n MOD 128)),n MOD 128)) s=data` in
  let dst=`read (memory :> bytes(word_add ctx (word 80),n MOD 128)) s=data` in
  let stat=`!sp ctx buf lr n data.
    n<2 EXP 64 /\ aligned 16 sp /\ val ctx+216<2 EXP 64 /\ nonoverlapping (sp,64) (ctx,216) /\
    nonoverlapping (ctx,216) (word 0x45d360,232) /\ nonoverlapping (ctx,216) (word 0x56c2f0,252) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word 0x45d360) client_sha384_update_mc /\ read PC s=word 0x45d410 /\
          aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\ read SP s=sp /\ read X19 s=ctx /\
          read X21 s=word_add ctx (word 80) /\ read X22 s=buf /\ read X20 s=word n /\
          read (memory :> bytes64(word_add sp (word 8))) s=lr /\ read (memory :> bytes32(word_add ctx (word 208))) s=word 0 /\
          read (memory :> bytes(word_add buf (word(n-n MOD 128)),n MOD 128)) s=data)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 64) /\ read X0 s=word 1 /\
          read (memory :> bytes32(word_add ctx (word 208))) s=word(n MOD 128) /\
          read (memory :> bytes(word_add ctx (word 80),n MOD 128)) s=data)
     (MAYCHANGE [SP;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(word_add ctx (word 80),n MOD 128);memory :> bytes(word_add ctx (word 208),4)])` in
  let go=sha384_stream_use in
  let commit pc facts=ENSURES_SEQUENCE_TAC (mk_small_numeral pc) (mk_abs(`s:armstate`,list_mk_conj(stable::facts))) THEN CONJ_TAC in
  let advance=SPECL[`0x45d410`;`buf:int64`;`n:num`] CLIENT_SHA384_UPDATE_REMAINDER in
  let epilogue=SPECL[`0x45d430`;`sp:int64`;`lr:int64`] CLIENT_SHA384_UPDATE_RETURN in
  let copy=SPECL[rem;`0x56c2f0`;`word_add ctx (word 80):int64`;tail;`word 0x45d42c:int64`;`data:num`] CLIENT_MEMCPY_BOUNDED_COPY in
  let cursor=`read (memory :> bytes32(word_add ctx (word 208))) s=word(n MOD 128)` in
  prove(stat,REPEAT GEN_TAC THEN REWRITE_TAC sha384_stream_abi THEN STRIP_TAC THEN
    MP_TAC(sha384_update_ctx_area 204 4) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `n MOD 128<128 /\ n MOD 128<=128` STRIP_ASSUME_TAC THENL [MP_TAC(SPECL[`n:num`;`128`]MOD_LT_EQ) THEN ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `n MOD 128=0` THENL
     [commit 0x45d430 [dst;cursor] THENL
       [go(REWRITE_RULE[ASSUME `n MOD 128=0`] advance);go epilogue] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `n MOD 128=0`;READ_MEMORY_BYTES_TRIVIAL]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    commit 0x45d420 [src;`read X1 s=word_add buf (word(n-n MOD 128)) /\ read X21 s=word_add ctx (word 80) /\ read X20 s=word(n MOD 128)`]
      THENL [go(REWRITE_RULE[ASSUME `~(n MOD 128=0)`] advance);ALL_TAC] THEN
    commit 0x56c2f0 [src;`read X20 s=word(n MOD 128) /\ read X0 s=word_add ctx (word 80) /\
       read X1 s=word_add buf (word(n-n MOD 128)) /\ read X2 s=word(n MOD 128) /\ read X30 s=word 0x45d42c`]
      THENL [go(SPECL[`0x45d420`;`word_add ctx (word 80):int64`;tail;rem] CLIENT_SHA384_UPDATE_TAIL_COPY);ALL_TAC] THEN
    commit 0x45d42c [dst;`read X20 s=word(n MOD 128)`] THENL [go copy;ALL_TAC] THEN
    commit 0x45d430 [dst;cursor] THENL [go(SPECL[`0x45d42c`;`ctx:int64`;rem] CLIENT_SHA384_UPDATE_SET_USED);go epilogue]);;
