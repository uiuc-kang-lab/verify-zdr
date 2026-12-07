let SHA384_UPDATE_APPEND_BYTES = prove
 (`!s base u n prefix data.
    read (memory :> bytes(base,u)) s=prefix /\ read (memory :> bytes(word_add base (word u),n)) s=data ==>
    read (memory :> bytes(base,u+n)) s=prefix+2 EXP(8*u)*data`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE] THEN SIMP_TAC[]);;

let CLIENT_SHA384_UPDATE_FITS =
  let kept=`aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\ read SP s=sp /\ read X19 s=ctx /\
     read X20 s=word n /\ read (memory :> bytes64(word_add sp (word 8))) s=lr /\
     read (memory :> bytes32(word_add ctx (word 208))) s=word u /\
     read (memory :> bytes64(word_add ctx (word 64))) s=word(count+8*n) /\
     read (memory :> bytes64(word_add ctx (word 72))) s=word((count+8*n) DIV 2 EXP 64)` in
  let prefix=`read (memory :> bytes(word_add ctx (word 80),u)) s=prefix` in
  let data=`read (memory :> bytes(buf,n)) s=data` in
  let full=`read (memory :> bytes(word_add ctx (word 80),u+n)) s=prefix+2 EXP(8*u)*data` in
  let stat=`!sp ctx buf lr u n count prefix data.
    u+n<128 /\ aligned 16 sp /\ val ctx+216<2 EXP 64 /\
    nonoverlapping (sp,64) (ctx,216) /\ nonoverlapping (sp,64) (buf,n) /\ nonoverlapping (ctx,216) (buf,n) /\
    ALLPAIRS nonoverlapping [(sp,64);(ctx,216)] [(word 0x45d360,232);(word 0x56c2f0,252)] ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word 0x45d360) client_sha384_update_mc /\ read PC s=word 0x45d360 /\
           aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\ read SP s=word_add sp (word 64) /\
           read X0 s=ctx /\ read X1 s=buf /\ read X2 s=word n /\ read X30 s=lr /\
           read (memory :> bytes32(word_add ctx (word 208))) s=word u /\
           read (memory :> bytes64(word_add ctx (word 64))) s=word count /\
           read (memory :> bytes64(word_add ctx (word 72))) s=word(count DIV 2 EXP 64) /\
           read (memory :> bytes(word_add ctx (word 80),u)) s=prefix /\ read (memory :> bytes(buf,n)) s=data)
      (\s. read PC s=lr /\ read SP s=word_add sp (word 64) /\ read X0 s=word 1 /\
           read (memory :> bytes32(word_add ctx (word 208))) s=word(u+n) /\
           read (memory :> bytes64(word_add ctx (word 64))) s=word(count+8*n) /\
           read (memory :> bytes64(word_add ctx (word 72))) s=word((count+8*n) DIV 2 EXP 64) /\
           read (memory :> bytes(word_add ctx (word 80),u+n)) s=prefix+2 EXP(8*u)*data)
      (MAYCHANGE [SP;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,64);memory :> bytes(word_add ctx (word 64),16);
                  memory :> bytes(word_add ctx (word(80+u)),n);memory :> bytes(word_add ctx (word 208),4)])` in
  let address=sha384_stream_address and go=sha384_stream_use in
  let commit pc facts=ENSURES_SEQUENCE_TAC pc (mk_abs(`s:armstate`,list_mk_conj(kept::facts))) THEN CONJ_TAC in
  let start=SPECL[`0x45d360`;`sp:int64`;`ctx:int64`;`buf:int64`;`n:num`;`count:num`;`u:num`;`lr:int64`] CLIENT_SHA384_UPDATE_LENGTH_BUFFER in
  let ret=`if u=0 then 0x45d42c else 0x45d3bc` in
  let copy=SPECL[`n:num`;`0x56c2f0`;`word_add ctx (word(80+u)):int64`;`buf:int64`;mk_comb(`word:num->int64`,ret);`data:num`]
            CLIENT_MEMCPY_BOUNDED_COPY in
  prove(stat,REPEAT GEN_TAC THEN REWRITE_TAC(ALL::ALLPAIRS::sha384_stream_abi) THEN STRIP_TAC THEN
    ASM_CASES_TAC `n=0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[ADD_CLAUSES;MULT_CLAUSES;READ_MEMORY_BYTES_TRIVIAL] THEN
      go(SPECL[`0x45d360`;`lr:int64`] CLIENT_SHA384_UPDATE_EMPTY) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[READ_MEMORY_BYTES_TRIVIAL]) THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th->concl th=`0=data`)) THEN ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `0<n /\ n<2 EXP 64 /\ u<128` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    commit `0x45d39c` [prefix;data;`read X1 s=buf /\ read X21 s=word_add ctx (word 80) /\ read X8 s=word u`]
      THENL [go start;ALL_TAC] THEN
    commit `0x56c2f0` [prefix;data;`read X0 s=word_add ctx (word(80+u)) /\ read X1 s=buf /\
      read X2 s=word n /\ read X30 s=word(if u=0 then 0x45d42c else 0x45d3bc)`]
      THENL [go(SPEC_ALL SHA384_UPDATE_BUFFER_COPY_CALL);ALL_TAC] THEN
    commit ret [full] THENL
     [go copy THEN MATCH_MP_TAC SHA384_UPDATE_APPEND_BYTES THEN ASM_REWRITE_TAC address;
      go(SPEC_ALL SHA384_UPDATE_BUFFER_COUNT_RETURN)]);;
