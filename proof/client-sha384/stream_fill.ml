(* A nonempty partial block can be completed by an arbitrarily large update.
   Stop at its first compression call with the assembled bytes and with the
   caller's remaining input pointer and length ready for the next stage. *)
let CLIENT_SHA384_UPDATE_FILL_BLOCK =
  let stable=`aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\ read SP s=sp /\
     read X19 s=ctx /\ read X21 s=word_add ctx (word 80) /\
     read (memory :> bytes64(word_add sp (word 8))) s=lr /\
     read (memory :> bytes64(word_add ctx (word 64))) s=word(count+8*n) /\
     read (memory :> bytes64(word_add ctx (word 72))) s=word((count+8*n) DIV 2 EXP 64)` in
  let prefix=`read (memory :> bytes(word_add ctx (word 80),u)) s=prefix` in
  let front=`read (memory :> bytes(buf,128-u)) s=front` in
  let full=`read (memory :> bytes(word_add ctx (word 80),128)) s=prefix+2 EXP(8*u)*front` in
  let args=`read X8 s=word u /\ read X1 s=buf /\ read X20 s=word n` in
  let rest=`read X22 s=word(128-u) /\ read X23 s=word(n-(128-u))` in
  let stat=`!sp ctx buf lr u n count prefix front.
    0<u /\ u<128 /\ 128-u<=n /\ n<2 EXP 64 /\ aligned 16 sp /\ val ctx+216<2 EXP 64 /\
    nonoverlapping (sp,64) (ctx,216) /\ nonoverlapping (sp,64) (buf,128-u) /\ nonoverlapping (ctx,216) (buf,128-u) /\
    ALLPAIRS nonoverlapping [(sp,64);(ctx,216)] [(word 0x45d360,232);(word 0x56c2f0,252)] ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word 0x45d360) client_sha384_update_mc /\ read PC s=word 0x45d360 /\
           aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\ read SP s=word_add sp (word 64) /\
           read X0 s=ctx /\ read X1 s=buf /\ read X2 s=word n /\ read X30 s=lr /\
           read (memory :> bytes32(word_add ctx (word 208))) s=word u /\
           read (memory :> bytes64(word_add ctx (word 64))) s=word count /\
           read (memory :> bytes64(word_add ctx (word 72))) s=word(count DIV 2 EXP 64) /\
           read (memory :> bytes(word_add ctx (word 80),u)) s=prefix /\ read (memory :> bytes(buf,128-u)) s=front)
      (\s. read PC s=word 0x45d480 /\ read X30 s=word 0x45d3f0 /\ read X0 s=ctx /\
           read X1 s=word_add ctx (word 80) /\ read X2 s=word 1 /\
           read SP s=sp /\ read X19 s=ctx /\ read X21 s=word_add ctx (word 80) /\
           read X20 s=word_add buf (word(128-u)) /\ read X23 s=word(n-(128-u)) /\
           read (memory :> bytes64(word_add sp (word 8))) s=lr /\
           read (memory :> bytes32(word_add ctx (word 208))) s=word 0 /\
           read (memory :> bytes64(word_add ctx (word 64))) s=word(count+8*n) /\
           read (memory :> bytes64(word_add ctx (word 72))) s=word((count+8*n) DIV 2 EXP 64) /\
           read (memory :> bytes(word_add ctx (word 80),128)) s=prefix+2 EXP(8*u)*front)
      (MAYCHANGE [SP;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,64);memory :> bytes(word_add ctx (word 64),16);
          memory :> bytes(word_add ctx (word(80+u)),128-u);memory :> bytes(word_add ctx (word 208),4)])` in
  let norm=sha384_stream_address and go=sha384_stream_use in
  let commit pc facts=ENSURES_SEQUENCE_TAC (mk_small_numeral pc) (mk_abs(`s:armstate`,list_mk_conj(stable::facts))) THEN CONJ_TAC in
  let start=SPECL[`0x45d360`;`sp:int64`;`ctx:int64`;`buf:int64`;`n:num`;`count:num`;`u:num`;`lr:int64`] CLIENT_SHA384_UPDATE_LENGTH_BUFFER in
  let chooses=SPECL[`0x45d39c`;`u:num`;`n:num`] CLIENT_SHA384_UPDATE_PENDING in
  let setup=SPECL[`0x45d3c8`;`word_add ctx (word 80):int64`;`buf:int64`;`u:num`] CLIENT_SHA384_UPDATE_FILL_COPY in
  let copy=SPECL[`128-u`;`0x56c2f0`;`word_add ctx (word(80+u)):int64`;`buf:int64`;`word 0x45d3d8:int64`;`front:num`]
      CLIENT_MEMCPY_BOUNDED_COPY in
  let invoke=SPECL[`0x45d3d8`;`ctx:int64`;`buf:int64`;`u:num`] CLIENT_SHA384_UPDATE_BUFFER_BLOCK in
  let remaining=prove(`!n u. 128-u<=n ==> word_sub (word n:int64) (word(128-u))=word(n-(128-u))`,
    SIMP_TAC[WORD_SUB]) in
  prove(stat,REPEAT GEN_TAC THEN REWRITE_TAC(ALL::ALLPAIRS::sha384_stream_abi) THEN STRIP_TAC THEN
    MP_TAC(sha384_update_ctx_area 120 24) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `0<n /\ ~(n<128-u) /\ u+(128-u)=128` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    commit 0x45d39c [prefix;front;args] THENL [go start;ALL_TAC] THEN
    commit 0x45d3c8 [prefix;front;args;rest] THENL
     [go(REWRITE_RULE[ASSUME `~(n<128-u)`;MATCH_MP (SPECL [`n:num`;`u:num`] remaining) (ASSUME `128-u<=n`)] chooses);ALL_TAC] THEN
    commit 0x56c2f0 [prefix;front;rest;`read X20 s=buf /\ read X0 s=word_add ctx (word(80+u)) /\
      read X1 s=buf /\ read X2 s=word(128-u) /\ read X30 s=word 0x45d3d8`] THENL [go setup;ALL_TAC] THEN
    commit 0x45d3d8 [rest;full;`read X20 s=buf`] THENL
     [go copy THEN MP_TAC(SPECL[`s1:armstate`;`word_add ctx (word 80):int64`;`u:num`;`128-u`;`prefix:num`;`front:num`]
        SHA384_UPDATE_APPEND_BYTES) THEN ASM_REWRITE_TAC norm;
      go invoke]);;
