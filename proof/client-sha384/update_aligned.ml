(* Process complete blocks and store the last partial block while the
   incoming buffer cursor is zero. The counter may already count complete
   blocks from previous SHA384_Update calls. *)
let CLIENT_SHA384_UPDATE_ALIGNED_BULK =
  let stat=`!sp ctx buf lr (caps:int32) initial n count blocks suffix (mode:int32).
    128<=n /\ n<2 EXP 64 /\ aligned 16 sp /\ val ctx+216<2 EXP 64 /\
    nonoverlapping (sp,224) (ctx,216) /\
    ALLPAIRS nonoverlapping [(sp,224);(ctx,216)]
       [(buf,n);(word 0x45d360,232);(word 0x56c2f0,252);(word 0x45d480,3640);
        (word 0x45e2c0,2016);(word 0x2ff200,648);(word 0x609528,4)] ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word 0x45d360) client_sha384_update_mc /\ read PC s=word 0x45d360 /\
          code s /\ read SP s=word_add sp (word 224) /\ read X0 s=ctx /\ read X1 s=buf /\
          read X2 s=word n /\ read X30 s=lr /\ sha512_state_at ctx initial s /\
          read (memory :> bytes32(word_add ctx (word 212))) s=mode /\
          read (memory :> bytes32(word_add ctx (word 208))) s=word 0 /\
          read (memory :> bytes64(word_add ctx (word 64))) s=word count /\
          read (memory :> bytes64(word_add ctx (word 72))) s=word(count DIV 2 EXP 64) /\
          read (memory :> bytes(buf,128*(n DIV 128))) s=blocks /\
          read (memory :> bytes(word_add buf (word(n-n MOD 128)),n MOD 128)) s=suffix)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 224) /\ read X0 s=word 1 /\
          sha512_state_at ctx (sha512_stream_state (\i. sha512_packed_msg(sha512_bulk_word blocks i)) initial (n DIV 128)) s /\
          read (memory :> bytes64(word_add ctx (word 64))) s=word(count+8*n) /\
          read (memory :> bytes64(word_add ctx (word 72))) s=word((count+8*n) DIV 2 EXP 64) /\
          read (memory :> bytes32(word_add ctx (word 212))) s=mode /\
          read (memory :> bytes32(word_add ctx (word 208))) s=word(n MOD 128) /\
          read (memory :> bytes(word_add ctx (word 80),n MOD 128)) s=suffix)
     (MAYCHANGE [SP;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(sp,224);memory :> bytes(ctx,216)])` in
  let code=`aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\
       aligned_bytes_loaded s (word 0x45d480) client_sha512_scalar_mc /\
       aligned_bytes_loaded s (word 0x45e2c0) client_sha512_hardware_mc /\
       read (memory :> bytes(word 0x2ff200,648)) s=sha512_constant_image /\
       read (memory :> bytes32(word 0x609528)) s=caps` in
  let kept=`read SP s=word_add sp (word 160) /\ read X19 s=ctx /\ read X20 s=word n /\
     read X21 s=word_add ctx (word 80) /\ read (memory :> bytes64(word_add sp (word 168))) s=lr /\
     read (memory :> bytes32(word_add ctx (word 212))) s=mode /\
     read (memory :> bytes32(word_add ctx (word 208))) s=word 0 /\
     read (memory :> bytes64(word_add ctx (word 64))) s=word(count+8*n) /\
     read (memory :> bytes64(word_add ctx (word 72))) s=word((count+8*n) DIV 2 EXP 64) /\
     read (memory :> bytes(word_add buf (word(n-n MOD 128)),n MOD 128)) s=suffix` in
  let initial=`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let st0=`sha512_state_at ctx initial s /\ read (memory :> bytes(buf,128*(n DIV 128))) s=blocks` in
  let rules=[ALL;ALLPAIRS;SHA512_STATE_PAIR_READS;WORD_ADD_ASSOC_CONSTS;ARITH_RULE `2 EXP 64=18446744073709551616`] @ sha384_stream_abi in
  let vs,body=strip_forall stat in
  let goal=list_mk_forall(vs,vsubst[mk_abs(`s:armstate`,code),`code:armstate->bool`] body) in
  let cut pc extras=let pred=mk_abs(`s:armstate`,list_mk_conj(code::kept::extras)) in
    ENSURES_SEQUENCE_TAC (mk_small_numeral pc) (rhs(concl(REWRITE_CONV rules pred))) THEN CONJ_TAC in
  let sizes=map(fun size->CONJ size TRUTH)[client_sha384_update_size;fst CLIENT_COPY_EXEC;scalar_dispatch_size;sha512_hardware_size] in
  let check name tac=fun((_,g)as goal)->try tac goal with Failure er->failwith(name^": "^er^" in "^string_of_term g) in
  let go name th=MP_TAC(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE rules th)) THEN
    TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN check (name^" precondition")
      (FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;ASM_ARITH_TAC]);ALL_TAC]) THEN
    check (name^" call") (ARM_ENSURES_SUBSUBLEMMA_TAC sizes "s0" "s1") THEN
    ASM_SIMP_TAC(WORD_ADD_ASSOC_CONSTS::sha384_update_loads) THEN
    TRY(MP_TAC(SPEC `s0:armstate` SHA384_PUBLIC_TABLE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)
    THEN W(fun(_,g)->failwith(name^" remaining: "^string_of_term g)) in
  let frame=`word_add sp (word 160):int64` in
  let start=SPECL[`0x45d360`;frame;`ctx:int64`;`buf:int64`;`n:num`;`count:num`;`0`;`lr:int64`] CLIENT_SHA384_UPDATE_LENGTH_BUFFER in
  let beginblocks=SPECL[`0x45d3f8`;`ctx:int64`;`buf:int64`;`n:num`] CLIENT_SHA384_UPDATE_BULK_CALL in
  let blocks=SPECL[`ctx:int64`;`buf:int64`;`sp:int64`;`word 0x45d410:int64`;`caps:int32`;
                   `n DIV 128`;initial;`blocks:num`] CLIENT_SHA512_PUBLIC_BLOCKS in
  let finish=SPECL[frame;`ctx:int64`;`buf:int64`;`lr:int64`;`n:num`;`suffix:num`] CLIENT_SHA384_UPDATE_AFTER_BULK in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC rules THEN STRIP_TAC THEN
    MP_TAC(SPEC `n:num` SHA384_UPDATE_BLOCK_COUNT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (word_add sp (word 160):int64)` ASSUME_TAC THENL
     [check "frame alignment" (MATCH_MP_TAC ALIGNED_WORD_ADD) THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    SUBGOAL_THEN `nonoverlapping ((sp:int64),224) (word_add buf (word(n-n MOD 128)),n MOD 128) /\
      nonoverlapping (ctx,216) (word_add buf (word(n-n MOD 128)),n MOD 128)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN check "selected range" (MATCH_MP_TAC SHA384_UPDATE_NONOVERLAPPING_SLICE) THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    cut 0x45d39c [st0;`read X1 s=buf /\ read X8 s=word 0`] THENL [go "prologue" start;ALL_TAC] THEN
    cut 0x45d3f8 [st0;`read X1 s=buf`] THENL [go "zero cursor" (SPEC `0x45d39c` CLIENT_SHA384_UPDATE_PENDING_EMPTY);ALL_TAC] THEN
    cut 0x45d480 [st0;`read X0 s=ctx /\ read X1 s=buf /\ read X2 s=word(n DIV 128) /\
      read X30 s=word 0x45d410 /\ read X22 s=buf`] THENL [go "call" beginblocks;ALL_TAC] THEN
    cut 0x45d410 [`read X22 s=buf /\ sha512_state_at ctx
       (sha512_stream_state (\i. sha512_packed_msg(sha512_bulk_word blocks i)) initial (n DIV 128)) s`]
      THENL [go "compress" blocks;go "finish" finish]);;
