(* Compose the finalizer's actual internal calls. The larger stack frame
   accommodates the scalar compressor beneath SHA512_Final's own frame. *)
let CLIENT_SHA384_FINAL_BUFFERED =
  let state=`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let codes=`aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\
       aligned_bytes_loaded s (word 0x45d480) client_sha512_scalar_mc /\
       aligned_bytes_loaded s (word 0x45e2c0) client_sha512_hardware_mc` in
  let memory=`read (memory :> bytes(word 0x2ff200,648)) s=sha512_constant_image /\
       read (memory :> bytes32(word 0x609528)) s=caps /\
       read (memory :> bytes64(word_add ctx (word 64))) s=lo /\
       read (memory :> bytes64(word_add ctx (word 72))) s=hi /\
       read (memory :> bytes32(word_add ctx (word 212))) s=word 48` in
  let regs=`read SP s=word_add sp (word 160) /\ read X19 s=out /\ read X20 s=ctx /\ read X21 s=word_add ctx (word 80) /\
       read (memory :> bytes64(word_add sp (word 168))) s=lr` in
  let holds st=mk_comb(mk_comb(mk_comb(`sha512_state_at`,`ctx:int64`),st),`s:armstate`) in
  let block_args ret msg=
    vsubst[ret,`ret:int64`;msg,`msg:num->int64`]
    `read X0 s=ctx /\ read X1 s=word_add ctx (word 80) /\ read X2 s=word 1 /\ read X30 s=ret /\
     sha512_input_at (word_add ctx (word 80)) msg s` in
  let statement=
   `!sp ctx out lr (caps:int32) initial prefix u hi lo.
     u<128 /\ aligned 16 sp /\ val ctx+216<2 EXP 64 /\ ~(val out=0) /\
     nonoverlapping (ctx,216) (sp,208) /\ nonoverlapping (out,48) (ctx,216) /\
     nonoverlapping (out,48) (sp,208) /\ nonoverlapping (out,48) (word 0x45cfc4,688) /\
     ALLPAIRS nonoverlapping [(sp,208);(ctx,216)]
       [(word 0x45cfc4,688);(word 0x56c480,260);(word 0x45d480,3640);(word 0x45e2c0,2016);
        (word 0x2ff200,648);(word 0x609528,4)] ==>
     ensures arm
      (\s. aligned_bytes_loaded s (word 0x45cfc4) client_sha512_final_mc /\ read PC s=word 0x45cfc4 /\
           code s /\ data s /\ read SP s=word_add sp (word 208) /\ read X0 s=out /\ read X1 s=ctx /\ read X30 s=lr /\
           sha512_state_at ctx initial s /\ read (memory :> bytes32(word_add ctx (word 208))) s=word u /\
           read (memory :> bytes(word_add ctx (word 80),u)) s=prefix)
      (\s. read PC s=lr /\ read X0 s=word 1 /\ read SP s=word_add sp (word 208) /\
           sha384_digest_at out (sha384_final_state initial prefix u hi lo) s)
      (MAYCHANGE [SP;X19;X20;X21;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,208);memory :> bytes(ctx,216);memory :> bytes(out,48)])` in
  let rules=[ALL;ALLPAIRS;SHA384_STATE_PAIR_READS;WORD_ADD_ASSOC_CONSTS;sha384_digest_at] @ sha384_final_abi in
  let subcodes=map (fun size -> CONJ size TRUTH)
    [client_sha512_pad_size;client_clear_size;scalar_dispatch_size;sha512_hardware_size] in
  let norm th=CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE rules th) in
  let go th=MP_TAC(norm th) THEN TRY(ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;ASM_ARITH_TAC];ALL_TAC]) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC subcodes "s0" "s1" THEN ASM_REWRITE_TAC[] THEN
    TRY(MP_TAC(SPEC `s0:armstate` SHA384_PUBLIC_TABLE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) in
  let cut pc st extras =
    let pred=mk_abs(`s:armstate`,list_mk_conj(codes::memory::regs::holds st::extras)) in
    let pred=rhs(concl(REWRITE_CONV rules pred)) in
    ENSURES_SEQUENCE_TAC (mk_small_numeral pc) pred THEN CONJ_TAC in
  let first=SPECL[`word_add sp (word 160):int64`;`ctx:int64`;`out:int64`;`lr:int64`;`u:num`;`prefix:num`;`hi:int64`;`lo:int64`]
             SHA384_FINAL_FIRST_COMPRESS in
  let marked=`sha384_marked prefix u` in
  let msg1=`sha512_packed_msg(sha384_marked prefix u)` in
  let lastbuf=`sha384_final_block 0 hi lo` in
  let msg2=mk_comb(`sha512_packed_msg`,lastbuf) in
  let mid=list_mk_icomb "sha512_fips_block" [state;msg1] in
  let second=SPECL[`word_add ctx (word 80):int64`] SHA384_FINAL_SECOND_ZERO in
  let trailer=SPECL[`ctx:int64`;`hi:int64`;`lo:int64`;`0`] SHA384_FINAL_TRAILER_BLOCK in
  let long=INST[`word_add ctx (word 80):int64`,`src:int64`;`word 0x45d01c:int64`,`lr:int64`] (sha384_compress_state state msg1) in
  let branch short cap =
    let m=if short then mk_comb(`sha512_packed_msg`,list_mk_icomb "sha384_final_block" [marked;`hi:int64`;`lo:int64`]) else msg1 in
    let ret=if short then `word 0x45d054:int64` else `word 0x45d01c:int64` in
    REWRITE_TAC[sha384_final_state;LET_DEF;LET_END_DEF;cap] THEN
    cut 0x45d480 state [block_args ret m] THENL [go(REWRITE_RULE[sha384_first_block;cap] first);ALL_TAC] THEN
    (if short then go(sha384_hash_return state m) else
     cut 0x45d01c mid [] THENL [go long;ALL_TAC] THEN
     cut 0x45d034 mid [`read (memory :> bytes(word_add ctx (word 80),112)) s=0`] THENL [go second;ALL_TAC] THEN
     cut 0x45d480 mid [block_args `word 0x45d054:int64` msg2] THENL [go trailer;go(sha384_hash_return mid msg2)]) in
  let vs,body=strip_forall statement in
  let goal=list_mk_forall(vs,vsubst[mk_abs(`s:armstate`,codes),`code:armstate->bool`;
                                   mk_abs(`s:armstate`,memory),`data:armstate->bool`] body) in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC rules THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (word_add sp (word 160):int64)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    ASM_CASES_TAC `u<112` THENL [branch true (ASSUME `u<112`);branch false (ASSUME `~(u<112)`)]);;

(* SHA384_Final is a single tail branch to SHA512_Final in this image.
   Keep the same buffered-data contract at the actual exported symbol. *)
let CLIENT_SHA384_FINAL =
  let vars,body=strip_forall(concl CLIENT_SHA384_FINAL_BUFFERED) in
  let guard,run=dest_imp body in
  let h,parts=strip_comb run in
  let s,pred=dest_abs(el 1 parts) in
  let original,rest=dest_conj pred in
  let _,inputs=dest_conj rest in
  let wrapper=mk_abs(s,list_mk_conj
    [`aligned_bytes_loaded s (word 0x45d274) client_sha384_final_mc`;`read PC s=word 0x45d274`;original;inputs]) in
  let frame=el 3 parts in
  let delegate=SPECL[`0x45d274`;`out:int64`;`ctx:int64`;`lr:int64`] CLIENT_SHA384_FINAL_DELEGATE in
  let code=map(fun size -> CONJ size TRUTH)
    [fst CLIENT_SHA384_FINAL_EXEC;client_sha512_pad_size;client_clear_size;scalar_dispatch_size;sha512_hardware_size] in
  let left=prove(list_mk_comb(h,[hd parts;wrapper;el 1 parts;frame]),
    MP_TAC(CONV_RULE NUM_REDUCE_CONV delegate) THEN REWRITE_TAC(SHA384_STATE_PAIR_READS::sha384_final_abi) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC code "s0" "s1" THEN ASM_REWRITE_TAC[]) in
  let right=UNDISCH(SPECL vars CLIENT_SHA384_FINAL_BUFFERED) in
  let id=prove(mk_eq(list_mk_icomb ",," [frame;frame],frame),REWRITE_TAC sha384_final_abi THEN MAYCHANGE_IDEMPOT_TAC) in
  GENL vars(DISCH guard (REWRITE_RULE[id] (MATCH_MP ENSURES_TRANS (CONJ left right))));;

(* Here the counter represents the complete byte length and the pending
   buffer represents the last, incomplete block of the message. *)
let CLIENT_SHA384_FINAL_FIPS_SUFFIX =
  let n=`8*(128*k+LENGTH(tail:byte list))` in
  let hi=mk_comb(`word:num->int64`,list_mk_icomb "DIV" [n;`2 EXP 64`]) in
  let core=INST[`LENGTH(tail:byte list)`,`u:num`;`num_of_bytelist tail`,`prefix:num`;
                hi,`hi:int64`;mk_comb(`word:num->int64`,n),`lo:int64`] (SPEC_ALL CLIENT_SHA384_FINAL) in
  let guard=fst(dest_imp(concl core)) in
  let bounds=CONJUNCT1(ASSUME guard) in
  let eq=MATCH_MP(SPECL[`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)`;`tail:byte list`;`k:num`]
                    SHA384_REFERENCE_FINAL) bounds in
  GEN_ALL(DISCH guard (REWRITE_RULE[GSYM eq] (MP core (ASSUME guard))));;
