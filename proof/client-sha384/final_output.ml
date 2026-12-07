(* The public compressor may select either linked implementation. X19
   and X20 retain the finalizer's output and context pointers in both. *)
let SHA384_FINAL_HASH_RETURN = prove
 (`!ctx out sp lr caps a b c d e f g h msg p q r t u v w x.
    sha512_fips_block ((a,b,c,d),(e,f,g,h)) msg=((p,q,r,t),(u,v,w,x)) /\
    aligned 16 sp /\ ~(val out=0) /\ nonoverlapping (ctx,216) (sp,208) /\
    nonoverlapping (out,48) (ctx,216) /\ nonoverlapping (out,48) (sp,208) /\
    nonoverlapping (out,48) (word 0x45cfc4,688) /\
    nonoverlapping (sp,208) (word 0x2ff200,648) /\
    ALLPAIRS nonoverlapping [(sp,208);(ctx,216)]
       [(word 0x45cfc4,688);(word 0x45d480,3640);(word 0x45e2c0,2016)] ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word 0x45cfc4) client_sha512_final_mc /\ read PC s=word 0x45d480 /\
           aligned_bytes_loaded s (word 0x45d480) client_sha512_scalar_mc /\
           aligned_bytes_loaded s (word 0x45e2c0) client_sha512_hardware_mc /\
           read X19 s=out /\ read X20 s=ctx /\ read SP s=word_add sp (word 160) /\
           read (memory :> bytes64(word_add sp (word 168))) s=lr /\
           read (memory :> bytes32(word_add ctx (word 212))) s=word 48 /\
           read X0 s=ctx /\ read X1 s=word_add ctx (word 80) /\ read X2 s=word 1 /\ read X30 s=word 0x45d054 /\
           read (memory :> bytes32(word 0x609528)) s=caps /\ sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) s /\
           sha512_input_at (word_add ctx (word 80)) msg s /\ sha512_fips_constants_at s /\
           read (memory :> bytes64(word 0x2ff480)) s=word 0)
      (\s. read PC s=lr /\ read X0 s=word 1 /\ read SP s=word_add sp (word 208) /\
           read (memory :> bytes64 out) s=word_bytereverse p /\
           read (memory :> bytes64(word_add out (word 8))) s=word_bytereverse q /\
           read (memory :> bytes64(word_add out (word 16))) s=word_bytereverse r /\
           read (memory :> bytes64(word_add out (word 24))) s=word_bytereverse t /\
           read (memory :> bytes64(word_add out (word 32))) s=word_bytereverse u /\
           read (memory :> bytes64(word_add out (word 40))) s=word_bytereverse v)
      (MAYCHANGE [SP;X19;X20;X21;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,160);memory :> bytes(ctx,64);memory :> bytes(out,48)])`,
  let next=`\s:armstate. read X19 s=out /\ read X20 s=ctx /\ read SP s=word_add sp (word 160) /\
    read (memory :> bytes64(word_add sp (word 168))) s=lr /\
    read (memory :> bytes32(word_add ctx (word 212))) s=word 48 /\
    sha512_state_at ctx ((p,q,r,t),(u,v,w,x)) s` in
  let block=SPECL[`ctx:int64`;`word_add ctx (word 80):int64`;`sp:int64`;`word 0x45d054:int64`;`caps:int32`;
    `a:int64`;`b:int64`;`c:int64`;`d:int64`;`e:int64`;`f:int64`;`g:int64`;`h:int64`;`msg:num->int64`]
     CLIENT_SHA512_PUBLIC_ONE_BLOCK in
  let ret=SPECL[`0x45cfc4`;`ctx:int64`;`out:int64`;`word_add sp (word 160):int64`;`lr:int64`;
    `p:int64`;`q:int64`;`r:int64`;`t:int64`;`u:int64`;`v:int64`] CLIENT_SHA384_OUTPUT in
  let norm th=CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE(SOME_FLAGS::[WORD_ADD_ASSOC_CONSTS]) th) in
  let go th=MP_TAC(norm th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
    ARM_ENSURES_SUBLEMMA_TAC (CONJ client_sha512_pad_size TRUTH) "s0" "s1" THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN REWRITE_TAC(ALL::ALLPAIRS::sha384_final_abi) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (word_add sp (word 160):int64)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `0x45d054` next THEN CONJ_TAC THENL
   [go block THEN RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `sha512_fips_block ((a,b,c,d),(e,f,g,h)) msg=((p,q,r,t),(u,v,w,x))`]) THEN ASM_REWRITE_TAC[];
    go ret THEN FIRST_X_ASSUM (fun th ->
     if not (can (term_match [] `sha512_state_at ctx init s0`) (concl th)) then failwith "chaining state" else
     STRIP_ASSUME_TAC(REWRITE_RULE[sha512_state_at;el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
       SHA512_PAIR_VIEWS;WORD_ADD_ASSOC_CONSTS;ARITH] th)) THEN ASM_REWRITE_TAC[]]);;

let sha384_digest_at = new_definition
 `sha384_digest_at out (st:(int64#int64#int64#int64)#(int64#int64#int64#int64)) s <=>
    read (memory :> bytes64 out) s=word_bytereverse(FST(FST st)) /\
    read (memory :> bytes64(word_add out (word 8))) s=word_bytereverse(FST(SND(FST st))) /\
    read (memory :> bytes64(word_add out (word 16))) s=word_bytereverse(FST(SND(SND(FST st)))) /\
    read (memory :> bytes64(word_add out (word 24))) s=word_bytereverse(SND(SND(SND(FST st)))) /\
    read (memory :> bytes64(word_add out (word 32))) s=word_bytereverse(FST(SND st)) /\
    read (memory :> bytes64(word_add out (word 40))) s=word_bytereverse(FST(SND(SND st)))`;;

let sha384_final_state = new_definition
 `sha384_final_state st prefix u hi lo =
    let marked=sha384_marked prefix u in
    if u<112 then sha512_fips_block st (sha512_packed_msg(sha384_final_block marked hi lo))
    else sha512_fips_block (sha512_fips_block st (sha512_packed_msg marked))
           (sha512_packed_msg(sha384_final_block 0 hi lo))`;;

let sha384_state_terms state =
  let fst t=list_mk_icomb "FST" [t] and snd t=list_mk_icomb "SND" [t] in
  let four t=[fst t;fst(snd t);fst(snd(snd t));snd(snd(snd t))] in four(fst state) @ four(snd state);;
let sha384_instantiate_state names state =
  map2 (fun x name -> x,mk_var(name,`:int64`)) (sha384_state_terms state) names;;
let sha384_initial_words=["a";"b";"c";"d";"e";"f";"g";"h"];;
let sha384_result_words=["p";"q";"r";"t";"u";"v";"w";"x"];;

let sha384_compress_state state msg =
  REWRITE_RULE[PAIR](INST ((msg,`msg:num->int64`)::sha384_instantiate_state sha384_initial_words state)
    (SPEC_ALL CLIENT_SHA512_PUBLIC_ONE_BLOCK));;

let sha384_hash_return state msg =
  let result=list_mk_icomb "sha512_fips_block" [state;msg] in
  REWRITE_RULE[PAIR] (INST ((msg,`msg:num->int64`)::
    sha384_instantiate_state sha384_initial_words state @ sha384_instantiate_state sha384_result_words result)
    (SPEC_ALL SHA384_FINAL_HASH_RETURN));;

let SHA384_STATE_PAIR_READS = prove
 (`!ctx st s. sha512_state_at ctx st s <=>
    read (memory :> bytes128 ctx) s=sha512_pair (FST(FST st)) (FST(SND(FST st))) /\
    read (memory :> bytes128(word_add ctx (word 16))) s=sha512_pair (FST(SND(SND(FST st)))) (SND(SND(SND(FST st)))) /\
    read (memory :> bytes128(word_add ctx (word 32))) s=sha512_pair (FST(SND st)) (FST(SND(SND st))) /\
    read (memory :> bytes128(word_add ctx (word 48))) s=sha512_pair (FST(SND(SND(SND st)))) (SND(SND(SND(SND st))))`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_state_at;FST;SND]);;
