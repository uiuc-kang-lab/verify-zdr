(* The attestation adapter creates a fresh context and supplies its message
   in one Update call. This contract also covers empty inputs. *)
let CLIENT_SHA384_UPDATE_ONE_MESSAGE =
  let codes=`aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\
       aligned_bytes_loaded s (word 0x45d480) client_sha512_scalar_mc /\
       aligned_bytes_loaded s (word 0x45e2c0) client_sha512_hardware_mc /\
       read (memory :> bytes(word 0x2ff200,648)) s=sha512_constant_image /\
       read (memory :> bytes32(word 0x609528)) s=caps` in
  let stat=`!sp ctx buf lr (caps:int32) msg.
    LENGTH(msg:byte list)<2 EXP 64 /\ aligned 16 sp /\ val ctx+216<2 EXP 64 /\
    nonoverlapping (sp,224) (ctx,216) /\
    ALLPAIRS nonoverlapping [(sp,224);(ctx,216)]
       [(buf,LENGTH msg);(word 0x45d360,232);(word 0x56c2f0,252);(word 0x45d480,3640);
        (word 0x45e2c0,2016);(word 0x2ff200,648);(word 0x609528,4)] ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word 0x45d360) client_sha384_update_mc /\ read PC s=word 0x45d360 /\
          code s /\ read SP s=word_add sp (word 224) /\ read X0 s=ctx /\ read X1 s=buf /\
          read X2 s=word(LENGTH msg) /\ read X30 s=lr /\ sha384_message_context ctx [] s /\ bytes_loaded s buf msg)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 224) /\ read X0 s=word 1 /\ sha384_message_context ctx msg s)
     (MAYCHANGE [SP;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(sp,224);memory :> bytes(ctx,216)])` in
  let vs,body=strip_forall stat in
  let goal=list_mk_forall(vs,vsubst[mk_abs(`s:armstate`,codes),`code:armstate->bool`] body) in
  let len=`LENGTH(msg:byte list)` in
  let rules=[ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH_RULE `160+64=224`;LENGTH;APPEND;MULT_CLAUSES;ADD_CLAUSES;DIV_0] @ sha384_stream_abi in
  let short=INST[`word_add sp (word 160):int64`,`sp:int64`;`[]:byte list`,`prefix:byte list`;
                 `msg:byte list`,`chunk:byte list`] (SPEC_ALL CLIENT_SHA384_UPDATE_SHORT_CONTEXT) in
  let long=SPECL[`sp:int64`;`ctx:int64`;`buf:int64`;`lr:int64`;`caps:int32`;`sha384_initial_state`;len;`0`;
    `num_of_bytelist(sha384_message_prefix msg)`;`num_of_bytelist(sha384_message_tail msg)`;`word 48:int32`]
    CLIENT_SHA384_UPDATE_ALIGNED_BULK in
  let guard name tac=fun((_,g)as goal)->try tac goal with Failure ex->failwith(name^": "^ex^" in "^string_of_term g) in
  let go name th=MP_TAC(REWRITE_RULE rules th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN guard (name^" precondition") (FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;ASM_ARITH_TAC]);ALL_TAC] THEN
    guard (name^" transfer") (ARM_BIGSTEP_TAC (client_sha384_update_size,[||]) "s1") THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN guard (name^" postcondition") ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN W(fun(_,g)->failwith(name^" remainder: "^string_of_term g)) in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC rules THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (word_add sp (word 160):int64)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    let empty=REWRITE_RULE[LENGTH;ARITH] (SPECL[`ctx:int64`;`[]:byte list`;`s:armstate`] SHA384_SHORT_MESSAGE_CONTEXT) in
    REWRITE_TAC[empty] THEN ASM_CASES_TAC `LENGTH(msg:byte list)<128` THENL
     [ASM_SIMP_TAC[SHA384_SHORT_MESSAGE_CONTEXT] THEN ENSURES_INIT_TAC "s0" THEN go "short update" short;
      REWRITE_TAC[sha384_message_context;sha384_message_state;sha384_short_context] THEN
      REWRITE_TAC[LENGTH;num_of_bytelist;READ_MEMORY_BYTES_TRIVIAL;MULT_CLAUSES;DIV_0] THEN
      SUBGOAL_THEN `LENGTH(sha384_message_tail msg)=LENGTH(msg:byte list) MOD 128` ASSUME_TAC THENL
       [MESON_TAC[SHA384_MESSAGE_SPLIT];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHA384_READ_MESSAGE_PARTS) THEN go "bulk update" long]);;

let sha384_message_digest = new_definition
 `sha384_message_digest msg = list_of_seq
    (sha384_digest_octet (sha384_reference_final (sha384_message_state msg) (sha384_message_tail msg) (LENGTH msg DIV 128))) 48`;;

let CLIENT_SHA384_FINAL_MESSAGE_DIGEST =
  let required=concl CLIENT_SHA384_FINAL_FIPS_SUFFIX in
  let total=prove(`!msg:byte list. 128*(LENGTH msg DIV 128)+LENGTH(sha384_message_tail msg)=LENGTH msg`,
    GEN_TAC THEN REWRITE_TAC[sha384_message_tail;LENGTH_BYTELIST_OF_NUM] THEN
    MP_TAC(SPECL[`LENGTH(msg:byte list)`;`128`]DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC) in
  let base=REWRITE_RULE[total] (INST
     [`sha384_message_state msg`,`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)`;
      `sha384_message_tail msg`,`tail:byte list`;`LENGTH(msg:byte list) DIV 128`,`k:num`] (SPEC_ALL (ASSUME required))) in
  let guard,run=dest_imp(concl base) in
  let h,args=strip_comb run in
  let s,_=dest_abs(el 1 args) in
  let newpre=`\s. aligned_bytes_loaded s (word 0x45d274) client_sha384_final_mc /\ read PC s=word 0x45d274 /\
     aligned_bytes_loaded s (word 0x45cfc4) client_sha512_final_mc /\
     aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\
     aligned_bytes_loaded s (word 0x45d480) client_sha512_scalar_mc /\
     aligned_bytes_loaded s (word 0x45e2c0) client_sha512_hardware_mc /\
     read (memory :> bytes(word 0x2ff200,648)) s=sha512_constant_image /\
     read (memory :> bytes32(word 0x609528)) s=caps /\ read SP s=word_add sp (word 208) /\
     read X0 s=out /\ read X1 s=ctx /\ read X30 s=lr /\ sha384_message_context ctx msg s` in
  let post=`\s. read PC s=lr /\ read X0 s=word 1 /\ read SP s=word_add sp (word 208) /\
                  read (memory :> bytelist(out,48)) s=sha384_message_digest msg` in
  let goal=mk_imp(guard,list_mk_comb(h,[hd args;newpre;post;el 3 args])) in
  let imply pre post tac=prove(mk_forall(s,mk_imp(mk_comb(pre,s),mk_comb(post,s))),BETA_TAC THEN tac) in
  let start=imply newpre (el 1 args) (REWRITE_TAC[sha384_message_context] THEN MESON_TAC[]) in
  let finish=imply (el 2 args) post (REWRITE_TAC[sha384_message_digest] THEN MESON_TAC[SHA384_DIGEST_BUFFER]) in
  let bridge=MATCH_MP ENSURES_PREPOSTCONDITION_THM (CONJ start (CONJ finish (UNDISCH base))) in
  let result=GENL(frees goal)(DISCH guard bridge) in
  MP (DISCH required result) CLIENT_SHA384_FINAL_FIPS_SUFFIX;;
