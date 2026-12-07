(* Before writing the 128-bit length, SHA512_Final calls the selected libc
   memset even when no zero bytes remain. Track the prefix across this call. *)
let SHA384_PAD_ENTRY_LOADED = REWRITE_RULE[ADD_CLAUSES]
  (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_final_mc client_sha512_pad_entry_mc 0);;
let SHA384_PAD_LAST_LOADED = CONV_RULE NUM_REDUCE_CONV
  (SPEC `0x45cfc4` (GEN `pc:num` (SPEC_ALL
    (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_final_mc sha512_pad_end_mc 92))));;

let SHA384_PAD_LONG_LOADED = CONV_RULE NUM_REDUCE_CONV
  (SPEC `0x45cfc4` (GEN `pc:num` (SPEC_ALL
    (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_final_mc sha512_pad_long_mc 52))));;

let sha384_final_abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
                        MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS];;
let SHA384_FINAL_MARKED_PREFIX =
  let stable =
   `aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\
     read SP s=sp /\ read X19 s=out /\ read X20 s=ctx /\ read X21 s=word_add ctx (word 80) /\
     read (memory :> bytes64(word_add sp (word 8))) s=lr /\
     read (memory :> bytes(word_add ctx (word 80),u)) s=prefix /\
     read (memory :> bytes8(word_add ctx (word(80+u)))) s=word 128` in
  let statement =
   `!sp ctx out lr u prefix. u<128 /\ aligned 16 sp /\ val ctx+216<2 EXP 64 /\
     ALLPAIRS nonoverlapping [(sp,48);(ctx,216)] [(word 0x45cfc4,688);(word 0x56c480,260)] /\
     nonoverlapping (sp,48) (ctx,216) ==>
     ensures arm
      (\s. aligned_bytes_loaded s (word 0x45cfc4) client_sha512_final_mc /\ read PC s=word 0x45cfc4 /\
           aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\ read SP s=word_add sp (word 48) /\
           read X0 s=out /\ read X1 s=ctx /\ read X30 s=lr /\
           read (memory :> bytes32(word_add ctx (word 208))) s=word u /\
           read (memory :> bytes(word_add ctx (word 80),u)) s=prefix)
      (\s. read PC s=word(if u<112 then 0x45d034 else 0x45d00c) /\ invariant s /\
           read (memory :> bytes(word_add ctx (word 80),if u<112 then 112 else 128)) s=sha384_marked prefix u)
      (MAYCHANGE [SP;X19;X20;X21;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,48);memory :> bytes(word_add ctx (word(80+u)),(if u<112 then 112 else 128)-u)])` in
  let commit n extra tac =
    ENSURES_SEQUENCE_TAC (mk_small_numeral n) (mk_abs(`s:armstate`,mk_conj(stable,extra))) THEN
    CONJ_TAC THENL [tac;ALL_TAC] in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `80+(u+1)=81+u /\ 128-(u+1)=127-u`] in
  let code = map (fun size -> CONJ size TRUTH) [client_sha512_pad_size;client_clear_size] in
  let go theorem = MP_TAC (REWRITE_RULE sha384_final_abi theorem) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;ASM_ARITH_TAC];ALL_TAC] THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC code "s0" "s1" THEN ASM_SIMP_TAC(SHA384_PAD_LAST_LOADED::SHA384_PAD_LONG_LOADED::SHA384_PAD_ENTRY_LOADED::norm) in
  let num th=CONV_RULE NUM_REDUCE_CONV th in
  let entry=SPECL[`0x45cfc4`;`out:int64`;`ctx:int64`;`sp:int64`;`lr:int64`;`u:num`] CLIENT_SHA512_PAD_ENTRY in
  let run short cap =
    let start,ret,bound = if short then (0x45d020,0x45d034,112) else (0x45cff8,0x45d00c,128) in
    let count=vsubst[mk_small_numeral bound,`n:num`]`n-(u+1)` in
    let callee_return=mk_comb(`word:num->int64`,mk_small_numeral ret) in
    let setup=SPECL[mk_small_numeral start;`word_add ctx (word 80):int64`;if short then `u+1` else `u:num`]
      (if short then CLIENT_SHA512_PAD_LAST_ZERO_CALL else CLIENT_SHA512_PAD_LONG_ZERO_CALL) in
    let clear=SPECL[count;`0x56c480`;`word_add ctx (word(81+u)):int64`;callee_return] CLIENT_MEMSET_BOUNDED_ZERO in
    let args=vsubst[count,`count:num`;callee_return,`ret:int64`]
      `read X0 s=word_add ctx (word(81+u)) /\ read X1 s=word 0 /\ read X2 s=word count /\ read X30 s=ret` in
    REWRITE_TAC[cap] THEN
    commit start `read X8 s=word(u+1) /\ read X9 s=word u` (go(num(REWRITE_RULE[cap] entry))) THEN
    commit 0x56c480 args (go(num setup)) THEN go(num clear) THEN
    MATCH_MP_TAC SHA384_PAD_MARKED_VALUE THEN RULE_ASSUM_TAC(REWRITE_RULE norm) THEN ASM_REWRITE_TAC norm in
  let vars,body=strip_forall statement in
  let goal=list_mk_forall(vars,vsubst[mk_abs(`s:armstate`,stable),`invariant:armstate->bool`] body) in
  prove(goal,
    REPEAT GEN_TAC THEN REWRITE_TAC(ALL::ALLPAIRS::sha384_final_abi) THEN STRIP_TAC THEN
    ASM_CASES_TAC `u<112` THENL [run true (ASSUME `u<112`);run false (ASSUME `~(u<112)`)]);;

(* A tail of at least 112 bytes consumed its 0x80 in the preceding block.
   After that compression returns, the native code resets the offset and
   clears all 112 bytes ahead of the final length. *)
let SHA384_PAD_RESET_LOADED = CONV_RULE NUM_REDUCE_CONV
  (SPEC `0x45cfc4` (GEN `pc:num` (SPEC_ALL
    (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_final_mc sha512_pad_reset_mc 88))));;

let SHA384_FINAL_SECOND_ZERO = prove
 (`!buf. nonoverlapping (buf,112) (word 0x45cfc4,688) /\ nonoverlapping (buf,112) (word 0x56c480,260)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word 0x45cfc4) client_sha512_final_mc /\ read PC s=word 0x45d01c /\
         aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\ read X21 s=buf)
    (\s. read PC s=word 0x45d034 /\ read (memory :> bytes(buf,112)) s=0)
    (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(buf,112)])`,
  let code=map (fun size -> CONJ size TRUTH) [client_sha512_pad_size;client_clear_size] in
  let go th = MP_TAC(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE(WORD_ADD_0::sha384_final_abi) th)) THEN
    TRY(ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC]) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC code "s0" "s1" THEN
    ASM_SIMP_TAC[SHA384_PAD_RESET_LOADED;SHA384_PAD_LAST_LOADED;WORD_ADD_0] in
  REPEAT GEN_TAC THEN REWRITE_TAC sha384_final_abi THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `0x45d020`
    `\s:armstate. aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\ read X8 s=word 0 /\ read X21 s=buf` THEN
  CONJ_TAC THENL [go(SPEC `0x45d01c` CLIENT_SHA512_PAD_SECOND_BLOCK);ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `0x56c480`
    `\s:armstate. aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\ read X0 s=buf /\
         read X1 s=word 0 /\ read X2 s=word 112 /\ read X30 s=word 0x45d034` THEN
  CONJ_TAC THENL
   [go(SPECL[`0x45d020`;`buf:int64`;`0`] CLIENT_SHA512_PAD_LAST_ZERO_CALL);
    go(SPECL[`112`;`0x56c480`;`buf:int64`;`word 0x45d034:int64`] CLIENT_MEMSET_BOUNDED_ZERO)]);;

(* The final native block's first 112 bytes are either a marked suffix or
   all zeros after the preceding block has already consumed the marker. *)
let SHA384_FINAL_TRAILER_BLOCK = prove
 (`!ctx hi lo prefix. val ctx+216<2 EXP 64 /\ nonoverlapping (ctx,216) (word 0x45cfc4,688) ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word 0x45cfc4) client_sha512_final_mc /\ read PC s=word 0x45d034 /\
           read X20 s=ctx /\ read X21 s=word_add ctx (word 80) /\
           read (memory :> bytes64(word_add ctx (word 64))) s=lo /\
           read (memory :> bytes64(word_add ctx (word 72))) s=hi /\
           read (memory :> bytes(word_add ctx (word 80),112)) s=prefix)
      (\s. read PC s=word 0x45d480 /\ read X30 s=word 0x45d054 /\ read X0 s=ctx /\
           read X1 s=word_add ctx (word 80) /\ read X2 s=word 1 /\
           sha512_input_at (word_add ctx (word 80)) (sha512_packed_msg(sha384_final_block prefix hi lo)) s)
      (MAYCHANGE [PC;X0;X1;X2;X8;X9;X30] ,,
       MAYCHANGE [memory :> bytes(word_add ctx (word 192),16)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL[`0x45cfc4`;`ctx:int64`;`hi:int64`;`lo:int64`]
     CLIENT_SHA384_LENGTH_CALL)) THEN ASM_REWRITE_TAC[] THEN
  ARM_ENSURES_SUBLEMMA_TAC (CONJ client_sha512_pad_size TRUTH) "s0" "s1" THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SHA512_PACKED_INPUT THEN MATCH_MP_TAC SHA384_FINAL_BLOCK_VALUE THEN
  ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH]);;

let sha384_first_block = new_definition
 `sha384_first_block prefix u hi lo =
    if u<112 then sha384_final_block (sha384_marked prefix u) hi lo else sha384_marked prefix u`;;
let SHA384_PAD_FIRST_LOADED = CONV_RULE NUM_REDUCE_CONV
  (SPEC `0x45cfc4` (GEN `pc:num` (SPEC_ALL
    (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_final_mc sha512_pad_first_mc 72))));;

let SHA384_FINAL_FIRST_COMPRESS = prove
 (`!sp ctx out lr u prefix hi lo.
    u<128 /\ aligned 16 sp /\ val ctx+216<2 EXP 64 /\ nonoverlapping (sp,48) (ctx,216) /\
    ALLPAIRS nonoverlapping [(sp,48);(ctx,216)] [(word 0x45cfc4,688);(word 0x56c480,260)] ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word 0x45cfc4) client_sha512_final_mc /\ read PC s=word 0x45cfc4 /\
          aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\ read SP s=word_add sp (word 48) /\
          read X0 s=out /\ read X1 s=ctx /\ read X30 s=lr /\
          read (memory :> bytes32(word_add ctx (word 208))) s=word u /\
          read (memory :> bytes64(word_add ctx (word 64))) s=lo /\ read (memory :> bytes64(word_add ctx (word 72))) s=hi /\
          read (memory :> bytes(word_add ctx (word 80),u)) s=prefix)
     (\s. read PC s=word 0x45d480 /\ read X30 s=word(if u<112 then 0x45d054 else 0x45d01c) /\
          read X0 s=ctx /\ read X1 s=word_add ctx (word 80) /\ read X2 s=word 1 /\
          read X19 s=out /\ read X20 s=ctx /\ read X21 s=word_add ctx (word 80) /\ read SP s=sp /\
          read (memory :> bytes64(word_add sp (word 8))) s=lr /\
          sha512_input_at (word_add ctx (word 80)) (sha512_packed_msg(sha384_first_block prefix u hi lo)) s)
     (MAYCHANGE [SP;X19;X20;X21;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(sp,48);memory :> bytes(word_add ctx (word 80),128)])`,
  let common=`read X19 s=out /\ read X20 s=ctx /\ read X21 s=word_add ctx (word 80) /\
     read SP s=sp /\ read (memory :> bytes64(word_add sp (word 8))) s=lr /\
     read (memory :> bytes64(word_add ctx (word 64))) s=lo /\
     read (memory :> bytes64(word_add ctx (word 72))) s=hi` in
  let entry=SPEC_ALL SHA384_FINAL_MARKED_PREFIX in
  let trailer=SPECL[`ctx:int64`;`hi:int64`;`lo:int64`;`sha384_marked prefix u`] SHA384_FINAL_TRAILER_BLOCK in
  let first=SPECL[`0x45d00c`;`ctx:int64`] CLIENT_SHA512_PAD_FIRST_BLOCK_CALL in
  let go th=MP_TAC(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE(ALL::ALLPAIRS::sha384_final_abi) th)) THEN
    TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;ASM_ARITH_TAC];ALL_TAC]) THEN
    ARM_ENSURES_SUBLEMMA_TAC (CONJ client_sha512_pad_size TRUTH) "s0" "s1" THEN
    ASM_SIMP_TAC[SHA384_PAD_FIRST_LOADED] in
  let branch short cap =
    let pc,len=if short then (0x45d034,112) else (0x45d00c,128) in
    let buffer=vsubst[mk_small_numeral len,`len:num`]
      `read (memory :> bytes(word_add ctx (word 80),len)) s=sha384_marked prefix u` in
    REWRITE_TAC[sha384_first_block;cap] THEN
    ENSURES_SEQUENCE_TAC (mk_small_numeral pc) (mk_abs(`s:armstate`,mk_conj(common,buffer))) THEN
    CONJ_TAC THENL [go(REWRITE_RULE[cap]entry); if short then go trailer else
       go first THEN MATCH_MP_TAC SHA512_PACKED_INPUT THEN FIRST_ASSUM ACCEPT_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC(ALL::ALLPAIRS::sha384_final_abi) THEN STRIP_TAC THEN
  ASM_CASES_TAC `u<112` THENL [branch true (ASSUME `u<112`);branch false (ASSUME `~(u<112)`)]);;
