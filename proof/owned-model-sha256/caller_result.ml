(* sp is the bottom of the 352-byte hash wrapper. Its caller stack starts
   at sp+352, and stores the digest at sp+384. cs is the compression scratch. *)
let owned_loader_sha_layout = new_definition
 `owned_loader_sha_layout cs sp owner expected out <=>
    owned_digest_layout cs sp owner 1192099840 (word_add sp(word 384)) /\
    nonoverlapping(cs,176)(word_add sp(word 352),192) /\
    nonoverlapping(out,56)(word_add sp(word 352),192) /\
    ALLPAIRS nonoverlapping [(cs,176);(sp,352);(word_add sp(word 352),192);(out,56)]
      [(word 0xb0ba00,1148);(expected,32);(owner,1192099840)]`;;

let owned_loader_apply case last =
  let pc=`0xb0ba00` and lp=`word_add sp(word 352):int64` and dst=`word_add sp(word 384):int64` in
  let n=`1192099840` and k=`18626560` in
  let calls=[
    SPECL [pc;lp;`owner:int64`;n] OWNED_LOADER_SHA_CALL;
    SPECL [`cs:int64`;`sp:int64`;dst;`owner:int64`;k;`word 0xb0bb8c:int64`;`msg:byte list`;
           `out:int64`;`expected:int64`] OWNED_DIGEST_BLOCK_BANKED;
    last] in
  let value=prove
   (`!p s st. read(memory :> bytes(p,32)) s=sha256_digest_num st <=>
              read(memory :> bytes256 p) s=word(sha256_digest_num st)`,
    REWRITE_TAC[OWNED_LOADER_BYTES_WORD;GSYM VAL_EQ;VAL_WORD;DIMINDEX_256] THEN
    SIMP_TAC[MOD_LT;(prove
     (`!st. sha256_digest_num st < 2 EXP 256`,REWRITE_TAC[FORALL_PAIR_THM;sha256_digest_num;VAL_BOUND_256]))]) in
  let lengths=map fst [OWNED_LOADER_EXEC;OWNED_DIGEST_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=[owned_loader_sha_layout;owned_digest_layout;owned_digest_images;ALL;ALLPAIRS;
    C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;value;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] @ candidate_compress_abi @ lengths in
  let reduce=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  let norm th=REWRITE_RULE rules (CONV_RULE reduce (REWRITE_RULE rules th)) in
  let call n th=let th=norm th in MP_TAC th THEN
    (if is_imp(concl th) then ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC)
       ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);ALL_TAC] else ALL_TAC) THEN
    ARM_BIGSTEP_TAC OWNED_LOADER_EXEC ("s"^string_of_int n) THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove(case,
   REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb0ba00) owned_loader_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths) THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MAP_EVERY (fun (n,th)->call n th) (zip (1--3) calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let OWNED_LOADER_SHA256_ACCEPT =
  let size=`word 1192099840:int64` in
  owned_loader_apply
   `!cs sp owner expected out lr msg.
     LENGTH msg=1192099840 /\ owned_loader_sha_layout cs sp owner expected out
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0xb0ba00) owned_loader_mc /\ owned_digest_images s /\
           read PC s=word 0xb0bb80 /\ read SP s=word_add sp(word 352) /\
           read X22 s=out /\ read X23 s=expected /\
           read(memory :> bytes64(word_add sp(word 360))) s=word 1192099840 /\
           read(memory :> bytes64(word_add sp(word 368))) s=owner /\
           read(memory :> bytes64(word_add sp(word 376))) s=word 1192099840 /\
           read(memory :> bytes64(word_add sp(word 488))) s=lr /\
           read(memory :> bytes(owner,1192099840)) s=num_of_bytelist msg /\
           read(memory :> bytes(expected,32)) s=sha256_digest_num(sha256_message_state sha256_standard_iv msg))
      (\s. read PC s=lr /\ read SP s=word_add sp(word 544) /\
           read(memory :> bytes64 out) s=word 1192099840 /\
           read(memory :> bytes64(word_add out(word 8))) s=owner /\
           read(memory :> bytes64(word_add out(word 16))) s=word 1192099840 /\
           read(memory :> bytes(word_add out(word 24),32)) s=sha256_digest_num(sha256_message_state sha256_standard_iv msg))
      (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(cs,176);memory :> bytes(sp,352);memory :> bytes(word_add sp(word 352),192);memory :> bytes(out,56)])`
   (SPECL [`0xb0ba00`;`word_add sp(word 352):int64`;`expected:int64`;`out:int64`;`owner:int64`;size;size;
           `lr:int64`;`word(sha256_digest_num(sha256_message_state sha256_standard_iv msg)):int256`]
     OWNED_LOADER_EQUAL_RETURN);;

(* This theorem has no agreement assumption. Its two PCs are the original
   aggregate publication block and the original allocation-clear block. *)
let OWNED_LOADER_SHA256_POLICY_DECISION =
  owned_loader_apply
   `!cs sp owner expected out msg approved.
     LENGTH msg=1192099840 /\ owned_loader_sha_layout cs sp owner expected out
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0xb0ba00) owned_loader_mc /\ owned_digest_images s /\
           read PC s=word 0xb0bb80 /\ read SP s=word_add sp(word 352) /\
           read X22 s=out /\ read X23 s=expected /\
           read(memory :> bytes64(word_add sp(word 360))) s=word 1192099840 /\
           read(memory :> bytes64(word_add sp(word 368))) s=owner /\
           read(memory :> bytes64(word_add sp(word 376))) s=word 1192099840 /\
           read(memory :> bytes(owner,1192099840)) s=num_of_bytelist msg /\
           read(memory :> bytes256 expected) s=approved)
      (\s. read PC s=(if word(sha256_digest_num(sha256_message_state sha256_standard_iv msg)):int256=approved
                      then word 0xb0bd90 else word 0xb0bdd4) /\
           read SP s=word_add sp(word 352) /\ read X22 s=out /\ read X23 s=expected /\
           read(memory :> bytes64(word_add sp(word 360))) s=word 1192099840 /\
           read(memory :> bytes64(word_add sp(word 368))) s=owner /\
           read(memory :> bytes64(word_add sp(word 376))) s=word 1192099840 /\
           read(memory :> bytes(word_add sp(word 384),32)) s=sha256_digest_num(sha256_message_state sha256_standard_iv msg) /\
           read(memory :> bytes256 expected) s=approved)
      (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(cs,176);memory :> bytes(sp,352);memory :> bytes(word_add sp(word 352),192);memory :> bytes(out,56)])`
   (SPECL [`0xb0ba00`;`word_add sp(word 352):int64`;`expected:int64`;
           `word(sha256_digest_num(sha256_message_state sha256_standard_iv msg)):int256`;`approved:int256`]
     OWNED_LOADER_DIGEST_DECISION);;

let OWNED_LOADER_SHA256_LAYOUT_WITNESS = prove
 (`owned_loader_sha_layout (word 0x70000000) (word 0x700000b0) (word 0x10000000)
                          (word 0x70010000) (word 0x70020000) /\
    ~owned_loader_sha_layout (word 0x70000000) (word 0x700000b0) (word 0x10000000)
                           (word 0x70000230) (word 0x70020000)`,
  REWRITE_TAC[owned_loader_sha_layout;owned_digest_layout;ALLPAIRS;ALL;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[]);;

(* Increasing memory addresses hold the digest hex string in its displayed
   order. HOL's bytes256 converts those octets to a little-endian word. *)
let OWNED_LOADER_RELEASE_CHECKPOINT =
  GENL [`cs:int64`;`sp:int64`;`owner:int64`;`expected:int64`;`out:int64`;`msg:byte list`]
   (SPECL [`cs:int64`;`sp:int64`;`owner:int64`;`expected:int64`;`out:int64`;`msg:byte list`;
           `word 0xe90518cf5371b6a41542676cd5251160326c439cd3bf9b702f6536d7f69340a7:int256`] OWNED_LOADER_SHA256_POLICY_DECISION);;
