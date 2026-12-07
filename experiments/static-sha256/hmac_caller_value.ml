(* Native HMAC entry through both hash calls, both pad wipes and return.
   The only hash contracts requested are the two concrete input pairs. *)
let CANDIDATE_HMAC_PAD_ROUNDTRIP = prove
 (`!k b. num_of_bytelist(bytelist_of_num 64 (candidate_hmac_pad k b)) = candidate_hmac_pad k b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM;candidate_hmac_pad] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[ARITH_RULE `256 EXP 64 = 2 EXP 512`;GSYM DIMINDEX_512;VAL_BOUND]);;
let SHA256_DIGEST_ROUNDTRIP = prove
 (`!v. num_of_bytelist(bytelist_of_num 32 (sha256_digest_num v)) = sha256_digest_num v`,
  REWRITE_TAC[FORALL_PAIR_THM;NUM_OF_BYTELIST_OF_NUM;sha256_digest_num] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[ARITH_RULE `256 EXP 32 = 2 EXP 256`;GSYM DIMINDEX_256;VAL_BOUND]);;

let CANDIDATE_HMAC_CALLER_DIGEST =
  let pad = `(\(k:int256) (b:byte). bytelist_of_num 64 (candidate_hmac_pad k b))` in
  let digest = `(\left right. sha256_digest_num (sha256_message_state sha256_standard_iv (APPEND left right)))` in
  let inst tm = rhs(concl (DEPTH_CONV BETA_CONV (vsubst
                    [pad,`pad:int256->byte->byte list`; digest,`digest:byte list->byte list->num`;
                     candidate_hmac_hash_offset,`hashpc:num`;
                     candidate_hmac_clear_offset,`helper:num`] tm))) in
  let val32 = WORD_REDUCE_CONV `val(word 32:int64)` in
  let abi = candidate_compress_abi in
  let local_frame = `MAYCHANGE [SP; X19; X20; X29; X30] ,,
                     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                     MAYCHANGE [memory :> bytes(sp,192)]` in
  let protected = inst
    `aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
     read SP s = sp /\ read X29 s = word_add sp (word 160) /\
     read X19 s = receiver /\ read X20 s = result /\
     read (memory :> bytes64(word_add sp (word 160))) s = fp /\
     read (memory :> bytes64(word_add sp (word 168))) s = lr /\
     read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
     read (memory :> bytes64(word_add sp (word 184))) s = x19` in
  let live extra = mk_abs(`s:armstate`,mk_conj(protected,inst extra)) in
  let apply th =
    MP_TAC (REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC
      (map (fun ex -> CONJ (fst ex) TRUTH) [CANDIDATE_HMAC_EXEC;CLEAR_BYTES_EXEC])
      "s0" "s1" THEN ASM_REWRITE_TAC[CANDIDATE_HMAC_PAD_ROUNDTRIP;SHA256_DIGEST_ROUNDTRIP;noise_hmac_sha256;
        LET_DEF;LET_END_DEF;val32] in
  let local th =
    let frame = rand(concl th) in
    let below = prove(vsubst [frame,`C:armstate->armstate->bool`; local_frame,`large:armstate->armstate->bool`] `(C:armstate->armstate->bool) subsumed large`,
                      REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC) in
    USE_THEN "domain" (fun stable ->
      apply (BETA_RULE (MATCH_MP CANDIDATE_HMAC_STABLE_FRAME_RULE
        (CONJ stable (CONJ below th))))) in
  let hash args =
    USE_THEN "hash" (fun th -> apply (REWRITE_RULE[] (SPECL (map inst args) th))) in
  prove
   (inst `!pc sp result receiver key data len fp lr x19 x20 hs ns hd nd ms mn H k msg.
     (aligned 16 sp /\ val sp + 192 < 2 EXP 64 /\ val len = LENGTH msg /\
      ALLPAIRS nonoverlapping [(sp,192); (result,32); (hs,ns); (hd,nd); (ms,mn)]
        [(word pc,284); (word(pc + helper),24);
         (word(pc + hashpc),272)] /\
      ALLPAIRS nonoverlapping [(sp,192)] [(result,32); (hs,ns); (hd,nd); (ms,mn);
                                             (key,32); (data,val len); (receiver,56)] /\
      ALLPAIRS nonoverlapping [(result,32)] [(hs,ns); (hd,nd); (ms,mn); (receiver,56)]) /\
     (!s s'. H s /\
             (MAYCHANGE [SP; X19; X20; X29; X30] ,,
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(sp,192)]) s s' ==> H s') /\
     (!left right n dst ret lmsg rmsg.
        ((left = sp /\ right = data /\ n = len /\
          dst = word_add sp (word 128) /\ ret = word(pc + 88) /\
          lmsg = (pad:int256->byte->byte list) k (word 0x36) /\ rmsg = msg) \/
         (left = word_add sp (word 64) /\ right = word_add sp (word 128) /\
          n = word 32 /\ dst = result /\ ret = word(pc + 116) /\
          lmsg = (pad:int256->byte->byte list) k (word 0x5c) /\ rmsg = bytelist_of_num 32 ((digest:byte list->byte list->num) ((pad:int256->byte->byte list) k (word 0x36)) msg)))
        ==> ensures arm
          (\s. H s /\ read PC s = word(pc + hashpc) /\
               read SP s = sp /\ read X30 s = ret /\ read X8 s = dst /\
               C_ARGUMENTS [receiver;left;word 64;right;n] s /\
               read (memory :> bytes(left,64)) s = num_of_bytelist lmsg /\
               read (memory :> bytes(right,val n)) s = num_of_bytelist rmsg)
          (\s. H s /\ read PC s = ret /\ read (memory :> bytes(dst,32)) s = digest lmsg rmsg)
          (MAYCHANGE [X18; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(dst,32); memory :> bytes(hs,ns);
                      memory :> bytes(hd,nd); memory :> bytes(ms,mn)]))
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
            H s /\ read SP s = word_add sp (word 192) /\
            C_ARGUMENTS [result;receiver;key;data;len] s /\
            read (memory :> bytes(key,32)) s = val k /\
            read (memory :> bytes(data,val len)) s = num_of_bytelist msg /\
            read X29 s = fp /\ read X30 s = lr /\
            read X19 s = x19 /\ read X20 s = x20)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
            read X19 s = x19 /\ read X20 s = x20 /\ read X29 s = fp /\ read X30 s = lr /\
            read (memory :> bytes(result,32)) s = noise_hmac_sha256 k msg /\
            read (memory :> bytes(sp,64)) s = 0 /\
            read (memory :> bytes(word_add sp (word 64),64)) s = 0 /\
            read (memory :> bytes256(word_add sp (word 128))) s = word 0)
       (MAYCHANGE [SP; X18; X19; X20; X29; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,192); memory :> bytes(result,32);
                   memory :> bytes(hs,ns); memory :> bytes(hd,nd); memory :> bytes(ms,mn)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "domain") (LABEL_TAC "hash"))) THEN
    REWRITE_TAC abi THEN
    ENSURES_SEQUENCE_TAC (inst `pc + hashpc`) (live
     `H s /\ read X30 s = word(pc + 88) /\ read X8 s = word_add sp (word 128) /\
      C_ARGUMENTS [receiver;sp;word 64;data;len] s /\
      read (memory :> bytes(sp,64)) s = candidate_hmac_pad k (word 0x36) /\
      read (memory :> bytes(word_add sp (word 64),64)) s = candidate_hmac_pad k (word 0x5c) /\
      read (memory :> bytes(data,val len)) s = num_of_bytelist msg`) THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`;`result:int64`;`receiver:int64`;`key:int64`;
                    `data:int64`;`len:int64`;`fp:int64`;`lr:int64`;`x19:int64`;`x20:int64`;`k:int256`]
             CANDIDATE_HMAC_FIRST_HASH_PAD_VALUES) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC); DISCH_THEN local]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 88` (live `H s /\
      read (memory :> bytes(word_add sp (word 64),64)) s = candidate_hmac_pad k (word 0x5c) /\
      read (memory :> bytes(word_add sp (word 128),32)) s = (digest:byte list->byte list->num) ((pad:int256->byte->byte list) k (word 0x36)) msg`) THEN
    CONJ_TAC THENL [hash [`sp:int64`;`data:int64`;`len:int64`;
                          `word_add sp (word 128):int64`;`word(pc + 88):int64`;`pad (k:int256) (word 0x36:byte):byte list`;`msg:byte list`]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC (inst `pc + hashpc`) (live
     `H s /\ read X30 s = word(pc + 116) /\ read X8 s = result /\
      C_ARGUMENTS [receiver;word_add sp (word 64);word 64;word_add sp (word 128);word 32] s /\
      read (memory :> bytes(word_add sp (word 64),64)) s = candidate_hmac_pad k (word 0x5c) /\
      read (memory :> bytes(word_add sp (word 128),32)) s = (digest:byte list->byte list->num) ((pad:int256->byte->byte list) k (word 0x36)) msg`) THEN
    CONJ_TAC THENL [local (SPECL [`pc:num`;`sp:int64`;`result:int64`;`receiver:int64`;`k:int256`;
        inst `(digest:byte list->byte list->num) (pad (k:int256) (word 0x36:byte)) msg`] CANDIDATE_HMAC_SECOND_HASH_PAD_VALUES); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 116` (live `H s /\ read (memory :> bytes(result,32)) s = noise_hmac_sha256 k msg`) THEN
    CONJ_TAC THENL [hash [`word_add sp (word 64):int64`;`word_add sp (word 128):int64`;
                          `word 32:int64`;`result:int64`;`word(pc + 116):int64`;`pad (k:int256) (word 0x5c:byte):byte list`;
                          `bytelist_of_num 32 ((digest:byte list->byte list->num) (pad (k:int256) (word 0x36:byte)) msg)`]; ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`;`sp:int64`;`lr:int64`;`fp:int64`;
                  `x19:int64`;`x20:int64`] CANDIDATE_HMAC_POSTHASH_RESTORE_PADS_ZERO) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
                    DISCH_THEN apply]);;
