(* Eliminate the callee-saved register ghosts so a caller can carry its own
   live registers across the linked result call using the ABI frame. *)
let CANDIDATE_SHA256_RESULT_MESSAGE_ABI =
  let broad = REWRITE_RULE[sha256_result_returned] (SPEC_ALL CANDIDATE_SHA256_RESULT_MESSAGE) in
  let guard,old = dest_imp(concl broad) in
  let head,args = strip_comb old in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let saved = ["fp",`X29`;"r23",`X23`;"r22",`X22`;"r21",`X21`;"r20",`X20`;"r19",`X19`] in
  let forget pred =
    let s,b = dest_abs pred in
    let reads = map (fun (_,r) -> list_mk_icomb "read" [r;s]) saved in
    mk_abs(s,list_mk_conj(filter (fun t -> not(is_eq t && mem(lhs t) reads)) (conjuncts b))) in
  let narrow = `MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(out,32);
                 memory :> bytes(sp,256);memory :> bytes(cs,176)]` in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[step;forget pre;forget post;narrow])),
    DISCH_TAC THEN REWRITE_TAC candidate_compress_abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,r) -> ENSURES_PRESERVED_TAC name r) saved THEN
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN
    BETA_TAC THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
     [REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC(MP broad (ASSUME guard))]));;

(* At the Hash::hash direct call the result destination is the first 32
   bytes of the adapter's own frame; ms is the compression stack pointer. *)
let CANDIDATE_HASH_RESULT_MESSAGE_NATIVE =
  let at = CONV_RULE (DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_ADD_CONV)) o
           REWRITE_RULE[GSYM WORD_ADD_ASSOC] in
  let th = at(INST [`0xb42850`,`pc:num`;`word_add ms (word 176):int64`,`sp:int64`;
                    `ms:int64`,`cs:int64`;`word_add ms (word 432):int64`,`out:int64`;
                    `word 0xb0eccc:int64`,`lr:int64`] (SPEC_ALL CANDIDATE_SHA256_RESULT_MESSAGE_ABI)) in
  let guard = `aligned 16 (ms:int64) /\ val ms + 528 < 2 EXP 64 /\ val obj + 105 < 2 EXP 64 /\
      nonoverlapping (ms,528) (obj,105) /\
      ALLPAIRS nonoverlapping [(ms,528);(obj,105)]
       [(word 0xb42850,492);(word 0xb4787c,7880);(word 0xb8d3b0,128);
        (word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)] /\
      LENGTH (prefix:byte list) = 64*k /\ LENGTH (tail:byte list) < 64` in
  GEN_ALL(prove(mk_imp(guard,snd(dest_imp(concl th))),
    REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN MATCH_MP_TAC th THEN
    REWRITE_TAC[sha256_result_layout;ALLPAIRS;ALL] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE
     (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC)));;
