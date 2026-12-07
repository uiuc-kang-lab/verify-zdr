(* Keep the caller's four live registers across the enclosing seal call. *)
let client_seal_caller_spills sp state dst receiver fp s =
 vsubst[sp,`sp:int64`;state,`state:int64`;dst,`dst:int64`;receiver,`recv:int64`;fp,`fp:int64`;s,`s:armstate`]
  `read(memory :> bytes64(word_add sp(word 104))) s=state /\ read(memory :> bytes64(word_add sp(word 96))) s=dst /\
   read(memory :> bytes64(word_add sp(word 88))) s=recv /\ read(memory :> bytes64(word_add sp(word 16))) s=fp`;;

let client_seal_add_state theorem before after =
 let pre,body=dest_imp(concl(SPEC_ALL theorem)) in
 let h,args=strip_comb body in
 let extend tm predicate=let s,b=dest_abs tm in mk_abs(s,mk_conj(b,predicate s)) in
 mk_imp(pre,list_mk_comb(h,[hd args;extend(el 1 args)before;extend(el 2 args)after;last args]));;

let CLIENT_SEAL_SET_CALL_WRITER_SPILLS =
 let pre s=vsubst[s,`s:armstate`] `read X19 s=state /\ read X20 s=dst /\ read X21 s=receiver /\ read X29 s=fp` in
 let post=client_seal_caller_spills `sp:int64` `state:int64` `dst:int64` `receiver:int64` `fp:int64` in
 GEN_ALL(prove(client_seal_add_state CLIENT_SEAL_SET_CALL pre post,
  REWRITE_TAC[ALL;ALLPAIRS;C_ARGUMENTS] THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_WRITER_SEAL_EXEC (1--19)));;

let CANDIDATE_CLIENT_WRITER_SNOW_LIVE_CALL =
 let asp=`asp:int64` and sp=`word_add asp(word 112):int64` and pc=`0x3849a4` in
 let at n=vsubst[mk_small_numeral(112+n),`n:num`] `word_add asp(word n):int64` in
 let state=`state:int64` and dst=`dst:int64` and obj=`obj:int64` and recvr=`receiver:int64`
 and tbl=`word 0x5f0d50:int64` and setter=`word 0x514518:int64` in
 let sub=[`0x5138c8`,`pc:num`;asp,`sp:int64`;tbl,`table:int64`;setter,`setter:int64`;at 112,`key:int64`;
  `word 0:int64`,`nonce:int64`;at 48,`ad:int64`;`word 32:int64`,`adlen:int64`;at 303,`msg:int64`;
  `word 0:int64`,`msglen:int64`;at 208,`out:int64`;`word 16:int64`,`cap:int64`;
  `word(0x3849a4+276):int64`,`lr:int64`;at 304,`fp:int64`] in
 let s0 s=vsubst[s,`s:armstate`] `read X19 s=state /\ read X20 s=dst` in
 let endreg s=mk_conj(client_seal_caller_spills asp state dst recvr (at 304) s,
   vsubst[s,`s:armstate`] `read X20 s=word 0 /\ read X25 s=obj /\ read X28 s=word 0x514518`) in
 let seq=[SPECL[pc;sp;recvr;`key:int256`]CLIENT_NOISE_WRITER_SEAL_CALL;INST sub(SPEC_ALL CLIENT_SEAL_SET_CALL_WRITER_SPILLS);
          SPECL[`0x514518`;obj;at 112;`key:int256`;`word(0x5138c8+76):int64`]CLIENT_SNOW_CIPHER_SET;
          SPECL[`0x5138c8`;obj;tbl;`word 0x5149b8:int64`;`word 0:int64`;at 48;`word 32:int64`;at 303;
                `word 0:int64`;at 208;`word 16:int64`]CLIENT_SEAL_ENCRYPT_CALL] in
 let rules=fst CLIENT_NOISE_WRITER_EXEC::client_seal_rules in
 let call n t=let h=REWRITE_RULE rules(CONV_RULE client_seal_red(REWRITE_RULE rules t)) in
   MP_TAC h THEN (if is_imp(concl h) then ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ALL_TAC] else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 GEN_ALL(prove(client_seal_add_state CANDIDATE_CLIENT_WRITER_SNOW_ENCRYPT_CALL s0 endreg,
  REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY (fun(n,t)->call n t)(zip ["s1";"s2";"s3";"s4"] seq) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
