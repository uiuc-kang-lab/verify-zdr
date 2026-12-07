(* The selected reader calls its concrete open adapter with BL. It branches
   away on false and separately requires the returned plaintext length zero. *)
let CLIENT_READER_CALLS_OPEN = prove
 (`!pc. ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_read_second_mc /\ read PC s=word(pc+584))
     (\s. read PC s=word(pc+1635384) /\ read X30 s=word(pc+588))
     (MAYCHANGE [PC;X30] ,, MAYCHANGE [events])`,
  GEN_TAC THEN ARM_SIM_TAC CLIENT_SECOND_READ_EXEC [1]);;

let CLIENT_READER_OPEN_BRANCH = prove
 (`!pc ok. ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_read_second_mc /\ read PC s=word(pc+588) /\
          read X0 s=word(bitval ok) /\ (ok ==> read X1 s=word 0))
     (\s. read PC s=(if ok then word(pc+600) else word(pc+1000)))
     (MAYCHANGE [PC] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES;SOME_FLAGS] THENL
  [ARM_SIM_TAC CLIENT_SECOND_READ_EXEC (1--3);ARM_SIM_TAC CLIENT_SECOND_READ_EXEC (1--2)]);;

let CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH =
 let rbase=`0x384398` and resume=`word 0x3845e4:int64` in
 let ok=`snow_handshake_tag k (word 0) lo hi=(expected:int128)` in
 let ent=SPEC rbase CLIENT_READER_CALLS_OPEN and jump=SPECL[rbase;ok] CLIENT_READER_OPEN_BRANCH in
 let opened=INST[resume,`lr:int64`] (SPEC_ALL CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT) in
 let gs,ens=dest_imp(concl opened) in
 let head,a=strip_comb ens in let s,start=dest_abs(el 1 a) and _,stop=dest_abs(el 2 a) in
 let code=vsubst[s,`s:armstate`] `aligned_bytes_loaded s (word 0x384398) client_read_second_mc` in
 let inpc=mk_eq(mk_comb(`read PC:armstate->int64`,s),`word 0x5137d0:int64`) in
 let link=mk_eq(mk_comb(`read X30:armstate->int64`,s),resume) in
 let newpc=vsubst[s,`s:armstate`] `read PC s=word 0x3845e0` in
 let destpc=vsubst[s,`s:armstate`;ok,`ok:bool`]
    `read PC s=(if ok then word 0x3845f0 else word 0x384780)` in
 let pre=mk_abs(s,list_mk_conj(code::newpc::subtract(conjuncts start)[inpc;link])) in
 let after=mk_abs(s,mk_conj(destpc,list_mk_conj(tl(conjuncts stop)))) in
 let layout=`ALLPAIRS nonoverlapping [(stack:int64,1184);(obj:int64,32)] [(word 0x384398,1548)]` in
 let rules=[client_open_images;client_snow_decrypt_images;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;fst CLIENT_SECOND_READ_EXEC;ALLPAIRS;ALL;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
 let call n th=let c=REWRITE_RULE rules(CONV_RULE client_seal_red(REWRITE_RULE rules th)) in MP_TAC c THEN
  (if is_imp(concl c) then ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] else ALL_TAC) THEN
  ARM_BIGSTEP_TAC CLIENT_SECOND_READ_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 GEN_ALL(prove(mk_imp(mk_conj(gs,layout),list_mk_comb(head,[hd a;pre;after;el 3 a])),
  REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x384398) client_read_second_mc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  call "s1" ent THEN call "s2" opened THEN call "s3" jump THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

(* The memory preconditions of the reader-to-verdict theorem are simultaneously
   satisfiable at ordinary disjoint byte buffers in the ARM address space. *)
let CLIENT_SECOND_READ_OPEN_GEOMETRY =
 let g,_=dest_imp(concl(SPEC_ALL CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH)) in
 let fixed=[`word 0x4000000:int64`,`stack:int64`;`word 0x5000000:int64`,`obj:int64`;
   `word 0x6000000:int64`,`receiver:int64`;`word 0x7000000:int64`,`key:int64`;
   `word 0x8000000:int64`,`ad:int64`;`word 0x9000000:int64`,`tag:int64`] in
 prove(vsubst fixed g,REWRITE_TAC[client_open_regions;APPEND;ALLPAIRS;ALL;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
