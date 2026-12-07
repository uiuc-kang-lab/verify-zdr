(* Exact 1 through 63 byte cleanup on the linked generic StreamCipherCoreWrapper.
   The 16-, 4-, and 1-byte paths produce XOR of the original destination and cache. *)
let chacha20_stream_tail_spec =
 `!pc core dst prefix len n plain key.
    word_and (len:int64) (word 63) = word n /\
    nonoverlapping (dst,n) (word pc,908) /\ nonoverlapping (dst,n) (core,129)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) stream_tail_apply_mc /\ read PC s=word(pc+440) /\
          read X19 s=core /\ read X20 s=word_sub dst prefix /\ read X21 s=len /\
          read X22 s=word n /\ read X23 s=prefix /\ chacha20_stream_bytes dst n plain s /\
          chacha20_stream_bytes (word_add core (word 64)) n key s)
     (\s. read PC s=word(pc+880) /\ read X22 s=word n /\
          chacha20_stream_bytes dst n (\j. word_xor (plain j) (key j)) s)
     (MAYCHANGE [PC;X8;X9;X10;X11;X12] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(dst,n)] ,, MAYCHANGE [events])`;;

let chacha20_tail_case n =
  let toword k=mk_comb(`word:num->int64`,mk_small_numeral k) in
  let at base offset = if offset=0 then base else mk_binop `word_add:int64->int64->int64` base (toword offset) in
  let claim = let vs,body=strip_forall chacha20_stream_tail_spec in
    list_mk_forall(filter ((<>) `n:num`) vs,vsubst[mk_small_numeral n,`n:num`] body) in
  let consts=[WORD_ADD_0;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let normalize th=CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE consts th) in
  let setup mask =
    let andmask k = mk_binop `word_and:int64->int64->int64` k (toword mask) in
    let ident=prove(mk_eq(andmask `len:int64`,andmask `word_and len (word 63):int64`),
      REWRITE_TAC[GSYM WORD_AND_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REFL_TAC) in
    SUBGOAL_THEN (mk_eq(andmask `len:int64`,toword(n land mask))) ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ident] THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] in
  let chunk_sizes = List.init (n/16*2) (fun j -> j*8,3) @ List.init (n mod 16/4) (fun j -> n/16*16+j*4,2) in
  let merge (offset,k) core =
    let addr=if core then at `core:int64` (64+offset) else at `dst:int64` offset in
    let template=if k=3 then `read (memory :> bytes64 a) s0` else `read (memory :> bytes32 a) s0` in
    let th=normalize(READ_MEMORY_MERGE_CONV k (vsubst[addr,`a:int64`] template)) in
    MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_TAC in
  let rec step i (asl,w as goal) =
    let state=rand w in
    let current=mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,`PC`),state) in
    let th=find (fun th->is_eq(concl th) && lhs(concl th)=current) (map snd asl) in
    if rhs(concl th) = `word(pc+880):int64` then ALL_TAC goal
    else if i>150 then failwith "ChaCha tail did not reach cursor store"
    else (ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC [i] THEN step (i+1)) goal in
  prove(claim,REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_stream_bytes;SOME_FLAGS] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    MAP_EVERY setup [12;48;60] THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun info->merge info true THEN merge info false) chunk_sizes THEN
    ASSUME_TAC (WORD_RULE `word_add prefix (word_sub dst prefix):int64 = dst`) THEN
    ASSUME_TAC (WORD_RULE `word_add (word_sub dst prefix) prefix:int64 = dst`) THEN
    MAP_EVERY (fun k->let shift=toword k in let addr=at `dst:int64` k in
      ASSUME_TAC(WORD_RULE(mk_eq(vsubst[shift,`off:int64`] `word_add (word_sub dst prefix) (word_add off prefix):int64`,addr))))
        [0;n/16*16;n/4*4] THEN
    MAP_EVERY (fun k->let shift=toword k in ASSUME_TAC(WORD_RULE(mk_eq(mk_binop `word_add:int64->int64->int64` shift `core:int64`,at `core:int64` k)))) [n/16*16;n/4*4] THEN
    step 1 THEN MAP_EVERY MEMORY_SPLIT_TAC [0;1;2;3;4] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_XOR] THEN
    TRY(CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;
let CANDIDATE_CHACHA20_STREAM_TAIL =
  let limit=64 in
  let vs,body=strip_forall chacha20_stream_tail_spec in
  let n=`n:num` in let prop=list_mk_forall(filter((<>) n)vs,body) in
  let claim=mk_forall(n,mk_imp(mk_binop `(<):num->num->bool` n (mk_small_numeral limit),mk_imp(`0<n`,prop))) in
  let cases=map chacha20_tail_case (1--(limit-1)) in
  prove(claim,CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV NUM_LT_CONV) THEN REWRITE_TAC[] THEN
     REPEAT CONJ_TAC THEN FIRST(map MATCH_ACCEPT_TAC cases));;
