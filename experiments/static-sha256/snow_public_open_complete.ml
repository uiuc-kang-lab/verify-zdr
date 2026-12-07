(* Discharge the single native call in the public wrapper with the full linked
   memcpy.  The key and encrypted record are read at the public caller ABI. *)
let CANDIDATE_MUSL_MEMCPY =
 let e=snd(dest_imp(concl(SPEC_ALL MUSL_COPY_LARGE))) in
 let guard=`n<=65535 /\ nonoverlapping(dst:int64,n)(word pc:int64,396) /\ nonoverlapping(dst,n)(src:int64,n)` in
 GEN_ALL(prove(mk_imp(guard,e),STRIP_TAC THEN ASM_CASES_TAC `n<=64` THENL
  [MATCH_MP_TAC MUSL_COPY_SMALL THEN ASM_REWRITE_TAC[];
   ASM_CASES_TAC `n<=128` THENL[MATCH_MP_TAC MUSL_COPY_MEDIUM;MATCH_MP_TAC MUSL_COPY_LARGE] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]));;

let CANDIDATE_SNOW_OPEN_PUBLIC =
 let prior=SPEC_ALL CANDIDATE_SNOW_OPEN_PUBLIC_WITH_COPY in
 let call=fst(dest_imp(concl prior)) in
 let bindings=[`len:num`,`n:num`;`0xb8d220`,`pc:num`;`wire:int64`,`src:int64`;`word 0xb41f14:int64`,`lr:int64`;`cipher:num`,`data:num`] in
 let leaf=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)(REWRITE_RULE[MUSL_COPY_IMAGE] (INST bindings(SPEC_ALL CANDIDATE_MUSL_MEMCPY))) in
 let leaf=REWRITE_RULE[](CONV_RULE(DEPTH_CONV DIVIDES_CONV)leaf) in
 let call_proof=prove(call,STRIP_TAC THEN MATCH_MP_TAC leaf THEN REPEAT CONJ_TAC THEN
    ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ASM_ARITH_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC)) in
 GEN_ALL(MP prior call_proof);;
