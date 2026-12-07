(* The HMAC stack occupies the low 720 bytes. The handshake writer's
   400-byte caller frame starts immediately above it. *)
let candidate_hkdf_write_layout = new_definition
 (vsubst [candidate_hkdf_caller_regions,`regions:(int64#num)list`]
  `candidate_hkdf_write_layout (ms:int64) (receiver:int64) (obj:int64) (ck:int64) <=>
     aligned 16 ms /\ val ms + 1120 < 2 EXP 64 /\ val obj + 105 < 2 EXP 64 /\
     nonoverlapping (ms,1120) (obj,105) /\ nonoverlapping (ms,1120) (receiver,56) /\
     nonoverlapping (obj,105) (receiver,56) /\ nonoverlapping (ms,720) (ck,32) /\
     ALLPAIRS nonoverlapping [(ms,1120);(obj,105)] (CONS (word 0xb06eb8,1364) regions)`);;

let hkdf_write_native schedule_thm =
  let sp = `word_add ms (word 720):int64` in
  let norm = BETA_RULE o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) in
  let schedule = norm(INST
    [`0xb06eb8`,`pc:num`;sp,`sp:int64`;`receiver:int64`,`adapter:int64`;`ms:int64`,`scratch:int64`;`720`,`work:num`;
     `candidate_hkdf_hmac_domain receiver obj`,`H:armstate->bool`]
    (SPEC_ALL schedule_thm)) in
  let conditions,execution = dest_imp(concl schedule) in
  let stable = fst(dest_conj(snd(dest_conj conditions))) in
  let smaller = rator(rator(snd(dest_conj(fst(dest_imp(snd(strip_forall stable))))))) in
  let stack = [sp,`caller:int64`;`400`,`size:num`] in
  let larger = vsubst stack candidate_hkdf_caller_frame in
  let below = prove(vsubst [smaller,`C:armstate->armstate->bool`;larger,`outer:armstate->armstate->bool`]
                    `(C:armstate->armstate->bool) subsumed outer`,
                    REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC) in
  let persistent = INST stack (SPEC_ALL CANDIDATE_HKDF_CALLER_DOMAIN_STABLE) in
  let call = INST [`dst:int64`,`result:int64`;`h:int256`,`k:int256`;`word n:int64`,`len:int64`;
                   `word(0xb06eb8+ret):int64`,`lr:int64`] (SPEC_ALL CANDIDATE_HKDF_HMAC_NATIVE_CALL) in
  let values = map (fun n -> WORD_REDUCE_CONV(mk_comb(`val:int64->num`,mk_comb(`word:num->int64`,mk_small_numeral n))))
                   [1;32;33] in
  let geometry =
    ASM_REWRITE_TAC(values @ [ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS]) THEN
    CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
     (CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC) ORELSE
     (REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a+1120<b /\ j<=1120 ==> a+j<b`] THEN ASM_ARITH_TAC)) in
  let one_call = MP_TAC call THEN ANTS_TAC THENL [geometry; ASM_REWRITE_TAC values] in
  GEN_ALL(prove(mk_imp(`candidate_hkdf_write_layout ms receiver obj ck /\ LENGTH(input:byte list) = 32`,execution),
    REWRITE_TAC[candidate_hkdf_write_layout;ALL;ALLPAIRS] THEN STRIP_TAC THEN MATCH_MP_TAC schedule THEN
    CONJ_TAC THENL [geometry;ALL_TAC] THEN CONJ_TAC THENL
     [MP_TAC persistent THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN
      MP_TAC below THEN REWRITE_TAC[subsumed] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`dst:int64`;`key:int64`;`data:int64`;`n:num`;`ret:num`;`h:int256`;`msg:byte list`] THEN
      REWRITE_TAC[candidate_write_hmac_slot] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN2 STRIP_ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
      one_call]));;

let CANDIDATE_HKDF_WRITE_NATIVE = hkdf_write_native CANDIDATE_HKDF_WRITE_SCHEDULE;;
