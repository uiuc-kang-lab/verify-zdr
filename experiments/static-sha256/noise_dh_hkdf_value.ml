(* The cipher and SHA replays name the same whole caller image separately.
   Equality is obtained from the two concrete linked byte lists. *)
let NOISE_DH_WRITE_IMAGE = TRANS candidate_write_handshake_mc (SYM cipher_write_handshake_mc);;
let NOISE_DH_READ_IMAGE = TRANS candidate_read_handshake_mc (SYM cipher_read_handshake_mc);;

let NOISE_DH_PAYLOAD_VALUE = prove
 (`!p (lo:int128) (hi:int128) s.
   read (memory :> bytes256 p) s=word_join hi lo ==>
   read (memory :> bytes(p,32)) s =
   num_of_bytelist(bytelist_of_num 32 (val(word_join hi lo:int256)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM;ARITH_RULE `256 EXP 32 = 2 EXP 256`] THEN
  SUBGOAL_THEN `val(word_join (hi:int128) (lo:int128):int256) < 2 EXP 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `word_join (hi:int128) (lo:int128):int256` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_256];
    ASM_SIMP_TAC[MOD_LT] THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int256->num` o check (is_eq o concl)) THEN
    REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* The only additional write by the zero test is the 32-byte candidate
   contribution. The accepted HKDF layout already protects SHA code and its
   receiver. The concrete frame below makes the memory preservation explicit. *)
let noise_dh_hkdf_value pc offset image accept hkdf =
  let stack=`word_add ms (word 720):int64` in
  let contribution=vsubst[stack,`sp:int64`;mk_small_numeral offset,`off:num`]
    `word_add sp (word off):int64` in
  let message=`bytelist_of_num 32 (val(word_join (hi:int128) (lo:int128):int256))` in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) in
  let prefix=norm(INST[pc,`pc:num`;stack,`sp:int64`] (SPEC_ALL accept)) in
  let suffix=REWRITE_RULE[image;LENGTH_BYTELIST_OF_NUM;EQ_REFL]
    (INST[message,`input:byte list`] (SPEC_ALL hkdf)) in
  let area=[contribution,`caller:int64`;`32`,`size:num`] in
  let keep=INST area (SPEC_ALL CANDIDATE_HKDF_CALLER_DOMAIN_STABLE) in
  let pg,pe=dest_imp(concl prefix) and hg,he=dest_imp(concl suffix) in
  let kg,_=dest_imp(concl keep) in
  let head,p=strip_comb pe and _,h=strip_comb he in
  let narrow=el 3 p and wide=vsubst area candidate_hkdf_caller_frame in
  let subset=prove(vsubst[narrow,`A:armstate->armstate->bool`;wide,`B:armstate->armstate->bool`]
    `(A:armstate->armstate->bool) subsumed B`, REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC) in
  let valid=`~(lo=word 0:int128 /\ hi=word 0:int128)` in
  let guard=list_mk_conj[pg;kg;hg;valid] in
  let g,rest=CONJ_PAIR(ASSUME guard) in let k,_=CONJ_PAIR rest in
  let stable_term=vsubst[narrow,`R:armstate->armstate->bool`]
    `!s t. candidate_hkdf_hmac_domain receiver obj s /\ R s t ==> candidate_hkdf_hmac_domain receiver obj t` in
  let invariant=prove(mk_imp(kg,stable_term),DISCH_THEN(fun layout -> MP_TAC (MP keep layout)) THEN
    MP_TAC subset THEN REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  let carried=BETA_RULE (MATCH_MP ENSURES_FRAME_INVARIANT (CONJ (MP invariant k) (MP prefix g))) in
  let _,c=strip_comb(concl carried) in
  let bridge=prove(mk_imp(guard,list_mk_comb(head,[hd c;el 2 c;el 2 h;el 3 h])),
    STRIP_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 h) THEN CONJ_TAC THENL
     [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NOISE_DH_PAYLOAD_VALUE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC suffix THEN ASM_REWRITE_TAC[]]) in
  GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ carried (MP bridge (ASSUME guard)))));;

let CANDIDATE_WRITER_DH_HKDF_SHA256 = noise_dh_hkdf_value `0xb06eb8` 64 NOISE_DH_WRITE_IMAGE
  CANDIDATE_WRITER_DH_TO_HKDF CANDIDATE_HKDF_WRITE_NATIVE;;
let CANDIDATE_READER_DH_HKDF_SHA256 = noise_dh_hkdf_value `0xb06660` 192 NOISE_DH_READ_IMAGE
  CANDIDATE_READER_DH_TO_HKDF CANDIDATE_HKDF_READ_NATIVE;;
