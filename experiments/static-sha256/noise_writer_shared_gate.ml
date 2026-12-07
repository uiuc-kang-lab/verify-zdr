(* RFC 7748 outputs are canonical, so the physical two-lane all-zero test
   also tests the mathematical Montgomery coordinate for equality to zero. *)
let NOISE_WRITER_RFC7748_ZERO = prove
 (`!seed peer. (word(x25519_rfc7748_value seed peer):int256)=word 0 <=>
               x25519_rfc7748_value seed peer=0`,
  REPEAT GEN_TAC THEN SUBGOAL_THEN `x25519_rfc7748_value seed peer < 2 EXP 256` ASSUME_TAC THENL
   [REWRITE_TAC[x25519_rfc7748_value] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN TRY(CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 255 - 19` THEN
    REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    EQ_TAC THENL [DISCH_THEN(MP_TAC o AP_TERM `val:int256->num`) THEN
      ASM_SIMP_TAC[VAL_WORD;VAL_WORD_0;DIMINDEX_256;MOD_LT];SIMP_TAC[]]]);;

let NOISE_WRITER_GATE_HALVES = prove
 (`!w:int256.
    word_join (word_subword w (128,128):int128) (word_subword w (0,128):int128) = w /\
    ((word_subword w (0,128):int128)=word 0 /\ (word_subword w (128,128):int128)=word 0 <=> w=word 0)`,
  GEN_TAC THEN SUBGOAL_THEN
   `word_join (word_subword (w:int256) (128,128):int128) (word_subword w (0,128):int128)=w` ASSUME_TAC THENL
   [CONV_TAC WORD_BLAST; ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN UNDISCH_TAC
       `word_join (word_subword (w:int256) (128,128):int128) (word_subword w (0,128):int128)=w` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WORD_SUBWORD_0]]]);;

let noise_writer_shared_gate live =
  let prefix=SPEC_ALL CANDIDATE_NOISE_WRITER_SHARED_FROM_FIXED_BASE_RULE in
  let sp=`word_add ms (word 5120):int64` and point=`word(x25519_rfc7748_value raw peerkey):int256` in
  let half n=mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,point),mk_pair(mk_small_numeral n,`128`)) in
  let gate=SPECL[`0xb06eb8`;sp;`state:int64`;`adapter:int64`;`ck:int256`;half 0;half 128] CANDIDATE_WRITER_DH_TO_HKDF in
  let g1,e=dest_imp(concl prefix) and g2,f=dest_imp(concl gate) in
  let h,a=strip_comb e and _,b=strip_comb f in let s,p=dest_abs(el 1 a) in
  let mask=`read(memory :> bytes128(word 0x2006f0)) s=noise_dh_mask` in
  let writes=`[(ms:int64,5520);(obj,64);(shaobj,105)]` in
  let immutable=dalek_region_layout writes `[(word 0xb06eb8:int64,1364);(word 0x2006f0,16)]` in
  let pre=mk_abs(s,mk_conj(p,mask)) in
  let facts=`read(memory :> bytes256(word_add ms (word 5120))) s =
       word(x25519_rfc7748_value raw (word 9)) /\
    read(memory :> bytes256(word_add ms (word 5152))) s =
       noise_handshake_public_hash prior (word(x25519_rfc7748_value raw (word 9))) /\
    read(memory :> bytes256 obj) s = word 0 /\
    read(memory :> bytes256(word_add obj (word 32))) s =
       word(x25519_rfc7748_value (word 0) (word 9))` in
  let post=mk_abs(s,mk_conj(snd(dest_abs(el 2 b)),list_mk_conj(facts::live))) in
  let coarse=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,,
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
    MAYCHANGE [memory :> bytes(ms,5520);memory :> bytes(obj,64);memory :> bytes(shaobj,105)]` in
  let frame=list_mk_icomb ",," [coarse;el 3 b] in
  let geometry=`nonoverlapping (ms:int64,5520)(obj,64)` in
  let goal=mk_imp(list_mk_conj[g1;g2;immutable;geometry],list_mk_comb(h,[hd a;pre;post;frame])) in
  let image=noise_snow_image_read cipher_write_handshake_mc in
  let rules=[image;NOISE_WRITER_GATE_HALVES;NOISE_WRITER_RFC7748_ZERO;ALL;ALLPAIRS;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
    SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let wider=prove(list_mk_icomb "subsumed" [el 3 a;coarse],REWRITE_TAC rules THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SUBSUMED_MAYCHANGE_TAC) in
  let at=`word_add ms (word 5281):int64` in
  let split=GEN s (norm(REWRITE_RULE[noise_dh_lanes](GSYM(SPECL[at;point;s] NOISE_DH_LANES)))) in
  let start label th=MP_TAC th THEN ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC label THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  let guard=ASSUME(fst(dest_imp goal)) in let initial,rest=CONJ_PAIR guard in let gate_guard,extras=CONJ_PAIR rest in
  let first=MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ wider (MP prefix initial)) in
  let reduced=REWRITE_RULE[NOISE_WRITER_GATE_HALVES;NOISE_WRITER_RFC7748_ZERO] in
  GEN_ALL(reduced(prove(goal,DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    MP_TAC(norm extras) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[image];ALL_TAC] THEN start "s1" (REWRITE_RULE[split](norm first)) THEN
    start "s2" (norm(MP gate gate_guard)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[])));;

let CANDIDATE_NOISE_WRITER_SHARED_GATE = noise_writer_shared_gate [];;

let CANDIDATE_NOISE_WRITER_SHARED_GATE_LAYOUT =
  noise_writer_shared_layout is_forall 1 CANDIDATE_NOISE_WRITER_SHARED_GATE;;
