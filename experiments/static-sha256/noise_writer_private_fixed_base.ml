(* The private Snow setter writes the clamped key to both its local scalar
   and the live object before calling Dalek. The DH and writer frames above
   it still contain the public key, transcript, and original return state. *)
let noise_writer_to_private_fixed_base first layout =
  let last=SPECL [`word_add ms (word 4848):int64`;`obj:int64`;`word_add ms (word 4976):int64`;
    `dalek_clamped_scalar raw`;`word_add ms (word 5040):int64`;`word(0xb0ea80+100):int64`;
    `word_add ms (word 5264):int64`] CANDIDATE_SNOW_SET_TO_FIXED_BASE in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl last) in
  let h,a=strip_comb e and _,b=strip_comb f in
  let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let pre=mk_abs(s,mk_conj(p,`aligned_bytes_loaded s (word 0xb41bd0) candidate_snow_set_mc /\
    aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc`)) in
  let post=mk_abs(s,mk_conj(q,`read(memory :> bytes256 state) s=ck /\
    read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add ms (word 5104))) s=pub /\
    read(memory :> bytes256(word_add ms (word 5136))) s=noise_handshake_public_hash prior pub /\
    read(memory :> bytes64(word_add ms (word 5416))) s=lr /\
    read(memory :> bytes64(word_add ms (word 5096))) s=state /\
    read(memory :> bytes64(word_add ms (word 5088))) s=dst /\
    read(memory :> bytes64(word_add ms (word 5080))) s=adapter /\
    read(memory :> bytes64(word_add ms (word 5072))) s=peer /\
    read(memory :> bytes64(word_add ms (word 5056))) s=private /\
    read(memory :> bytes64(word_add ms (word 5040))) s=word_add ms (word 5408) /\
    read(memory :> bytes64(word_add ms (word 5048))) s=word(0xb06eb8+112)`)) in
  let writes=list_mk_icomb ",," [el 3 a;el 3 b] in
  let goal=mk_imp(list_mk_conj[g1;g2;layout],list_mk_comb(h,[hd a;pre;post;writes])) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_snow_set_mc:byte list` CANDIDATE_SNOW_SET_EXEC;
              AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC;
              AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list` NOISE_WRITER_PUBLIC_ENTRY_EXEC] in
  let rules=images @ [C_ARGUMENTS;ALL;ALLPAIRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images;ALL_TAC] THEN invoke "s1" first THEN invoke "s2" last THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_FIXED_BASE =
  noise_writer_to_private_fixed_base (SPEC_ALL CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_INSTALL)
    `ALLPAIRS nonoverlapping [(ms:int64,5504);(obj,64);(shaobj,105)]
    [(word 0xb41bd0,256);(word 0xb8d220,188);(word 0xb06eb8,1364);(state,64)] /\
    nonoverlapping (ms,5504) (obj,64)`;;

let CANDIDATE_NOISE_WRITER_HASH_TO_PRIVATE_FIXED_BASE =
  noise_writer_to_private_fixed_base
    (INST [`word_add ms (word 4976):int64`,`local:int64`] (SPEC_ALL CANDIDATE_NOISE_WRITER_DH_TO_INSTALL))
    `ALLPAIRS nonoverlapping [(word_add ms (word 4976):int64,128);(word_add ms (word 4848),128);(obj,64)]
      [(word 0xb41bd0,256);(word 0xb8d220,188);(word 0xb06eb8,1364);(state,64)] /\
     nonoverlapping (word_add ms (word 4976),448) (obj,64)`;;

(* The same concrete outer allocation and stack realize the private path. *)
let CANDIDATE_NOISE_WRITER_PRIVATE_LAYOUT =
  let outer=0x60001000 in
  let address offset=mk_comb(`word:num->int64`,mk_small_numeral(outer+offset)) in
  let pointers=[-5104,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`peer:int64`;
                1296,`dst:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`] in
  let guard,_=dest_imp(concl(SPEC_ALL CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_FIXED_BASE)) in
  let addresses,external_calls=partition (fun t->subset(frees t)(map snd pointers)) (conjuncts guard) in
  if length addresses < 10 || external_calls=[] then failwith "writer geometry missing" else
  let concrete=vsubst(map(fun (n,v)->address n,v) pointers)(list_mk_conj addresses) in
  prove(concrete,REWRITE_TAC[candidate_hash_pair_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
