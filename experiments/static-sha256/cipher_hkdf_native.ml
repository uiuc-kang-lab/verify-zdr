(* Interpret the 32 HKDF output bytes as the two SIMD loads used by Snow's
   setter. The conversion follows the little-endian memory components. *)
let CIPHER_HKDF_KEY_WORD = prove
 (`!p n s. read (memory :> bytes(p,32)) s=n ==>
            read (memory :> bytes256 p) s=word n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (MESON[WORD_VAL] `!n w:int256. val w=n ==> w=word n`) THEN
  ASM_REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256;ARITH] THEN
  CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]);;

let cipher_hkdf_native writer image hash install =
  let pc,framebytes,slot,exec = if writer then
    `0xb06eb8`,1120,`0xbae520`,CIPHER_WRITER_AFTER_HKDF_EXEC
    else `0xb06660`,1376,`0xbae528`,CIPHER_READER_AFTER_HKDF_EXEC in
  let sp=`word_add ms (word 720):int64` in
  let key=`word(SND(noise_hkdf_sha256 k input)):int256` in
  let low=mk_comb(`\w:int256. word_subword w (0,128):int128`,key)
  and high=mk_comb(`\w:int256. word_subword w (128,128):int128`,key) in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o BETA_RULE in
  let h = norm (REWRITE_RULE[image] (INST [`hashobj:int64`,`obj:int64`] (SPEC_ALL hash))) in
  let i = norm (INST [pc,`pc:num`;sp,`sp:int64`;`receiver:int64`,`holder:int64`;
             `cipher:int64`,`obj:int64`;low,`lo:int128`;high,`hi:int128`] (SPEC_ALL install)) in
  let hg,he=dest_imp(concl h) and ig,ie=dest_imp(concl i) in
  let eh,ha=strip_comb he and _,ia=strip_comb ie in
  let s,ipre=dest_abs(el 1 ia) and _,ipost=dest_abs(el 2 ia) in
  (* Only carry ABI and linked-image requirements into the initial state.
     The installed key is derived in the intermediate state. *)
  let prefix=conjuncts(snd(dest_abs(el 1 ha))) in
  let mentions_key = can (find_term (aconv key)) in
  let extra=filter (fun t -> not(mem t prefix) && not(vfree_in `PC` t) &&
                             not(mentions_key t) && not(vfree_in `SP` t) &&
                             not(vfree_in `X29` t)) (conjuncts ipre) in
  let saved_key=vsubst[key,`w:int256`] `read (memory :> bytes256 cipher) s=w` in
  let post=mk_abs(s,list_mk_conj(filter (fun t->not(mentions_key t)) (conjuncts ipost) @ [saved_key])) in
  let protections=vsubst [pc,`pc:num`;mk_small_numeral framebytes,`framebytes:num`;slot,`slot:num`;
      mk_small_numeral (if writer then 1364 else 2136),`size:num`]
    `ALLPAIRS nonoverlapping [(ms:int64,framebytes);(hashobj:int64,105)]
       [(word pc,size);(word 0xb4153c,24);(word 0xb41e90,12);(receiver,56);(word 0xbae518,8);(word slot,8)]` in
  let frame=vsubst [mk_small_numeral framebytes,`framebytes:num`]
    `MAYCHANGE [X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(ms,framebytes);
       memory :> bytes(hashobj,105);memory :> bytes(cipher,32)]` in
  let keyaddr=vsubst[sp,`sp:int64`;mk_small_numeral (if writer then 128 else 384),`off:num`]
     `word_add sp (word off):int64` in
  let imgs=[NATIVE_CIPHER_SET_IMAGE;CIPHER_HKDF_CLEAR_IMAGE;
            MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] in
  GEN_ALL(prove(mk_imp(list_mk_conj[hg;ig;protections],
                       list_mk_comb(eh,[hd ha;mk_abs(s,list_mk_conj(prefix @ extra));post;frame])),
    DISCH_THEN(fun w -> let hcond,others=CONJ_PAIR w in let icond,regions=CONJ_PAIR others in
      STRIP_ASSUME_TAC(REWRITE_RULE[ALLPAIRS;ALL] regions) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[ALLPAIRS;ALL] icond) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[if writer then candidate_hkdf_write_layout else candidate_hkdf_read_layout;
                                    ALLPAIRS;ALL] hcond) THEN
      REWRITE_TAC imgs THEN ENSURES_INIT_TAC "s0" THEN
      MP_TAC(REWRITE_RULE imgs (MP h hcond)) THEN ARM_BIGSTEP_TAC exec "s1" THEN
      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      let kval=CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (SPECL [keyaddr;`SND(noise_hkdf_sha256 k input)`;`s1:armstate`] CIPHER_HKDF_KEY_WORD) in
      MP_TAC kval THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun v->STRIP_ASSUME_TAC(REWRITE_RULE[GSYM NOISE_DH_LANES;noise_dh_lanes;WORD_ADD_ASSOC_CONSTS;ARITH] v)) THEN
      MP_TAC(REWRITE_RULE imgs (MP i icond)) THEN ARM_BIGSTEP_TAC exec "s2" THEN
      TRY (ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[GSYM NOISE_DH_LANES;noise_dh_lanes])));;

let CANDIDATE_WRITER_HKDF_TO_SNOW = cipher_hkdf_native true NOISE_DH_WRITE_IMAGE
  CANDIDATE_HKDF_WRITE_NATIVE CANDIDATE_WRITER_HKDF_INSTALL;;
let CANDIDATE_READER_HKDF_TO_SNOW = cipher_hkdf_native false NOISE_DH_READ_IMAGE
  CANDIDATE_HKDF_READ_NATIVE CANDIDATE_READER_HKDF_INSTALL;;
