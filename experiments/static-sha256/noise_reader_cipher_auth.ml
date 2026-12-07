(* Instantiate Snow's public ARM contract at the exact stack layout and link
   register installed by Noise's read_handshake BLR at offset 840. *)
let noise_reader_after_snow sp =
  let add n=mk_icomb(mk_icomb(`word_add:int64->int64->int64`,sp),mk_icomb(`word:num->int64`,mk_small_numeral n)) in
  [`obj:int64`,`key:int64`;`word 0:int64`,`nonce:int64`;add 160,`ad:int64`;
   `word_add packet (word 32):int64`,`cipher:int64`;add 543,`dst:int64`;`word 0:int64`,`cap:int64`;
   add 352,`result:int64`;`0`,`before:num`;`word(0xb06660+844):int64`,`lr:int64`;
   `out:int64`,`savedX19:int64`;`state:int64`,`savedX20:int64`;`packet:int64`,`savedX21:int64`;
   `adapter:int64`,`savedX22:int64`;`obj:int64`,`savedX23:int64`;
   `word 0xb41e90:int64`,`savedX28:int64`;add 560,`savedX29:int64`];;

let NOISE_READER_EMPTY_BUFFER = prove
 (`!p s. read(memory :> bytes(p,0)) s = 0`,REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL]);;

let CANDIDATE_NOISE_READER_SNOW_CIPHER =
  let args=noise_reader_after_snow `word_add stack (word 1056):int64` in
  GEN_ALL(CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[VAL_WORD_0;NOISE_READER_EMPTY_BUFFER;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]
       (INST args (SPEC_ALL CANDIDATE_SNOW_DECRYPT_ABI_MATCH))));;

let CANDIDATE_NOISE_READER_TAG_DECISION =
  let sp=`word_add stack (word 1056):int64` in
  let accepted=`snow_handshake_tag k (word 0) lo hi = (expected:int128)` in
  let snow=SPEC_ALL CANDIDATE_NOISE_READER_SNOW_CIPHER in
  let ok=INST [accepted,`ok:bool`;sp,`sp:int64`] (SPEC_ALL CANDIDATE_NOISE_READER_AUTH_RETIRE) in
  let error=INST [sp,`sp:int64`] (SPEC_ALL CANDIDATE_NOISE_READER_AUTH_REJECT_RETURN) in
  let sg,se=dest_imp(concl snow) and _,ye=dest_imp(concl ok) and _,ne=dest_imp(concl error) in
  let h,a=strip_comb se in let s,b=dest_abs(el 1 a) in
  let images=vsubst[s,`s:armstate`]
    `aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc /\ aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
     read (memory :> bytes128(word 0x202d38)) s = word 0 /\ read (memory :> bytes128(word 0x202d48)) s = word 0 /\
     read (memory :> bytes64(word_add stack (word 1624))) s = lr /\ read (memory :> bytes(state,64)) s = oldstate` in
  let geometry = `ALLPAIRS nonoverlapping [(stack:int64,1712);(obj:int64,32);(out:int64,33)]
                       [(word 0xb06660:int64,2136);(word 0xb41e90,12);(word 0x202d38,16);(word 0x202d48,16);(state,64);(packet,48)] /\
                  nonoverlapping (stack,1712) (obj,32) /\ nonoverlapping (stack,1712) (out,33) /\ nonoverlapping (obj,32) (out,33)` in
  let y=rhs(concl(BETA_CONV(mk_comb(el 2(snd(strip_comb ye)),s)))) and
      n=rhs(concl(BETA_CONV(mk_comb(el 2(snd(strip_comb ne)),s)))) in
  let post=mk_cond(accepted,rand(concl(REWRITE_CONV[ASSUME accepted] y)),n) in
  let frame=`MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                         X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(stack,1712);memory :> bytes(obj,32);memory :> bytes(out,33)]` in
  let prep=mk_imp(mk_conj(sg,geometry),list_mk_comb(h,[hd a;mk_abs(s,mk_conj(b,images));mk_abs(s,post);frame])) in
  let rules=[snow_decrypt_layout;SOME_FLAGS;NATIVE_CIPHER_SET_IMAGE;ALL;ALLPAIRS;C_ARGUMENTS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NOISE_READER_AUTH_STATUS_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(prep,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ASM_CASES_TAC accepted THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN apply "s1" snow THENL
     [apply "s2" ok;apply "s2" error] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;
