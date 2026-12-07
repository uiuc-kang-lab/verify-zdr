(* The private half of the Snow DH receiver is zero at the caller's return.
   The public half is the point computed by the actual zero-input setter. *)
let CANDIDATE_NOISE_WRITER_DH_RETIRED_RETURN =
  let sp=`word_add ms (word 5120):int64` in
  let pub=`word(x25519_rfc7748_value raw (word 9)):int256` and input=`bytelist_of_num 32 (x25519_rfc7748_value raw peerkey)` in
  let transcript=vsubst[pub,`pub:int256`] `noise_handshake_public_hash prior pub` in
  let t1=vsubst[input,`input:byte list`] `word(FST(noise_hkdf_sha256 ck input)):int256`
  and t2=vsubst[input,`input:byte list`] `word(SND(noise_hkdf_sha256 ck input)):int256` in
  let half n=mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,transcript),mk_pair(mk_small_numeral n,`128`)) in
  let middle=INST[sp,`sp:int64`;`adapter:int64`,`receiver:int64`;`shaobj:int64`,`hashobj:int64`;
    `ck:int256`,`k:int256`;input,`input:byte list`;pub,`pub:int256`;transcript,`transcript:int256`]
    (SPEC_ALL CANDIDATE_NOISE_WRITER_RECORD_DISPATCH)
  and success=INST[sp,`sp:int64`;`adapter:int64`,`receiver:int64`;`cipher:int64`,`obj:int64`;
    pub,`pub:int256`;t1,`ck:int256`;t2,`k:int256`;half 0,`lo:int128`;half 128,`hi:int128`]
    (SPEC_ALL CANDIDATE_NOISE_WRITER_AUTHENTICATED_RETURN)
  and reject=SPECL[`0xb06eb8`;sp;`lr:int64`] CANDIDATE_WRITER_DH_REJECT in
  let rules=[NOISE_WRITER_GATE_HALVES;LENGTH_BYTELIST_OF_NUM;EQ_REFL;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] @
    map(fun (base,n)->WORD_RULE(vsubst[mk_small_numeral base,`base:num`;mk_small_numeral n,`n:num`;mk_small_numeral(base-n),`k:num`]
      `word_sub (word_add ms (word base)) (word n):int64=word_add ms (word k)`))
      [5120,1040;5120,720;5120,608;5120,528;5120,96;4512,96;4512,272;4512,112;4512,432] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o BETA_RULE o REWRITE_RULE rules in
  let calls=map norm[SPEC_ALL CANDIDATE_NOISE_WRITER_RECORD_GATE;middle;success;reject] in
  let static=norm(SPEC_ALL NOISE_WRITER_RECORD_DOMAIN_STABLE) in
  let areas=`[(ms:int64,5520);(shaobj,105);(cipher,32);(state,64);(dst,48)]` in
  let geometry=dalek_region_layout areas `[(obj:int64,32);(word_add obj (word 32),32)]` in
  (* Once the gate retires the DH key, every subsequent write is outside its two words. *)
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
    MAYCHANGE [memory :> bytes(ms,5520);memory :> bytes(shaobj,105);memory :> bytes(cipher,32);
               memory :> bytes(state,64);memory :> bytes(dst,48)]` in
  let retired=`\s:armstate. read(memory :> bytes256 obj) s=word 0 /\
    read(memory :> bytes256(word_add obj (word 32))) s=word(x25519_rfc7748_value (word 0) (word 9))` in
  let same=dalek_framed_read frame rules areas `memory :> bytes256(p:int64)` `32` in
  let s=`s:armstate` and t=`t:armstate` in
  let claim=mk_forall(s,mk_forall(t,mk_imp(mk_conj(mk_comb(retired,s),list_mk_comb(frame,[s;t])),mk_comb(retired,t)))) in
  let invariant=prove(mk_imp(geometry,claim),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    BETA_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(INST[`obj:int64`,`p:int64`]same) THEN MP_TAC(INST[`word_add obj (word 32):int64`,`p:int64`]same) THEN
    ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN MESON_TAC[]) in
  (* The rejection suffix also preserves the original symmetric state and destination. *)
  let reject_writes=`[(ms:int64,5520);(obj,64);(shaobj,105)]` in
  let reject_layout=dalek_region_layout reject_writes `[(dst:int64,48);(state,64)]` in
  let reject_frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
    MAYCHANGE [memory :> bytes(ms,5520);memory :> bytes(obj,64);memory :> bytes(shaobj,105)]` in
  let keep_bytes=dalek_framed_read reject_frame rules reject_writes `memory :> bytes(p:int64,n)` `n:num` in
  let unchanged=vsubst[reject_frame,`R:armstate->armstate->bool`]
    `!s t. (read(memory :> bytes(dst,48)) s=old_record /\ read(memory :> bytes(state,64)) s=old_state) /\ R s t ==>
      read(memory :> bytes(dst,48)) t=old_record /\ read(memory :> bytes(state,64)) t=old_state` in
  let initial_bytes=prove(mk_imp(reject_layout,unchanged),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(INST[`dst:int64`,`p:int64`;`48`,`n:num`]keep_bytes) THEN
    MP_TAC(INST[`state:int64`,`p:int64`;`64`,`n:num`]keep_bytes) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN MESON_TAC[]) in
  let guards=map(lhand o concl)calls @ [lhand(concl static);geometry;reject_layout] in
  let guard=list_mk_conj guards and facts=CONJUNCTS(ASSUME(list_mk_conj guards)) in
  let rec supply t=
    if is_conj t then let a,b=dest_conj t in CONJ(supply a)(supply b)
    else let th=find(fun th->aconv(concl th)t)facts in EQ_MP(ALPHA(concl th)t)th in
  let discharge th=MP th(supply(lhand(concl th))) in
  let args th=snd(strip_comb(concl th)) in
  (* Lift the read invariant using each callee's own write frame. *)
  let carry inv broad th=
    let a=args th in
    let sub=prove(list_mk_icomb "subsumed"[el 3 a;broad],REWRITE_TAC rules THEN SUBSUMED_MAYCHANGE_TAC) in
    let s,rem=dest_forall(concl inv) in let t,pq=dest_forall rem in let p,q=dest_imp pq in
    let narrow=mk_conj(fst(dest_conj p),list_mk_comb(el 3 a,[s;t])) in
    let smaller=CONJUNCT2(ASSUME narrow) in
    let bigger=MP(SPECL[s;t](REWRITE_RULE[subsumed]sub))smaller in
    let survives=GEN s(GEN t(DISCH narrow(MP(SPECL[s;t]inv)(CONJ(CONJUNCT1(ASSUME narrow))bigger)))) in
    let pred=mk_abs(s,fst(dest_conj p)) in
    let rule=BETA_RULE(ISPECL(a @ [pred]) ENSURES_FRAME_INVARIANT) in
    BETA_RULE(MP rule(CONJ (BETA_RULE survives) th)) in
  let fixed=discharge static and wiped=BETA_RULE(discharge invariant) in
  let _,fixedbody=strip_forall(concl fixed) in
  let fixedframe=rator(rator(snd(dest_conj(fst(dest_imp fixedbody))))) in
  let first=carry fixed fixedframe (discharge(hd calls)) in
  let mid=carry fixed fixedframe (carry wiped frame(discharge(el 1 calls))) in
  let finish=carry wiped frame(discharge(el 2 calls)) and refuse=carry wiped frame(discharge(el 3 calls)) in
  let zero=`x25519_rfc7748_value raw peerkey=0` in
  let next before after condition extra=
    let needs=mk_forall(s,mk_imp(mk_comb(el 2(args before),s),mk_comb(el 1(args after),s))) in
    let bridge=prove(mk_imp(condition,needs),DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[noise_writer_record_domain;candidate_hkdf_hmac_domain;NOISE_WRITER_GATE_HALVES] THEN GEN_TAC THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN extra) in
    let call=MATCH_MP ENSURES_PRECONDITION_THM(CONJ(MP bridge(ASSUME condition))after) in
    MATCH_MP ENSURES_TRANS(CONJ before call) in
  let yes=next (next first mid (mk_neg zero)(MATCH_MP_TAC NOISE_WRITER_INPUT_BYTES THEN ASM_REWRITE_TAC[]))
    finish (mk_neg zero) NO_TAC and no=next first refuse zero NO_TAC in
  let no=carry (discharge initial_bytes) reject_frame no in
  (* Retain the existing wire, state, erasure and return observations in the same postcondition. *)
  let original=norm(SPEC_ALL CANDIDATE_NOISE_WRITER_COMPLETE_RETURN) in
  let _,a=strip_comb(snd(dest_imp(concl original))) in
  let observe p=rand(concl(BETA_CONV(mk_comb(p,s)))) in
  let post=mk_abs(s,mk_conj(observe(el 2 a),observe retired)) in
  let outcome=mk_cond(zero,el 3(args no),el 3(args yes)) in
  let goal=list_mk_comb(fst(strip_comb(concl first)),[hd a;el 1 a;post;outcome]) in
  let imply left right rewrites=
    let premise=observe left in
    let required=REWRITE_CONV rewrites(observe right) in
    let available=CONJUNCTS(REWRITE_RULE rewrites(ASSUME premise)) in
    let rec reconstruct t=if is_conj t then let a,b=dest_conj t in CONJ(reconstruct a)(reconstruct b)
      else let th=find(fun th->aconv(concl th)t)available in EQ_MP(ALPHA(concl th)t)th in
    let th=GEN s(DISCH premise (EQ_MP(SYM required)(reconstruct(rhs(concl required))))) in
    prove(mk_forall(s,mk_imp(mk_comb(left,s),mk_comb(right,s))),BETA_TAC THEN ACCEPT_TAC th) in
  let branch th cond =
    let chosen=PURE_REWRITE_CONV [cond;COND_CLAUSES] goal in
    let _,desired=strip_comb(rhs(concl chosen)) in
    let pre=imply (el 1 desired) (el 1(args th)) [] in
    let run=MATCH_MP ENSURES_PRECONDITION_THM(CONJ pre th) in
    let above=imply (el 2(args run)) (el 2 desired) [NOISE_HANDSHAKE_WIRE_FIELDS;NOISE_WRITER_GATE_HALVES] in
    let h=MATCH_MP ENSURES_POSTCONDITION_THM(CONJ above run) in EQ_MP(SYM chosen) h in
  GEN_ALL(DISCH guard(DISJ_CASES(SPEC zero EXCLUDED_MIDDLE)
    (branch no(EQT_INTRO(ASSUME zero))) (branch yes(EQF_INTRO(ASSUME(mk_neg zero))))));;

let CANDIDATE_NOISE_WRITER_DH_RETIRED_LAYOUT =
  noise_writer_record_layout is_forall 1 CANDIDATE_NOISE_WRITER_DH_RETIRED_RETURN;;
