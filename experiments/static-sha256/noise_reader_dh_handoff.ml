(* The contribution gate touches only the 32-byte shared-secret slot at
   +192. All public reader state used after HKDF crosses both branches. *)
let CANDIDATE_NOISE_READER_DH_HKDF_INPUTS =
  let th=SPEC_ALL CANDIDATE_READER_DH_TO_HKDF in
  let geom,ens=dest_imp(concl th) in let h,a=strip_comb ens in
  let extra=`nonoverlapping (word_add (sp:int64) (word 192),32) (word_add (ck:int64) (word 32),32) /\
             nonoverlapping (word_add (sp:int64) (word 192),32) (packet:int64,48)` in
  let saved=mk_conj(noise_reader_public_slots,
    `read X19 s=out /\ read X21 s=packet /\ read X23 s=private /\
     read(memory :> bytes256(word_add sp (word 128))) s=peer /\ read(memory :> bytes256(word_add sp (word 160))) s=ad /\
     read(memory :> bytes256(word_add ck (word 32))) s=prior /\ read(memory :> bytes128(word_add packet (word 32))) s=tag`) in
  let s=`s:armstate` and t=`t:armstate` and frame=el 3 a in
  let changed=list_mk_comb(frame,[s;t]) in
  let unchanged component =
    let r x=list_mk_icomb "read" [component;x] in
    let claim=mk_imp(extra,mk_imp(changed,mk_eq(r t,r s))) in
    prove(claim,STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN
      PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
  let premise=mk_conj(saved,changed) in let before,run=CONJ_PAIR(ASSUME premise) in
  let cells=map (rand o rator o lhs) (conjuncts saved) in
  let same=map (fun c->MP (MP (unchanged c) (ASSUME extra)) run) cells in
  let after=EQ_MP (SYM(PURE_REWRITE_CONV same (vsubst[t,s] saved))) before in
  let invariant=vsubst[mk_abs(s,saved),`D:armstate->bool`;frame,`R:armstate->armstate->bool`]
    `!s t:armstate. D s /\ R s t ==> D t` in
  let keep=prove(mk_imp(extra,invariant),DISCH_TAC THEN BETA_TAC THEN ACCEPT_TAC(GENL[s;t](DISCH premise after))) in
  let guard=mk_conj(geom,extra) in let g,e=CONJ_PAIR(ASSUME guard) in
  GEN_ALL(DISCH guard (BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ (MP keep e) (MP th g)))));;

let CANDIDATE_NOISE_READER_DH_NONZERO_HKDF_INPUTS =
  let th=SPEC_ALL CANDIDATE_NOISE_READER_DH_HKDF_INPUTS in
  let guard=mk_conj(fst(dest_imp(concl th)),`~(lo=word 0:int128 /\ hi=word 0:int128)`) in
  let g,ok=CONJ_PAIR(ASSUME guard) in GEN_ALL(DISCH guard (REWRITE_RULE[ok] (MP th g)));;
