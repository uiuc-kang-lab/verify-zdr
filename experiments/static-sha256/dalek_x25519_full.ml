(* Interpret the selected ten words as the two canonical RFC field
   coordinates required by the native affine serialization subroutine. *)
let X25519_FINAL_FIELD_REP =
  let tr=dalek_x25519_trajectory in
  let point=mk_comb(`FST:((num->int64)#(num->int64))->(num->int64)`,tr) in
  let x=mk_comb(`dalek_point_x`,point) and z=mk_comb(`dalek_point_z`,point) in
  let cod=SPEC_ALL DALEK_X25519_FINAL_VALUES in
  let coord which = REWRITE_RULE[FST;SND] (AP_TERM which (CONJUNCT2 cod)) in
  let xeq=coord `FST:num#num->num` and zeq=coord `SND:num#num->num` in
  GEN_ALL(prove(vsubst[tr,`pq:(num->int64)#(num->int64)`]
   `dalek_ladder_point sp 48 (FST(pq:(num->int64)#(num->int64))) s ==>
     dalek_field51_rep (word_add sp (word 48)) (FST(x25519_projective seedvalue raw)) s /\
     dalek_field51_rep (word_add sp (word 88)) (SND(x25519_projective seedvalue raw)) s`,
   DISCH_THEN(MP_TAC o MATCH_MP(fst(EQ_IMP_RULE(SPECL [`sp:int64`;point;`s:armstate`] DALEK_LEFT_AS_FIELDS)))) THEN
   STRIP_TAC THEN ASSUME_TAC(REWRITE_RULE[dalek_point_pair_valid] (CONJUNCT1 cod)) THEN
   CONJ_TAC THEN MATCH_MP_TAC DALEK_FIELD51_REP_OUTPUT THENL [EXISTS_TAC x;EXISTS_TAC z] THEN
   ASM_REWRITE_TAC[GSYM dalek_field51_residue;xeq;zeq;dalek_point_x;dalek_point_z] THEN
   ASM_MESON_TAC[ARITH_RULE `i<5 ==> i<10 /\ 5+i<10`]));;

let x25519_rfc7748_value = new_definition
 `x25519_rfc7748_value seed peer =
   if SND(x25519_projective seed peer) MOD (2 EXP 255-19)=0 then 0
   else (FST(x25519_projective seed peer) * inverse_mod (2 EXP 255-19) (SND(x25519_projective seed peer)))
        MOD (2 EXP 255-19)`;;
(* The complete raw wrapper and its original ABI, under the single pinned
   BSL transfer identified by CANDIDATE_DALEK_FINAL_SELECT_DECODE_GAP. *)
let CANDIDATE_X25519_RAW_RETURN =
  let prefix=SPEC_ALL CANDIDATE_X25519_RAW_TO_AFFINE in
  let stable=SPEC_ALL CANDIDATE_X25519_RAW_TO_AFFINE_INVERSION_STABLE in
  let suffix=INST [`output:int64`,`out:int64`;`FST(x25519_projective seedvalue raw)`,`x:num`;
    `SND(x25519_projective seedvalue raw)`,`z:num`] (SPEC_ALL CANDIDATE_X25519_AFFINE_RETURN) in
  let layout th = fst(dest_imp(concl th)) in
  let guard=list_mk_conj(map layout [prefix;stable;suffix]) in
  let pg,rest=CONJ_PAIR(ASSUME guard) in let sg,fg=CONJ_PAIR rest in
  let run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ(MP stable sg)(MP prefix pg))) in
  let head,parts=strip_comb(concl run) and _,fparts=strip_comb(snd(dest_imp(concl suffix))) in
  let lowered=prove(mk_imp(guard,list_mk_comb(head,[hd parts;el 2 parts;el 2 fparts;el 3 fparts])),
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 fparts) THEN CONJ_TAC THENL
      [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
       FIRST_ASSUM(fun h -> STRIP_ASSUME_TAC(MATCH_MP (SPEC_ALL X25519_FINAL_FIELD_REP) h)) THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC suffix THEN ASM_REWRITE_TAC[]]) in
  let whole=MATCH_MP ENSURES_TRANS (CONJ run (MP lowered (ASSUME guard))) in
  GEN_ALL(DISCH guard (REWRITE_RULE[GSYM x25519_rfc7748_value] whole));;
