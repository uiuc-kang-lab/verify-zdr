(* One actual ladder point is ten words, five for X followed by five for Z. *)
let dalek_native_step = new_definition
 `dalek_native_step (peer:int256) pq =
   let t=dalek_differential_limbs (dalek_ladder_delta peer)
     (dalek_point_x(FST pq)) (dalek_point_z(FST pq))
     (dalek_point_x(SND pq)) (dalek_point_z(SND pq)) in
   (dalek_point_words(FST t),dalek_point_words(SND t))`;;
let dalek_native_residues = new_definition
 `dalek_native_residues pq =
   dalek_projective_residues
     ((dalek_point_x(FST pq),dalek_point_z(FST pq)),(dalek_point_x(SND pq),dalek_point_z(SND pq)))`;;
let DALEK_POINT_WORDS_VALUES = prove
 (`!x z. (!i. i<5 ==> x i<2 EXP 52 /\ z i<2 EXP 52) ==>
    (!i. i<10 ==> val(dalek_point_words(x,z) i)<2 EXP 52) /\
    dalek_field51_residue(dalek_point_x(dalek_point_words(x,z)))=dalek_field51_residue x /\
    dalek_field51_residue(dalek_point_z(dalek_point_words(x,z)))=dalek_field51_residue z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i<5 ==> val(word(x i):int64)=x i /\ val(word(z i):int64)=z i` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_MESON_TAC[ARITH_RULE `v<2 EXP 52 ==> v<2 EXP 64`];ALL_TAC] THEN
  REWRITE_TAC[dalek_field51_residue;dalek_field51_number;dalek_point_x;dalek_point_z;dalek_point_words] THEN
  CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i<10 ==> i-5<5`];
    ASM_SIMP_TAC[ARITH]]);;

let DALEK_PAIR_WORDS_VALUES = prove
 (`!t. (!i. i<5 ==> FST(FST t) i<2 EXP 52 /\ SND(FST t) i<2 EXP 52 /\
                    FST(SND t) i<2 EXP 52 /\ SND(SND t) i<2 EXP 52)
     ==> dalek_point_pair_valid(dalek_point_words(FST t),dalek_point_words(SND t)) /\
         dalek_native_residues(dalek_point_words(FST t),dalek_point_words(SND t))=dalek_projective_residues t`,
  REWRITE_TAC[FORALL_PAIR_THM;FST;SND] THEN MAP_EVERY X_GEN_TAC
      [`x:num->num`;`z:num->num`;`u:num->num`;`w:num->num`] THEN DISCH_TAC THEN
  MAP_EVERY (fun (a,b) -> MP_TAC(SPECL[a;b] DALEK_POINT_WORDS_VALUES) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC]) [`x:num->num`,`z:num->num`;`u:num->num`,`w:num->num`] THEN
  REWRITE_TAC[dalek_native_residues;dalek_projective_residues;dalek_point_pair_valid;FST;SND] THEN ASM_SIMP_TAC[]);;

let DALEK_NATIVE_STEP = prove
 (`!peer pq. dalek_point_pair_valid pq ==>
    dalek_point_pair_valid(dalek_native_step peer pq) /\
    dalek_native_residues(dalek_native_step peer pq) =
    dalek_rfc7748_step (dalek_field51_residue(dalek_ladder_delta peer)) (dalek_native_residues pq)`,
  let p=`pq:(num->int64)#(num->int64)` in let left=mk_comb(`FST:((num->int64)#(num->int64))->(num->int64)`,p)
    and right=mk_comb(`SND:((num->int64)#(num->int64))->(num->int64)`,p) in
  let args=[`dalek_ladder_delta peer`;mk_comb(`dalek_point_x`,left);mk_comb(`dalek_point_z`,left);
       mk_comb(`dalek_point_x`,right);mk_comb(`dalek_point_z`,right)] in
  let guards=SPECL args DALEK_DIFFERENTIAL_LIMB_RANGES in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN (lhand(concl guards)) ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[dalek_point_pair_valid]) THEN REWRITE_TAC[dalek_point_x;dalek_point_z] THEN ASM_MESON_TAC[DALEK_PEER_FIELD_BOUND;ARITH_RULE `i<5 ==> i<10 /\ 5+i<10`];ALL_TAC] THEN
  FIRST_ASSUM(fun th -> let range=MP guards th in
    STRIP_ASSUME_TAC(MP(SPEC(list_mk_comb(`dalek_differential_limbs`,args)) DALEK_PAIR_WORDS_VALUES) range) THEN
    ASSUME_TAC(MP(SPECL args DALEK_DIFFERENTIAL_RFC7748) th)) THEN
  ASM_REWRITE_TAC[dalek_native_step;LET_DEF;LET_END_DEF] THEN REWRITE_TAC[dalek_native_residues]);;
let DALEK_NATIVE_STEP_VALID = GEN_ALL (DISCH_ALL (CONJUNCT1 (UNDISCH(SPEC_ALL DALEK_NATIVE_STEP))));;
let DALEK_NATIVE_SELECT_VALID = prove
 (`!old b pq. dalek_point_pair_valid pq ==> dalek_point_pair_valid(dalek_select_pair old b pq)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_point_pair_valid;dalek_select_pair] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST;SND] THEN MESON_TAC[]);;
let DALEK_NATIVE_SELECT_RESIDUES = prove
 (`!old b pq. dalek_native_residues(dalek_select_pair old b pq) =
              dalek_select_pair old b (dalek_native_residues pq)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_select_pair] THEN COND_CASES_TAC THEN
  REWRITE_TAC[dalek_native_residues;dalek_projective_residues;FST;SND]);;
let DALEK_NATIVE_RFC_PREFIX = prove
 (`!raw peer initial. dalek_point_pair_valid initial ==>
   !j. dalek_point_pair_valid(dalek_ladder_trajectory raw (dalek_native_step peer) initial j) /\
       dalek_native_residues(dalek_ladder_trajectory raw (dalek_native_step peer) initial j) =
       dalek_ladder_trajectory raw (dalek_rfc7748_step (dalek_field51_residue(dalek_ladder_delta peer)))
           (dalek_native_residues initial) j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL [ASM_REWRITE_TAC[dalek_ladder_trajectory];ALL_TAC] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN REWRITE_TAC[dalek_ladder_trajectory] THEN
  MP_TAC(SPECL [`peer:int256`;
    `dalek_select_pair (dalek_previous_bit raw j) (bit(254-j) raw)
       (dalek_ladder_trajectory raw (dalek_native_step peer) initial j)`] DALEK_NATIVE_STEP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DALEK_NATIVE_SELECT_VALID]; ASM_REWRITE_TAC[DALEK_NATIVE_SELECT_RESIDUES]]);;
let DALEK_NATIVE_SELECTED_VALID = prove
 (`!raw peer initial. dalek_point_pair_valid initial ==>
   !j. dalek_point_pair_valid(dalek_ladder_selected raw (dalek_native_step peer) initial j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[dalek_ladder_selected] THEN
  MATCH_MP_TAC DALEK_NATIVE_SELECT_VALID THEN ASM_MESON_TAC[DALEK_NATIVE_RFC_PREFIX]);;
let DALEK_LADDER_DELTA_DECODED = prove
 (`!peer. dalek_field51_number(dalek_ladder_delta peer) = val(peer:int256) MOD 2 EXP 255`,
  GEN_TAC THEN MP_TAC(SPECL [`2 EXP 51`;`val(peer:int256)`;`5`] DIGITSUM_WORKS_GEN) THEN
  REWRITE_TAC[EXP_EXP;ARITH_RULE `51*5=255`] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  let expand n = let term=mk_small_numeral n in
    REWRITE_RULE[GSYM(num_CONV term)] (SPEC (mk_small_numeral(n-1)) (CONJUNCT2 NSUM_CLAUSES_NUMSEG_LT)) in
  REWRITE_TAC((map expand [5;4;3;2;1]) @ [CONJUNCT1 NSUM_CLAUSES_NUMSEG_LT;dalek_field51_number;
    dalek_field51_value;dalek_ladder_delta;VAL_WORD_SUBWORD;DIMINDEX_64;EXP_EXP;ARITH_RULE `MIN 51 64=51`]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING);;
let DALEK_NATIVE_RFC255 = prove
 (`!raw peer initial. dalek_point_pair_valid initial ==>
    dalek_native_residues(dalek_ladder_trajectory raw (dalek_native_step peer) initial 255) =
    dalek_ladder_trajectory raw (dalek_rfc7748_step ((val peer MOD 2 EXP 255) MOD (2 EXP 255-19)))
       (dalek_native_residues initial) 255`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`raw:int256`;`peer:int256`;`initial:(num->int64)#(num->int64)`] DALEK_NATIVE_RFC_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `255`) THEN
  REWRITE_TAC[dalek_field51_residue;DALEK_LADDER_DELTA_DECODED] THEN MESON_TAC[]);;
(* These are the ten words populated by the native initializer before the
   first conditional swap, corresponding to (1:0) and (u:1). *)
let dalek_native_initial = new_definition
 `dalek_native_initial (peer:int256) =
    ((\i:num. if i=0 then word 1:int64 else word 0),
     (\i:num. if i<5 then word_subword peer (51*i,51):int64 else if i=5 then word 1 else word 0))`;;
let DALEK_NATIVE_INITIAL = prove
 (`!peer. dalek_point_pair_valid(dalek_native_initial peer) /\
    dalek_native_residues(dalek_native_initial peer) =
     ((1,0),((val peer MOD 2 EXP 255) MOD (2 EXP 255-19),1))`,
  GEN_TAC THEN REWRITE_TAC[dalek_native_initial;dalek_point_pair_valid;FST;SND] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[VAL_WORD_1;VAL_WORD_0;ARITH;REWRITE_RULE[dalek_ladder_delta] DALEK_PEER_FIELD_BOUND];
    REWRITE_TAC[GSYM DALEK_LADDER_DELTA_DECODED;dalek_native_residues;dalek_projective_residues;
     dalek_field51_residue;dalek_field51_number;dalek_field51_value;dalek_point_x;dalek_point_z;
     dalek_ladder_delta;FST;SND;ARITH;VAL_WORD_0;VAL_WORD_1] THEN CONV_TAC NUM_REDUCE_CONV]);;
let DALEK_NATIVE_RFC255_INITIAL = prove
 (`!raw peer. dalek_native_residues(dalek_ladder_trajectory raw (dalek_native_step peer)
               (dalek_native_initial peer) 255) =
      let u=(val peer MOD 2 EXP 255) MOD (2 EXP 255-19) in
      dalek_ladder_trajectory raw (dalek_rfc7748_step u) ((1,0),(u,1)) 255`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`raw:int256`;`peer:int256`;`dalek_native_initial peer`] DALEK_NATIVE_RFC255) THEN
  REWRITE_TAC[DALEK_NATIVE_INITIAL;LET_DEF;LET_END_DEF]);;
