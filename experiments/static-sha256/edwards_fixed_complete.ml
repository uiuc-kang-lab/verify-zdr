(* All code paths in the raw fixed-base wrapper execute in this judgment,
   through clamping, 64 signed windows, affine projection, canonical field
   encoding, restoration of the original stack and the actual wrapper RET. *)
let edwards_fixed_result_fields = new_definition
 `edwards_fixed_result_fields raw = edwards_table_extended_limbs
    (edwards_scalar_rounds edwards_fixed_point (edwards_scalar_digit_array(dalek_clamped_scalar raw)) 63)`;;
let EDWARDS_FIXED_RESULT_FIELDS_OK = prove
 (`!raw. edwards_table_extended_ok(edwards_fixed_result_fields raw)`,
  GEN_TAC THEN REWRITE_TAC[edwards_fixed_result_fields] THEN MATCH_MP_TAC EDWARDS_TABLE_EXTEND_OK THEN
  MP_TAC(SPECL[`edwards_fixed_point`;`edwards_scalar_digit_array(dalek_clamped_scalar raw)`] EDWARDS_SCALAR_ROUNDS_RANGE) THEN
  SIMP_TAC[EDWARDS_FIXED_GENERATOR;EDWARDS_SCALAR_DIGIT_ARRAY_RANGE;EDWARDS_FIXED_CLAMP_LT] THEN
  DISCH_THEN(MP_TAC o SPEC `63`) THEN REWRITE_TAC[ARITH]);;
let edwards_fixed_complete carry =
 let at n=edwards_select_offset `bottom:int64` n in let run=SPEC_ALL CANDIDATE_FIXED_BASE_EXTENDED_KEPT in
 let q=`edwards_fixed_result_fields raw` in let y=mk_icomb(`FST`,mk_icomb(`SND`,q)) and z=mk_icomb(`FST`,mk_icomb(`SND`,mk_icomb(`SND`,q))) in
 let ret=INST[at 4480,`sp:int64`;at 4192,`projsp:int64`;at 3152,`work:int64`;y,`y:num->num`;z,`z:num->num`](SPEC_ALL CANDIDATE_FIXED_BASE_PROJECTED_WORD) in
 let guard=list_mk_conj[fst(dest_imp(concl run));`nonoverlapping(out:int64,32)(bottom:int64,4864)`;dalek_region_layout `[(out:int64,32)]` edwards_fixed_regions] in
 let ctx=ASSUME guard in let a=MP run(CONJUNCT1 ctx) in
 let parts=prove(`!q. edwards_table_extended_ok q ==> !i. i<5 ==> FST(SND(SND q)) i<2 EXP 52 /\ FST(SND q)i<2 EXP 52`,
    REWRITE_TAC[FORALL_PAIR_THM;edwards_table_extended_ok] THEN MESON_TAC[]) in
 let limits=MATCH_MP parts(SPEC `raw:int256` EDWARDS_FIXED_RESULT_FIELDS_OK) in
 let pass=MP(prove(mk_imp(guard,fst(dest_imp(concl ret))),REWRITE_TAC[edwards_fixed_stack;ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ACCEPT_TAC(REWRITE_RULE[ARITH]limits);ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]))ctx in
 let b=carry(MP ret pass) in let h,r=strip_comb(concl a) and _,s=strip_comb(concl b) in
 let yz=prove(`!out q s. edwards_completed_at out q s ==>
     dalek_field51_at(word_add out(word 40))(FST(SND q)) s /\ dalek_field51_at(word_add out(word 80))(FST(SND(SND q))) s`,
    REWRITE_TAC[FORALL_PAIR_THM;edwards_completed_at] THEN MESON_TAC[]) in
 let adapt=MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;el 2 r;el 2 s;el 3 s])),DISCH_TAC THEN
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 s) THEN BETA_TAC THEN CONJ_TAC THENL
    [REWRITE_TAC[edwards_fixed_projection_kept;edwards_fixed_projection_code;edwards_projection_code;WORD_ADD_ASSOC_CONSTS;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(fun th->let xy=MATCH_MP yz th in STRIP_ASSUME_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH;GSYM edwards_fixed_point;GSYM edwards_fixed_result_fields]xy)) THEN ASM_REWRITE_TAC[];
     ACCEPT_TAC b]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ a adapt)));;

let CANDIDATE_FIXED_BASE_COMPLETE = edwards_fixed_complete (fun b->b);;
