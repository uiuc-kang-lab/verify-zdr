(* The raw fixed-base wrapper and its full native scalar call return the
   exact four extended coordinates to the Montgomery conversion site. *)
let edwards_fixed_extended carry =
 let at n=edwards_select_offset `bottom:int64` n in
 let raw=INST[at 2464,`sp:int64`;at 576,`tabsp:int64`;`bottom:int64`,`tabledeep:int64`;at 1888,`deep:int64`;
   at 2112,`addsp:int64`;at 1888,`low:int64`;at 2240,`selsp:int64`;at 2224,`bb:int64`;
   at 4672,`point:int64`;at 4480,`seed:int64`;at 4512,`out:int64`;at 4832,`fp:int64`;
   `word(0xb4555c+120):int64`,`lr:int64`;`out:int64`,`r19:int64`;`dalek_clamped_scalar raw`,`raw:int256`;
   `edwards_fixed_x`,`x:num->num`;`edwards_fixed_y`,`y:num->num`;`edwards_fixed_z`,`z:num->num`;`edwards_fixed_t`,`w:num->num`]
   (SPEC_ALL CANDIDATE_EDWARDS_SCALAR_COMPLETE) in
 let start=INST[at 4480,`sp:int64`](SPEC_ALL CANDIDATE_FIXED_BASE_SCALAR_LIVE)
 and images=INST[at 4480,`sp:int64`](SPEC_ALL EDWARDS_FIXED_SCALAR_IMAGES_STABLE) in
 let guard=mk_conj(`edwards_fixed_stack bottom /\ nonoverlapping(seed,32)(bottom,4864)`,
    dalek_region_layout `[(seed:int64,32)]` edwards_fixed_regions) in let ctx=ASSUME guard in
 let ro=prove(`word 0xad4fd0:int64=word_add(word 0xad4fc0)(word 16)`,CONV_TAC WORD_RULE) in
 let bounds=REWRITE_RULE[edwards_fixed_point](CONJUNCT1 EDWARDS_FIXED_GENERATOR) in
 let layouts=MP(SPEC `bottom:int64` EDWARDS_FIXED_SCALAR_LAYOUT)(CONJUNCT1(CONJUNCT1 ctx)) in
 let whole_layout=MP(SPEC `bottom:int64` EDWARDS_FIXED_LOOP_LAYOUT)(CONJUNCT1(CONJUNCT1 ctx)) in
 let pass q=MP(prove(mk_imp(guard,q),DISCH_TAC THEN STRIP_ASSUME_TAC layouts THEN ASSUME_TAC bounds THEN ASSUME_TAC whole_layout THEN STRIP_ASSUME_TAC(REWRITE_RULE[edwards_scalar_output_layout]whole_layout) THEN
  MP_TAC(REWRITE_RULE[edwards_fixed_stack;ALL;ALLPAIRS]ctx) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL;ALLPAIRS;EDWARDS_FIXED_CLAMP_LT;WORD_ADD_ASSOC_CONSTS;ARITH;ro] THEN
  REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]))ctx in
 let raw=MP raw(pass(fst(dest_imp(concl raw)))) and run=MP start(pass(fst(dest_imp(concl start)))) in
 let keep=MP images(pass(fst(dest_imp(concl images)))) in let entered=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ keep run)) in
 let dbl=INST[at 4480,`sp:int64`](SPEC_ALL EDWARDS_FIXED_DOUBLE_IMAGES_STABLE) in
 let entered=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP dbl(pass(fst(dest_imp(concl dbl)))))entered)) in
 let entered,raw,defs=carry ctx pass entered raw in
 let h,e=strip_comb(concl entered) and _,r=strip_comb(concl raw) in
 let extra=INST[at 4672,`point:int64`](SPEC_ALL EDWARDS_FIXED_EXTENDED_POINT) in
 let adapt=MP(prove(mk_imp(guard,list_mk_comb(h,[hd e;el 2 e;el 2 r;el 3 r])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
   [BETA_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC(defs@[edwards_fixed_scalar_images;edwards_scalar_double_code;edwards_scalar_image;edwards_table_domain;edwards_scalar_add_image;
     WORD_ADD_ASSOC_CONSTS;ARITH]) THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[edwards_fixed_point;WORD_ADD_ASSOC_CONSTS;ARITH]extra) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC raw]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ entered adapt)));;

let CANDIDATE_FIXED_BASE_EXTENDED = edwards_fixed_extended (fun _ _ a b->a,b,[]);;
