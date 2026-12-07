(* The caller binds the 188-byte short-copy prefix and the contiguous
   208-byte long-copy suffix as two separate read-only intervals. *)
let EDWARDS_PROVIDER_LONG_COPY_SEPARATED = prove
 (`!p:int64 n. nonoverlapping(p,n)(word 0xb8d220,188) /\
   nonoverlapping(p,n)(word 0xb8d2dc,208) ==> nonoverlapping(p,n)(word 0xb8d220,396)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING;NOT_EXISTS_THM;TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `j<188` THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`i:num`;`j-188`]) THEN ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `word_add(word 0xb8d2dc)(word(j-188)):int64 = word_add(word 0xb8d220)(word j)` SUBST1_TAC THENL
    [SUBGOAL_THEN `0xb8d2dc+(j-188)=0xb8d220+j` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[GSYM WORD_ADD]];
     REWRITE_TAC[]]);;
let EDWARDS_PROVIDER_LAYOUT =
 let b=`base:int64` in let addr n=edwards_select_offset b n in
 let guard=mk_conj(`aligned 16 (base:int64)`,dalek_region_layout `[(base:int64,4992)]` noise_writer_fixed_regions) in
 let local=INST[b,`bottom:int64`;addr 4896,`seed:int64`;addr 4928,`out:int64`](SPEC_ALL CANDIDATE_FIXED_BASE_COMPLETE_SAVED) in
 let area=`(base:int64,4992)` in
 let ro addr len=mk_pair(mk_comb(`word:num->int64`,mk_small_numeral addr),mk_small_numeral len) in
 let small sub=
   let p,n=dest_pair sub in let addr=dest_small_numeral(rand p) in
   let big=if addr>=0xb45384 && addr<0xb4787c then ro 0xb45384 9464
    else if addr>=0xad4fc0 && addr<0xad50b0 then ro 0xad4fc0 240 else sub in
   let prior=list_mk_icomb "nonoverlapping"[area;big] in let next=list_mk_icomb "nonoverlapping"[area;sub] in
   prove(mk_imp(prior,next),DISCH_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
     MAP_EVERY EXISTS_TAC([fst(dest_pair area);snd(dest_pair area);fst(dest_pair big);snd(dest_pair big)]) THEN
     ASM_REWRITE_TAC[CONTAINED_QFREE;WORD_SUB_REFL;VAL_WORD_0;ADD_CLAUSES;LE_REFL] THEN
       CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV)) in
 let reduced=map small(dest_list edwards_fixed_regions) in
 GEN_ALL(prove(mk_imp(guard,fst(dest_imp(concl local))),REWRITE_TAC[ALL;ALLPAIRS;edwards_fixed_stack] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping(base:int64,4992)(word 0xb8d220,396)` ASSUME_TAC THENL
   [MATCH_MP_TAC EDWARDS_PROVIDER_LONG_COPY_SEPARATED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY(fun th->FIRST_ASSUM(fun h->ASSUME_TAC(MP th h)))reduced THEN
  REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]));;
