(* This induction traverses each of the actual 63 lower-window branches. Its
   per-window body uses the native multiplication, double, selector and add. *)
let CANDIDATE_EDWARDS_SCALAR_LOWER_63 =
 let guarded=`edwards_scalar_loop_layout sp deep /\ edwards_table_extended_ok point /\
   (!j. j<64 ==> --(&8)<=ival((digits:num->byte)j) /\ ival(digits j)<= &8)` in
 let guard=mk_conj(guarded,`i<63`) in let ctx=ASSUME guard in
 let q=`edwards_scalar_rounds point digits i` and idx=`62-i` in
 let next=`edwards_scalar_round point (digits(62-i)) (edwards_scalar_rounds point digits i)` in
 let comp=INST[idx,`k:num`;q,`q:(num->num)#(num->num)#(num->num)#(num->num)`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_ROUND_BODY)
 and edge=INST[idx,`k:num`;next,`q:(num->num)#(num->num)#(num->num)#(num->num)`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_COUNTED_EXIT) in
 let ranges=MP(SPECL[`point:(num->num)#(num->num)#(num->num)#(num->num)`;`digits:num->byte`] EDWARDS_SCALAR_ROUNDS_RANGE)
  (CONJUNCT2(CONJUNCT1 ctx)) in
 let pass g=MP(prove(mk_imp(guard,g),STRIP_TAC THEN MP_TAC(SPEC `i:num` ranges) THEN
  ASM_SIMP_TAC[ARITH_RULE `i<63 ==> i<=63 /\ 62-i<64 /\ 62-i<63`] THEN DISCH_TAC THEN ASM_SIMP_TAC[]))ctx in
 let run=MP comp(pass(fst(dest_imp(concl comp)))) and branch=MP edge(pass(fst(dest_imp(concl edge)))) in
 let h,r=strip_comb(concl run) and f=edwards_scalar_loop_frame in
 let body=MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;el 1 r;el 2 r;f])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 r) THEN CONJ_TAC THENL
   [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC run]))ctx in
 let id=prove(vsubst[f,`fr:armstate->armstate->bool`]`(fr:armstate->armstate->bool) ,, fr=fr`,
   REWRITE_TAC dalek_power_abi THEN MAYCHANGE_IDEMPOT_TAC) in
 let joined=MATCH_MP ENSURES_TRANS_SIMPLE(CONJ id(CONJ body branch)) in let _,z=strip_comb(concl joined) in
 let one=MP(prove(mk_imp(guard,vsubst[f,`fr:armstate->armstate->bool`]
   `ensures arm (edwards_scalar_loop_state sp point digits i) (edwards_scalar_loop_state sp point digits (SUC i)) fr`),
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [el 1 z;el 2 z] THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[edwards_scalar_loop_state;edwards_scalar_body_state] THEN GEN_TAC THEN STRIP_TAC THEN
     MP_TAC ctx THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[edwards_scalar_loop_state;edwards_scalar_rounds] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
     MP_TAC(MP(SPEC `i:num`EDWARDS_SCALAR_BRANCH_INDEX)(CONJUNCT2 ctx)) THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC joined]))ctx in
 let each=GEN `i:num` (DISCH `i<63` (MP(DISCH guard one)(CONJ (ASSUME guarded)(ASSUME `i<63`)))) in
 GEN_ALL(DISCH guarded(MATCH_MP EDWARDS_SCALAR_NATIVE_ITERATIONS each));;
