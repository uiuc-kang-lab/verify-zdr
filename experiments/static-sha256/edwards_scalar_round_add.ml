(* From the converted extended accumulator, execute the signed row lookup
   and real native addition. The table, digit array and counter remain live. *)
let CANDIDATE_EDWARDS_SCALAR_ROUND_ADD =
 let pt=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)`
 and q=`(ex,ey,ez,et):(num->num)#(num->num)#(num->num)#(num->num)` in
 let point=`point:(num->num)#(num->num)#(num->num)#(num->num)`
 and acc=`q:(num->num)#(num->num)#(num->num)#(num->num)` in
 let raw=INST[`(digits:num->byte) k`,`digit:byte`;`word_add deep (word 352):int64`,`selsp:int64`;
   `word_add deep (word 336):int64`,`bb:int64`;`word_add deep (word 224):int64`,`addsp:int64`;`deep:int64`,`low:int64`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_LOWER_ADDED_LIVE) in
 let guard=vsubst[pt,point;q,acc]
  `edwards_scalar_loop_layout sp deep /\ k<63 /\ edwards_table_extended_ok point /\ edwards_table_extended_ok q /\
   --(&8)<=ival((digits:num->byte) k) /\ ival(digits k)<= &8` in let ctx=ASSUME guard in
 let valid=MP(prove(mk_imp(guard,fst(dest_imp(concl raw))),EDWARDS_SCALAR_BODY_GEOMETRY_TAC))ctx in
 let lift=edwards_scalar_body_carry guard ctx pt (MP raw valid) in let h,r=strip_comb(concl lift) in
 let start=vsubst[pt,point;q,acc] `edwards_scalar_body_state sp point digits k 1364 1792 q` and
 stop=vsubst[pt,point;q,acc] `edwards_scalar_body_state sp point digits k 1456 1632
    (edwards_completed_add_limbs q (edwards_scalar_addend point(digits k)))` in
 let core=GENL[`x:num->num`;`y:num->num`;`z:num->num`;`w:num->num`;`ex:num->num`;`ey:num->num`;`ez:num->num`;`et:num->num`]
  (prove(mk_imp(guard,list_mk_comb(h,[hd r;start;stop;el 3 r])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
   MAP_EVERY EXISTS_TAC[el 1 r;el 2 r] THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[edwards_scalar_body_state;edwards_scalar_loop_data;edwards_scalar_product_code] THEN GEN_TAC THEN STRIP_TAC THEN
     MP_TAC ctx THEN STRIP_TAC THEN ASM_SIMP_TAC[ARITH_RULE `k<63 ==> k<64`];
     REWRITE_TAC[edwards_scalar_body_state;edwards_scalar_addend;edwards_scalar_word_fields] THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH];
     ACCEPT_TAC lift])) in
 GEN_ALL(prove(vsubst[edwards_scalar_group_frame,`fr:armstate->armstate->bool`]
  `!point q. edwards_scalar_loop_layout sp deep /\ k<63 /\ edwards_table_extended_ok point /\ edwards_table_extended_ok q /\
   --(&8)<=ival((digits:num->byte) k) /\ ival(digits k)<= &8 ==>
   ensures arm (edwards_scalar_body_state sp point digits k 1364 1792 q)
    (edwards_scalar_body_state sp point digits k 1456 1632 (edwards_completed_add_limbs q(edwards_scalar_addend point(digits k)))) fr`,
   REWRITE_TAC[FORALL_PAIR_THM] THEN MATCH_ACCEPT_TAC core));;
