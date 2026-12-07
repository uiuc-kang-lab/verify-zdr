let edwards_double_frame =
 `MAYCHANGE[SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE[memory :> bytes(sp,320);memory :> bytes(low,96);memory :> bytes(out,160)]`;;
let edwards_double_leaf_code = new_definition
 `edwards_double_leaf_code s <=> aligned_bytes_loaded s (word 0xb457d4) candidate_dalek_pow2k_mc`;;
let CANDIDATE_EDWARDS_DOUBLE_LEAF_CODE_STABLE =
 let writes=`[(sp:int64,320);(low,96);(out,160)]` in
 let same=dalek_framed_read edwards_double_frame [] writes `memory :> bytes(p:int64,n)` `n:num` in
 let n=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_dalek_pow2k_mc) in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes `[(word 0xb457d4:int64,400)]`,
   vsubst[edwards_double_frame,`frame:armstate->armstate->bool`]
   `!s t. edwards_double_leaf_code s /\ frame s t ==> edwards_double_leaf_code t`),
   REWRITE_TAC[ALL;ALLPAIRS;edwards_double_leaf_code;DALEK_CODE_AS_MEMORY;n] THEN REPEAT STRIP_TAC THEN
   MP_TAC(INST[`word 0xb457d4:int64`,`p:int64`;`400`,`n:num`] same) THEN
   ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_DOUBLE_NATIVE =
 let s=`s:armstate` and x=`x:num->num` and y=`y:num->num` and z=`z:num->num` and xy=`\i:num. x i+y i` in
 let sq f=list_mk_comb(`dalek_pow2k_limbs`,[f;`1`]) in let dom=`edwards_double_leaf_code s` in
 let at p f=list_mk_comb(`dalek_field51_at`,[p;f;s]) in
 let stack=edwards_ptr `sp:int64` and point=edwards_ptr `point:int64` in
 let src=[point 0;point 40;point 80;stack 128] and arg=[x;y;z;xy] and dst=map stack [8;48;88;176] in
 let vals=map2 at src arg and res=map2 (fun d f->at d(sq f)) dst arg in
 let returns=[52;68;84;172] in let r i=dalek_power_at(el i returns) in
 let call i=vsubst[el i src,`a:int64`;el i dst,`d:int64`;r i,`r:num`]
   `read X0 s=a /\ read X1 s=word 1 /\ read X8 s=d /\ read X30 s=word r` in
 let live=edwards_double_live and saved=edwards_save_slots edwards_double_slots in
 let later=mk_conj(`read SP s=sp /\ read X29 s=word_add sp (word 224) /\ read X19 s=out`,
                  vsubst[sq z,`zz:num->num`] edwards_double_twice_z) in
 let mid i words=mk_abs(s,list_mk_conj(dom::saved::(if i=3 then later else live)::words)) in
 let setup=SPEC_ALL CANDIDATE_EDWARDS_DOUBLE_ENTRY in
 let tail=INST[sq x,`xx:num->num`;sq y,`yy:num->num`;sq z,`zz:num->num`;sq xy,`ss:num->num`]
  (SPEC_ALL CANDIDATE_EDWARDS_DOUBLE_RESULT) in
 let first3=fst(chop_list 3 vals) in
 let before i=if i=3 then [el 0 res;el 1 res;el 3 vals] else first3@fst(chop_list i res) in
 let after i=if i=3 then [el 0 res;el 1 res;el 3 res] else first3@fst(chop_list (i+1) res) in
 let _,q=strip_comb(snd(dest_imp(concl setup))) and h,p=strip_comb(snd(dest_imp(concl tail))) in
 let pre=mk_abs(s,list_mk_conj(conjuncts(snd(dest_abs(el 1 q))) @ (dom::first3))) in
 let guard=`pc=0xb467b0 /\ aligned 16 sp /\ aligned 16 low /\ word_add low (word 96):int64=sp /\
   ALLPAIRS nonoverlapping [(sp,320);(low,96);(out,160)] [(word pc,568);(word 0xb457d4,400);(point,120)] /\
   nonoverlapping (sp,320) (low,96) /\ nonoverlapping (sp,320) (out,160) /\ nonoverlapping (low,96) (out,160) /\
   (!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52)` in
 let stable=snd(dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_DOUBLE_LEAF_CODE_STABLE))) in
 let exec=[CONJ(fst CANDIDATE_EDWARDS_DOUBLE_EXEC) TRUTH] in
 let use h=let fr=rand(concl h) in
   let inc=prove(vsubst[fr,`L:armstate->armstate->bool`;edwards_double_frame,`G:armstate->armstate->bool`]
     `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   let th=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ(ASSUME stable)(CONJ inc h))) in
   MP_TAC(REWRITE_RULE(DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi) th) THEN
   REWRITE_TAC(DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi) THEN ARM_ENSURES_SUBSUBLEMMA_TAC exec "s0" "s1" THEN
   ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
   TRY(FIRST_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[edwards_double_leaf_code])) in
 let geometry=REWRITE_TAC[ALL;ALLPAIRS;ARITH] THEN REPEAT CONJ_TAC THEN FIRST
   [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN NO_TAC;
    DALEK_DIFFERENTIAL_BOUND_TAC; NONOVERLAPPING_TAC] in
 let machine th=MP_TAC th THEN ANTS_TAC THENL [geometry;DISCH_THEN use] in
 let rec run i=
  ENSURES_SEQUENCE_TAC `0xb457d4` (mid i (call i::before i)) THEN CONJ_TAC THENL
   [machine(if i=0 then setup else if i=3 then INST[sq z,`zz:num->num`](SPEC_ALL CANDIDATE_EDWARDS_DOUBLE_SUM_CALL)
            else SPEC_ALL(el (i-1) CANDIDATE_EDWARDS_DOUBLE_SQUARE_CALLS));ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (r i) (mid i (after i)) THEN CONJ_TAC THENL
   [machine(SPECL[`0xb457d4`;`low:int64`;el i src;el i dst;el i arg;`1`;mk_icomb(`word:num->int64`,r i)] CANDIDATE_DALEK_POW2K);
    if i=3 then machine tail else run(i+1)] in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd p;pre;el 2 p;edwards_double_frame])),
  REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN SUBGOAL_THEN stable ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_DOUBLE_LEAF_CODE_STABLE) THEN geometry;ALL_TAC] THEN
  REWRITE_TAC dalek_power_abi THEN run 0));;
