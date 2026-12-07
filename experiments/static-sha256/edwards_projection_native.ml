(* Five actual linked images suffice for conversion. The field inversion
   scratch consists of its 816-byte caller frame and its deepest 224-byte leaf. *)
let edwards_projection_code = new_definition
 `edwards_projection_code s <=>
   aligned_bytes_loaded s (word 0xb469e8) candidate_edwards_to_montgomery_mc /\
   aligned_bytes_loaded s (word 0xb45384) candidate_dalek_pow22501_mc /\
   aligned_bytes_loaded s (word 0xb457d4) candidate_dalek_pow2k_mc /\
   aligned_bytes_loaded s (word 0xb45f20) candidate_dalek_fieldmul_mc /\
   aligned_bytes_loaded s (word 0xb45964) candidate_edwards_as_bytes_mc`;;
let edwards_projection_regions =
 `[(word 0xb469e8:int64,288);(word 0xb45384,404);(word 0xb457d4,400);(word 0xb45f20,664);(word 0xb45964,376)]`;;
let edwards_projection_frame =
 `MAYCHANGE [SP;X18;X19;X20;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(sp,288);memory :> bytes((work:int64),1040);memory :> bytes(out,32)]`;;
let edwards_code_stable frame areas =
 let same=dalek_framed_read frame [] areas `memory :> bytes(p:int64,n)` `n:num` in
 let lengths=map(fun th->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` th))
     [candidate_edwards_to_montgomery_mc;candidate_dalek_pow22501_mc;candidate_dalek_pow2k_mc;
      candidate_dalek_fieldmul_mc;candidate_edwards_as_bytes_mc] in
 let keep pair=let p,n=dest_pair pair in MP_TAC(INST[p,`p:int64`;n,`n:num`] same) THEN
    ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC in
 GEN_ALL(prove(mk_imp(dalek_region_layout areas edwards_projection_regions,vsubst [frame,`frame:armstate->armstate->bool`]
   `!s t. edwards_projection_code s /\ frame s t ==> edwards_projection_code t`),
   REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
   REWRITE_TAC(edwards_projection_code::DALEK_CODE_AS_MEMORY::lengths) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   EVERY(map keep (dest_list edwards_projection_regions)) THEN ASM_REWRITE_TAC[]));;
let edwards_write_regions = `[(sp:int64,288);(work,1040);(out,32)]`;;
let CANDIDATE_EDWARDS_PROJECTION_CODE_STABLE = edwards_code_stable edwards_projection_frame edwards_write_regions;;
let CANDIDATE_EDWARDS_POWER_CODE_STABLE = edwards_code_stable dalek_power_frame
 `[(sp:int64,816);(aux:int64,224);(dst:int64,80)]`;;
let edwards_projection_geometry =
 list_mk_conj[`pc=0xb469e8 /\ aligned 16 sp /\ aligned 16 work /\ word_add work (word 1040):int64=sp /\
    ALLPAIRS nonoverlapping [(sp,288);(work,1040);(out,32)] [(point,160)] /\
    nonoverlapping (sp,288) (work,1040) /\ nonoverlapping (sp,288) (out,32) /\ nonoverlapping (work,1040) (out,32)`;
    dalek_region_layout edwards_write_regions edwards_projection_regions;
    `!i. i<5 ==> z i<2 EXP 52 /\ y i<2 EXP 52`];;
let CANDIDATE_EDWARDS_TO_MONTGOMERY =
 let s=`s:armstate` and dom=`edwards_projection_code s` in
 let abs t=mk_abs(s,t) in let stk=dalek_affine_stack in
 let denominator=`dalek_field51_number (dalek_field51_diff z y) MOD (2 EXP 255-19)` in
 let numerator=`dalek_field51_number (\i. z i+y i)` in
 let subst u t=vsubst [u,`u:num`] t in
 let sq=subst denominator `dalek_field_power u (2 EXP 250-1)` and p11=subst denominator `dalek_field_power u 11` in
 let p5=subst sq `u EXP (2 EXP 5) MOD (2 EXP 255-19)` and inverse=subst denominator `dalek_field_power u (2 EXP 255-21)` in
 let result=vsubst [numerator,`a:num`;inverse,`b:num`] `(a*b) MOD (2 EXP 255-19)` in
 let numer=`dalek_field51_at sp (\i. z i+y i) s` in let field n=dalek_power_rep(stk n) in
 let values=[[numer;field 120 sq;field 160 p11];[numer;field 200 p5;field 160 p11];
             [numer;field 80 inverse];[field 120 result];[mk_eq(`read(memory :> bytes(out,32)) s`,result)]] in
 let at r=mk_icomb(`word:num->int64`,dalek_power_at r) in
 let powsp=`word_add work (word 224):int64` in
 let ps=[`edwards_projection_code`,`D:armstate->bool`;`0xb45384`,`pc:num`;
    powsp,`sp:int64`;`work:int64`,`aux:int64`;stk 120,`dst:int64`;stk 40,`src:int64`;
    at 208,`lr:int64`;denominator,`z:num`] in
 let nativepow=INST ps (SPEC_ALL CANDIDATE_DALEK_POW22501_NATIVE) in
 let powercode=INST ps (SPEC_ALL CANDIDATE_EDWARDS_POWER_CODE_STABLE) in
 let calls=[SPECL [`0xb457d4`;`word_add work (word 944):int64`;stk 120;stk 200;sq;`5`;at 224] CANDIDATE_DALEK_POW2K_REP;
            SPECL [`0xb45f20`;`word_add work (word 816):int64`;stk 200;stk 160;stk 80;p5;p11;at 240] CANDIDATE_DALEK_FIELDMUL_REP;
            SPECL [`0xb45f20`;`word_add work (word 816):int64`;stk 0;stk 80;stk 120;`\i:num. z i+y i`;inverse;at 256]
              CANDIDATE_EDWARDS_FIELDMUL_LIMBS_REP;
            INST [`0xb45964`,`pc:num`;stk 120,`src:int64`;at 268,`lr:int64`;result,`v:num`] (SPEC_ALL CANDIDATE_EDWARDS_ENCODE_REP)] in
 let _,first=dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_TO_MONT_INPUT_REP)) in let head,pp=strip_comb first in
 let _,q=dest_abs(el 2 pp) in
 let pre=abs(list_mk_conj(conjuncts(snd(dest_abs(el 1 pp))) @ [dom])) and prefixmid=abs(list_mk_conj(tl(conjuncts q) @ [dom])) in
 let _,rr=dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_PROJECTION_RET)) in let _,rp=strip_comb rr in
 let post=abs(list_mk_conj[ snd(dest_abs(el 2 rp));hd(last values);dom]) in
 let mid x=abs(list_mk_conj(edwards_live::edwards_saved::dom::x)) in
 let stable=snd(dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_PROJECTION_CODE_STABLE))) in
 let geometry=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST
   [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN NO_TAC;
    REWRITE_TAC[ASSUME `pc=0xb469e8`;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC)] in
 let simps=DALEK_FIELD51_AT_COMPONENTS::dalek_field51_rep::dalek_field51_read::dalek_power_abi in
 let use th=MP_TAC(REWRITE_RULE simps th) THEN REWRITE_TAC simps THEN
   ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ (fst CANDIDATE_EDWARDS_TO_MONT_EXEC) TRUTH] "s0" "s1" THEN
   ASM_REWRITE_TAC[ADD_CLAUSES;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
   TRY(FIRST_ASSUM(fun h->MP_TAC(REWRITE_RULE[edwards_projection_code] h) THEN
       DISCH_THEN(fun t->MAP_EVERY ASSUME_TAC(CONJUNCTS t)) THEN ASM_REWRITE_TAC[] THEN NO_TAC)) in
 let local th=
   let fr=rand(concl th) in
   let inc=prove(vsubst [fr,`L:armstate->armstate->bool`;edwards_projection_frame,`G:armstate->armstate->bool`]
    `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   use(BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ (ASSUME stable) (CONJ inc th)))) in
 let machine th=MP_TAC th THEN ANTS_TAC THENL [geometry;DISCH_THEN local] in
 let rec run i=if i=4 then machine (SPEC_ALL CANDIDATE_EDWARDS_PROJECTION_RET) else
   let _,r,t,_,_,_ as line=el i edwards_schedule in
   ENSURES_SEQUENCE_TAC (mk_small_numeral t) (mid(edwards_args line::el i values)) THEN CONJ_TAC THENL
    [machine (SPEC_ALL(el i CANDIDATE_EDWARDS_PROJECTION_DISPATCHES));ALL_TAC] THEN
   ENSURES_SEQUENCE_TAC (dalek_power_at r) (mid(el(i+1) values)) THEN CONJ_TAC THENL
    [machine(REWRITE_RULE[DALEK_AFFINE_INVERSION_EXPONENT](el i calls));run(i+1)] in
 GEN_ALL(prove(mk_imp(edwards_projection_geometry,list_mk_comb(head,[hd pp;pre;post;edwards_projection_frame])),
   DISCH_THEN(fun g->ASSUME_TAC g THEN STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] g)) THEN
   SUBGOAL_THEN (dalek_region_layout edwards_write_regions `[(word pc:int64,288)]`) (STRIP_ASSUME_TAC o REWRITE_RULE[ALL;ALLPAIRS]) THENL [geometry;ALL_TAC] THEN
   SUBGOAL_THEN stable ASSUME_TAC THENL [MATCH_MP_TAC (SPEC_ALL CANDIDATE_EDWARDS_PROJECTION_CODE_STABLE) THEN geometry;ALL_TAC] THEN
   SUBGOAL_THEN `!i. i<5 ==> z i + y i <2 EXP 53` ASSUME_TAC THENL [ASM_MESON_TAC[DALEK_FIELD51_RANGES];ALL_TAC] THEN
   REWRITE_TAC dalek_power_abi THEN ENSURES_SEQUENCE_TAC `0xb45384` prefixmid THEN CONJ_TAC THENL
    [machine (SPEC_ALL CANDIDATE_EDWARDS_TO_MONT_INPUT_REP);ALL_TAC] THEN
   ENSURES_SEQUENCE_TAC (dalek_power_at 208) (mid(hd values)) THEN CONJ_TAC THENL
    [MP_TAC nativepow THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN W(fun (_,w)->
        if not(is_forall w) then geometry
        else if is_forall(snd(dest_forall w)) then MATCH_MP_TAC powercode THEN geometry
        else REWRITE_TAC[edwards_projection_code;ARITH] THEN MESON_TAC[]);
       DISCH_THEN(fun h->use h THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH]) THEN
         ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH])];run 0]));;
