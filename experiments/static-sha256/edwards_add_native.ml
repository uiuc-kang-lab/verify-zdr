let edwards_add_live =
 `read SP s=sp /\ read X29 s=word_add sp (word 256) /\ read X19 s=out /\ read X20 s=niels /\ read X21 s=point /\
   read X22 s=word 36028797018963952 /\ read X23 s=word 36028797018963664 /\ read X24 s=word 19`;;
let edwards_ptr base n = if n=0 then base else
 vsubst[base,`p:int64`;mk_small_numeral n,`n:num`] `word_add p (word n):int64`;;
let edwards_add_schedule =
 let stack=edwards_ptr `sp:int64` and curve=edwards_ptr `point:int64` and lookup=edwards_ptr `niels:int64` in
 [(0,228,stack 88,stack 8,lookup 0,`\i:num. y i+x i`,`ny:num->num`);
  (228,244,stack 128,stack 48,lookup 40,`dalek_field51_diff y x`,`nm:num->num`);
  (244,260,stack 168,curve 120,lookup 120,`t:num->num`,`nt:num->num`);
  (260,276,stack 208,curve 80,lookup 80,`z:num->num`,`nz:num->num`)];;
let edwards_add_regs (_,r,d,a,b,_,_) =
 vsubst[mk_small_numeral r,`r:num`;d,`d:int64`;a,`a:int64`;b,`b:int64`]
 `read X30 s=word(pc+r) /\ read X8 s=d /\ read X0 s=a /\ read X1 s=b`;;
let CANDIDATE_EDWARDS_ADD_DISPATCHES =
 let each (o',r,_,_,_,_,_ as line)=let s=`s:armstate` in
  let pre=mk_abs(s,mk_conj(vsubst[mk_small_numeral o',`o':num`]
    `aligned_bytes_loaded s (word pc) candidate_edwards_add_mc /\ read PC s=word(pc+o')`,edwards_add_live)) in
  let post=mk_abs(s,mk_conj(`read PC s=word 0xb45f20`,edwards_add_regs line)) in
  GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
    `pc=0xb46ff4 ==> ensures arm P Q (MAYCHANGE [PC;X0;X1;X8;X30] ,, MAYCHANGE [events])`,
    DISCH_THEN(fun loc->ARM_SIM_TAC CANDIDATE_EDWARDS_ADD_EXEC (1--((r-o')/4)) THEN
     REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN TRY(CONV_TAC WORD_RULE)))) in
 map each(tl edwards_add_schedule);;
let edwards_add_frame =
 `MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(sp,352);memory :> bytes(low,224);memory :> bytes(out,160)]`;;
let edwards_add_leaf_code = new_definition
 `edwards_add_leaf_code s <=> aligned_bytes_loaded s (word 0xb45f20) candidate_dalek_fieldmul_mc`;;
let edwards_add_writes = `[(sp:int64,352);(low,224);(out,160)]`;;
let CANDIDATE_EDWARDS_ADD_LEAF_CODE_STABLE =
 let same=dalek_framed_read edwards_add_frame [] edwards_add_writes
   `memory :> bytes(p:int64,n)` `n:num` in
 let n=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_dalek_fieldmul_mc) in
 GEN_ALL(prove(mk_imp(dalek_region_layout edwards_add_writes `[(word 0xb45f20:int64,664)]`,
   vsubst[edwards_add_frame,`frame:armstate->armstate->bool`]
   `!s t. edwards_add_leaf_code s /\ frame s t ==> edwards_add_leaf_code t`),
   REWRITE_TAC[ALL;ALLPAIRS;edwards_add_leaf_code;DALEK_CODE_AS_MEMORY;n] THEN REPEAT STRIP_TAC THEN
   MP_TAC(INST[`word 0xb45f20:int64`,`p:int64`;`664`,`n:num`] same) THEN
   ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_ADD_NATIVE =
 let s=`s:armstate` and leafcode=`edwards_add_leaf_code s` in
 let at ptr f=list_mk_comb(`dalek_field51_at`,[ptr;f;s]) in
 let product a b=vsubst[a,`a:num->num`;b,`b:num->num`] `dalek_square_limbs(dalek_mul_coeffs a b)` in
 let left (o',r,d,a,b,f,g)=at a f and right(o',r,d,a,b,f,g)=at b g in
 let out (_,_,d,_,_,f,g)=at d(product f g) in
 let results=map out edwards_add_schedule in
 let all=List.concat(map(fun line->[left line;right line]) edwards_add_schedule) in
 let vals i=fst(chop_list i results) @ snd(chop_list (2*i) all) in
 let saved=edwards_save_slots edwards_add_slots in let mid l=mk_abs(s,list_mk_conj(leafcode::edwards_add_live::saved::l)) in
 let setup=SPEC_ALL CANDIDATE_EDWARDS_ADD_INPUTS in
 let tail=INST(map2 (fun (_,_,_,_,_,f,g) name->product f g,mk_var(name,`:num->num`))
   edwards_add_schedule ["pp";"mm";"tt";"zz"]) (SPEC_ALL CANDIDATE_EDWARDS_ADD_RESULT) in
 let _,q=strip_comb(snd(dest_imp(concl setup))) and h,p=strip_comb(snd(dest_imp(concl tail))) in
 let pre=mk_abs(s,list_mk_conj(conjuncts(snd(dest_abs(el 1 q))) @ [leafcode;right(hd edwards_add_schedule)] @ snd(chop_list 3 all))) in
 let guard=`pc=0xb46ff4 /\ aligned 16 sp /\ aligned 16 low /\ word_add low (word 224):int64=sp /\
   ALLPAIRS nonoverlapping [(sp,352);(low,224);(out,160)] [(word pc,628);(word 0xb45f20,664);(point,160);(niels,160)] /\
   nonoverlapping (sp,352) (low,224) /\ nonoverlapping (sp,352) (out,160) /\ nonoverlapping (low,224) (out,160) /\
   (!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52 /\ t i<2 EXP 52 /\
                ny i<2 EXP 53 /\ nm i<2 EXP 53 /\ nz i<2 EXP 53 /\ nt i<2 EXP 53)` in
 let exec=map(fun x->CONJ(fst x) TRUTH)[CANDIDATE_EDWARDS_ADD_EXEC;CANDIDATE_DALEK_FIELDMUL_EXEC] in
 let stable=snd(dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_ADD_LEAF_CODE_STABLE))) in
 let use h=let fr=rand(concl h) in
   let inc=prove(vsubst[fr,`L:armstate->armstate->bool`;edwards_add_frame,`G:armstate->armstate->bool`]
      `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   let th=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ (ASSUME stable) (CONJ inc h))) in
   MP_TAC(REWRITE_RULE(DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi) th) THEN
   REWRITE_TAC(DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi) THEN ARM_ENSURES_SUBSUBLEMMA_TAC exec "s0" "s1" THEN
   ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN TRY(FIRST_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[edwards_add_leaf_code])) in
 let geometry=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST
    [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN NO_TAC;
     DALEK_DIFFERENTIAL_BOUND_TAC; NONOVERLAPPING_TAC] in
 let machine th=MP_TAC th THEN ANTS_TAC THENL [geometry;DISCH_THEN use] in
 let rec run i=let o',r,d,a,b,f,g as line=el i edwards_add_schedule in
   ENSURES_SEQUENCE_TAC `0xb45f20` (mid(edwards_add_regs line::vals i)) THEN CONJ_TAC THENL
    [machine(if i=0 then setup else SPEC_ALL(el (i-1) CANDIDATE_EDWARDS_ADD_DISPATCHES));ALL_TAC] THEN
   ENSURES_SEQUENCE_TAC (dalek_power_at r) (mid(vals(i+1))) THEN CONJ_TAC THENL
    [machine(SPECL[`0xb45f20`;`low:int64`;a;b;d;f;g;mk_icomb(`word:num->int64`,dalek_power_at r)]
      CANDIDATE_DALEK_FIELDMUL);if i=3 then machine tail else run(i+1)] in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd p;pre;el 2 p;edwards_add_frame])),
   REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN SUBGOAL_THEN stable ASSUME_TAC THENL [MATCH_MP_TAC (SPEC_ALL CANDIDATE_EDWARDS_ADD_LEAF_CODE_STABLE) THEN geometry;ALL_TAC] THEN REWRITE_TAC dalek_power_abi THEN run 0));;
