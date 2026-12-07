let dalek_affine_value_frame =
 `MAYCHANGE [SP;X18;X19;X20;X21;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(sp,208);memory :> bytes((work:int64),1040);memory :> bytes(out,32)]`;;
let dalek_affine_domain_stable = vsubst [dalek_affine_value_frame,`frame:armstate->armstate->bool`]
 `!s t. (D:armstate->bool) s /\ (frame:armstate->armstate->bool) s t ==> D t`;;
let dalek_affine_value_layout =
 `pc=0xb455f0 /\ aligned 16 sp /\ word_add work (word 1040):int64 = sp /\
  ALLPAIRS nonoverlapping [(sp,208);(work,1040);(out,32)] [(word pc,484);(point,80)] /\
  nonoverlapping (sp,208) (work,1040) /\ nonoverlapping (sp,208) (out,32) /\
  nonoverlapping (work,1040) (out,32)`;;
let dalek_affine_leaf (offset,ret,target,d,a,b as line) =
 let s = `s:armstate` and u = `u:num` and v = `v:num` in
 let vars,inputs,results,dest,len = if offset=0 then
   [u],[dalek_power_rep b u],[dalek_power_rep a `dalek_field_power u (2 EXP 250-1)`;
     dalek_power_rep (dalek_affine_stack 80) `dalek_field_power u 11`],a,80
  else if offset=44 then [u],[dalek_power_rep a u],
    [dalek_power_rep d `u EXP (2 EXP 5) MOD (2 EXP 255-19)`],d,40
  else [u;v],[dalek_power_rep a u;dalek_power_rep b v],
    [dalek_power_rep d `(u*v) MOD (2 EXP 255-19)`],d,40 in
 let pre=mk_abs(s,list_mk_conj(`(D:armstate->bool) s` :: vsubst [mk_small_numeral target,`t:num`]
   `read PC s = word t /\ read SP s = sp` :: dalek_affine_call line :: inputs)) in
 let post=mk_abs(s,list_mk_conj(`(D:armstate->bool) s` :: vsubst [mk_small_numeral ret,`r:num`]
   `read PC s = word(pc+r)` :: results)) in
 list_mk_forall(vars,vsubst [pre,`P:armstate->bool`;post,`Q:armstate->bool`;dest,`d:int64`;mk_small_numeral len,`n:num`]
  `ensures arm P Q (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(d,n);memory :> bytes((work:int64),1040)])`);;

let CANDIDATE_DALEK_AFFINE_INVERSION_SUBROUTINE =
 let s = `s:armstate` and domain = `(D:armstate->bool) s` in
 let x = `x:num` and z = `z:num` in
 let first = `dalek_field_power z (2 EXP 250 - 1)` and second = `dalek_field_power z 11` in
 let sq = vsubst [first,`a:num`] `a EXP (2 EXP 5) MOD (2 EXP 255-19)` in
 let inv = `dalek_field_power z (2 EXP 255-21)` in
 let value = `(x * dalek_field_power z (2 EXP 255-21)) MOD (2 EXP 255-19)` in
 let field off = dalek_power_rep (dalek_affine_stack off) in
 let xmem=dalek_power_rep `point:int64` x and zmem=dalek_power_rep `word_add point (word 40):int64` z in
 let vals=[[xmem;zmem];[xmem;field 40 first;field 80 second];[xmem;field 120 sq;field 80 second];
           [xmem;field 0 inv];[field 40 value]] in
 let args=[[z];[first];[sq;second];[x;inv]] in
 let leaves=map dalek_affine_leaf dalek_affine_schedule in
 let guard=list_mk_conj [dalek_affine_value_layout;dalek_affine_domain_stable;list_mk_conj leaves] in
 let pre=mk_abs(s,list_mk_conj(conjuncts
   `aligned_bytes_loaded s (word pc) candidate_dalek_affine_mc /\ read PC s = word pc /\
    (D:armstate->bool) s /\ read SP s = word_add sp (word 208) /\ read X0 s = point /\ read X8 s = out /\
    read X29 s = fp /\ read X30 s = lr /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19` @ [xmem;zmem])) in
 let last=INST [value,`v:num`] (SPEC_ALL CANDIDATE_DALEK_AFFINE_ENCODE_REP) in
 let head,parts=strip_comb (snd(dest_imp(concl last))) in
 let retpost=mk_abs(s,mk_conj(snd(dest_abs(el 2 parts)),domain)) in
 let simps=dalek_field51_rep::dalek_field51_read::dalek_power_abi in
 let use th=MP_TAC(REWRITE_RULE simps th) THEN REWRITE_TAC simps THEN
   ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ (fst CANDIDATE_DALEK_AFFINE_EXEC) TRUTH] "s0" "s1" THEN
   ASM_REWRITE_TAC[ADD_CLAUSES;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] in
 let local th=
   let fr=rand(concl th) in
   let inc=prove(vsubst [fr,`frame:armstate->armstate->bool`;dalek_affine_value_frame,`G:armstate->armstate->bool`]
        `(frame:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   use(BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ (ASSUME dalek_affine_domain_stable) (CONJ inc th)))) in
 let machine th=MP_TAC th THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);DISCH_THEN local] in
 let mid values=mk_abs(s,list_mk_conj(dalek_affine_power_live::dalek_affine_power_saved::domain:: values)) in
 let rec run i=if i=4 then machine last else
   let _,r,t,_,_,_ as line=el i dalek_affine_schedule in
   ENSURES_SEQUENCE_TAC (mk_small_numeral t) (mid(dalek_affine_call line :: el i vals)) THEN
   CONJ_TAC THENL [machine (SPEC_ALL(el i CANDIDATE_DALEK_AFFINE_DISPATCHES));ALL_TAC] THEN
   ENSURES_SEQUENCE_TAC (dalek_power_at r) (mid(el (i+1) vals)) THEN CONJ_TAC THENL
    [use(REWRITE_RULE[DALEK_AFFINE_INVERSION_EXPONENT] (SPECL(el i args)(ASSUME(el i leaves))));run(i+1)] in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[hd parts;pre;retpost;dalek_affine_value_frame])),
   DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ALL;ALLPAIRS]) STRIP_ASSUME_TAC) THEN
   REWRITE_TAC dalek_power_abi THEN run 0));;
