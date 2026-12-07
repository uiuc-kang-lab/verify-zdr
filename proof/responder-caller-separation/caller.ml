(* Base b is the actual constructor SP; all arithmetic is modulo 2^64. *)
let caller_at n=mk_comb(`word_add (b:int64)`,mk_comb(`word:num->int64`,mk_small_numeral n));;
let caller_subst=[caller_at 1200,`receiver:int64`;caller_at 960,`private:int64`;
 caller_at 104,`binding:int64`;caller_at 544,`out:int64`;
 `word_sub b (word 5648):int64`,`ms:int64`;`word 0xb0e724:int64`,`lr:int64`];;
let caller_inst=vsubst caller_subst;;
let caller_stack_map =
 `(!i. i < 3312 ==> onstack(word_add b (word i):int64)) /\
   (!i. i < 9393792 ==> ~onstack(word_add (word 0x200000) (word i))) /\
   (!i. i < 21448 ==> ~onstack(word_add (word 0xbabc38) (word i)))`;;
let caller_ro=`word 0x200000:int64`,`9393792`
and caller_rw=`word 0xbabc38:int64`,`21448`;;
let caller_seg= `b:int64`,`3312`;;
let map_separation target=prove(mk_imp(caller_stack_map,apart caller_seg target),
  REWRITE_TAC[NONOVERLAPPING] THEN MESON_TAC[]);;
let caller_contains (p,k) (base,n) =
 let goal=list_mk_icomb "contained"[mk_pair(p,k);mk_pair(base,n)] in
 prove(goal,REWRITE_TAC[CONTAINED_QFREE;DIMINDEX_64;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
       WORD_RULE `word_sub(word_add b k) b=k`] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;
let caller_region_proof (p,k) (q,n) =
 let p=caller_inst p in
 let segment=if dest_small_numeral(rand q)<0xbabc38 then caller_ro else caller_rw in
 let first=MP (map_separation segment) (ASSUME caller_stack_map) in
 let small=ISPECL[fst caller_seg;snd caller_seg;fst segment;snd segment;p;k;q;n]NONOVERLAPPING_SUBREGIONS in
 MP small (CONJ first (CONJ(caller_contains (p,k) caller_seg)(caller_contains(q,n)segment)));;
let caller_disjoint_facts=flat(allpairs(fun x y->[caller_region_proof x y]) dynamic patch_ranges);;
let caller_guard=caller_inst dyn_guard;;
let CALLER_STACK_IMAGE_SEPARATION=GEN_ALL(prove(mk_imp(caller_stack_map,caller_guard),
 DISCH_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
 FIRST(map ACCEPT_TAC caller_disjoint_facts)));;

let caller_tail_mc = define_word_list "responder_caller_tail_mc"
   (term_of_bytes(load_file(Filename.concat(Sys.getenv "ZDR_TRANSFER_DIR")"call_tail.bin")));;
let caller_tail_exec=ARM_MK_EXEC_RULE caller_tail_mc;;
let caller_symbolic_tail=prove
 (`!pc b m. ensures arm
    (\s. aligned_bytes_loaded s (word pc) responder_caller_tail_mc /\
         read PC s=word pc /\ read SP s=b /\ read X29 s=word_add b(word 1056) /\
         read X21 s=word_add b(word 1200) /\ read memory s=m)
    (\t. read PC t=word(pc+18446744073709525460) /\ read SP t=b /\ read X30 t=word(pc+24) /\
         read X0 t=word_add b(word 1200) /\ read X1 t=word_add b(word 960) /\
         read X2 t=word_add b(word 32) /\ read X3 t=word_add b(word 104) /\
         read X8 t=word_add b(word 544) /\ read memory t=m)
    (MAYCHANGE [PC;X30;X0;X1;X2;X3;X8] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC caller_tail_exec (1--6) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN TRY WORD_ARITH_TAC);;

let CALLER_NATIVE_CONSTRUCTOR_ARGUMENTS=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
 (SPEC `0xb0e70c` caller_symbolic_tail);;

(* The caller-supplied part of the constructor precondition consists exactly
   of its register conditions. The remainder comes from one pre-tail memory. *)
let caller_pre=caller_inst pre;;
let caller_s,caller_body=dest_abs caller_pre;;
let contains_register term=exists(fun r->vfree_in caller_s term &&
  can(find_term(fun t->t=vsubst[caller_s,state](caller_inst r)))term) regs;;
let caller_regs,caller_data=partition contains_register (conjuncts caller_body);;
if length caller_regs<>7 then failwith "constructor register split";;
let caller_mem=`m:(int64->byte)`;;
let read_mem_in s=list_mk_icomb "read"[`memory`;s];;
let caller_data_at t =vsubst[t,caller_s](list_mk_conj caller_data);;

(* Expand the exact parent data-domain definitions and exhibit a predicate
   solely of the underlying memory. Fail if anything else uses the state. *)
let data_normal t=
  let th=normalization(caller_data_at t) in
  TRANS th (REWRITE_CONV[READ_COMPONENT_COMPOSE](rhs(concl th)));;
let caller_source=`source:armstate` and caller_target=`target:armstate`;;
let data_pred s=let t=rhs(concl(data_normal s)) in
 let m=subst[caller_mem,read_mem_in s]t in
 if vfree_in s m then failwith "data depends on more than memory" else m;;
let caller_data_m=data_pred caller_source;;
let dguard=caller_inst geometry;;
let tail=SPEC_ALL CALLER_NATIVE_CONSTRUCTOR_ARGUMENTS;;
let _,tail_args=strip_comb(concl tail);;
let tail_pre=el 1 tail_args and tail_post=el 2 tail_args;;
let call_native=MP(SPECL(map caller_inst args)(ASSUME parent_statement))(ASSUME dguard);;
let callee_entry=mk_comb(caller_pre,caller_target);;
let pre_shape=prove(mk_imp(mk_conj(mk_comb(tail_post,caller_target),caller_data_m),callee_entry),
  BETA_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN TRY WORD_ARITH_TAC THEN NO_TAC) THEN
  CONV_TAC (normalization THENC REWRITE_CONV[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[]);;
(* The inner service frame starts at the actual call, after executing BL. *)
let tail_ok=ASSUME(mk_comb(tail_post,caller_target));;
let true_entry=MP pre_shape (CONJ tail_ok(ASSUME caller_data_m));;
let original_live = SPEC caller_target (REWRITE_RULE[ensures]call_native);;
let live_run = MP original_live (EQ_MP(BETA_CONV(concl true_entry)) true_entry);;
let profile_return=MP(SPEC_ALL SERVICE_CONSTRUCTOR_OVERLAY_RETURN)(ASSUME parent_statement);;
let mapped=MP(SPECL(map caller_inst args)profile_return)(ASSUME dguard);;
let guard_rule=MP(SPEC_ALL CALLER_STACK_IMAGE_SEPARATION)(ASSUME caller_stack_map);;
let restored=MP mapped guard_rule;;
let alternate=MP(SPECL(caller_target::values)restored)true_entry;;
let outcome=CONJ live_run (GENL values alternate);;
let reached=CONJ tail_ok outcome;;
let observed=GEN caller_target(DISCH(concl tail_ok)reached);;
let tail_model=REWRITE_RULE[ensures]tail;;
let prefix=SPEC caller_source tail_model;;
let start_pred=fst(dest_imp(concl prefix));;
let prefix_run=MP prefix(ASSUME start_pred);;
let _,ps=strip_comb(concl prefix_run);;
let terminal=el 1 ps and origin=el 2 ps;;
let goal_at=mk_abs(caller_target,concl reached);;
let monotone=ISPECL[step;terminal;goal_at]EVENTUALLY_MONO;;
let antecedent=mk_comb(terminal,caller_target);;
let seen=CONJUNCT1(CONV_RULE BETA_CONV (ASSUME antecedent));;
let both=MP (SPEC caller_target observed)
   (EQ_MP(SYM(BETA_CONV(mk_comb(tail_post,caller_target))))seen);;
let entail=GEN caller_target (DISCH antecedent
  (EQ_MP(SYM(BETA_CONV(mk_comb(goal_at,caller_target))))both));;
let CALLER_REACHED_OVERLAY_RETURN=GEN_ALL(DISCH parent_statement
 (DISCH dguard (DISCH caller_stack_map (DISCH caller_data_m (DISCH start_pred (MP(SPEC origin (MP monotone entail))prefix_run))))));;
check_axioms();;
show "CALLER_STACK_IMAGE_SEPARATION" CALLER_STACK_IMAGE_SEPARATION;;
show "CALLER_NATIVE_CONSTRUCTOR_ARGUMENTS" CALLER_NATIVE_CONSTRUCTOR_ARGUMENTS;;
show "CALLER_REACHED_OVERLAY_RETURN" CALLER_REACHED_OVERLAY_RETURN;;
print_endline "ZDR_CALLER_COMPLETE";;
