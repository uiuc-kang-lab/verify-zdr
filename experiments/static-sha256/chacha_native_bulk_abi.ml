(* The stream wrapper keeps its object, pointers, length and remainder in callee-saved registers across ApplyBlocksCtx. *)
let chacha20_bulk_register_bank = new_definition
 `chacha20_bulk_register_bank (bank:num->int64) s <=>
    read X19 s = bank 19 /\
    read X20 s = bank 20 /\
    read X21 s = bank 21 /\
    read X22 s = bank 22 /\
    read X23 s = bank 23 /\
    read X24 s = bank 24 /\
    read X25 s = bank 25 /\
    read X26 s = bank 26 /\
    read X27 s = bank 27 /\
    read X28 s = bank 28`;;
let chacha20_bulk_spilled_bank = new_definition
 `chacha20_bulk_spilled_bank sp (bank:num->int64) s <=>
    read (memory :> bytes64(word_add sp (word 96))) s = bank 28 /\
    read (memory :> bytes64(word_add sp (word 104))) s = bank 27 /\
    read (memory :> bytes64(word_add sp (word 112))) s = bank 26 /\
    read (memory :> bytes64(word_add sp (word 120))) s = bank 25 /\
    read (memory :> bytes64(word_add sp (word 128))) s = bank 24 /\
    read (memory :> bytes64(word_add sp (word 136))) s = bank 23 /\
    read (memory :> bytes64(word_add sp (word 144))) s = bank 22 /\
    read (memory :> bytes64(word_add sp (word 152))) s = bank 21 /\
    read (memory :> bytes64(word_add sp (word 160))) s = bank 20 /\
    read (memory :> bytes64(word_add sp (word 168))) s = bank 19`;;
let chacha20_attach_bank run before after =
  let g,e=dest_imp(concl(SPEC_ALL run)) in let h,a=strip_comb e in
  let add p b = let s,old=dest_abs p in mk_abs(s,list_mk_conj(conjuncts old @ [mk_comb(b,s)])) in
  let goal=mk_imp(g,list_mk_comb(h,[hd a;add(el 1 a) before;add(el 2 a) after;el 3 a])) in
  list_mk_forall(frees goal,goal);;

let CANDIDATE_CHACHA20_BULK_ENTER_BANK = prove
 (chacha20_attach_bank CANDIDATE_CHACHA20_BULK_ENTER
    `chacha20_bulk_register_bank bank` `chacha20_bulk_spilled_bank sp bank`,
   REWRITE_TAC[FORALL_PAIR_THM;chacha20_bulk_register_bank;chacha20_bulk_spilled_bank;chacha20_bulk_outer_regs;
      chacha20_words_at;chacha20_bulk_cache;chacha20_bulk_saved;ALLPAIRS;ALL] THEN
   REPEAT STRIP_TAC THEN SUBGOAL_THEN `~(val(word n:int64)=0)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC;ALL_TAC] THEN
   ARM_SIM_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC (1--28) THEN ASM_REWRITE_TAC[CHACHA20_ZX32]);;

let CANDIDATE_CHACHA20_BULK_LEAVE_BANK = prove
 (chacha20_attach_bank CANDIDATE_CHACHA20_BULK_LEAVE
    `chacha20_bulk_spilled_bank sp bank` `chacha20_bulk_register_bank bank`,
   REWRITE_TAC[chacha20_bulk_register_bank;chacha20_bulk_spilled_bank] THEN
   REPEAT STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC (1--11) THEN ASM_REWRITE_TAC[CHACHA20_ZX32]);;

let chacha20_bulk_bank_stable frame defs areas =
  let slot=dalek_framed_read frame defs areas `memory :> bytes64(p:int64)` `8` in
  let guard=dalek_region_layout areas `[(sp:int64,176)]` in
  let spec=vsubst[frame,`changes:armstate->armstate->bool`]
    `!s t. chacha20_bulk_spilled_bank sp bank s /\ changes s t ==> chacha20_bulk_spilled_bank sp bank t` in
  GEN_ALL(prove(mk_imp(guard,spec),REWRITE_TAC[chacha20_bulk_spilled_bank;ALL;ALLPAIRS] THEN
    REPEAT(FIRST[GEN_TAC;DISCH_THEN STRIP_ASSUME_TAC]) THEN
    MAP_EVERY (fun n ->let a=mk_binop `word_add:int64->int64->int64` `sp:int64` (mk_comb(`word:num->int64`,mk_small_numeral n)) in
      MP_TAC(INST[a,`p:int64`] slot) THEN ANTS_TAC THENL
        [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_TAC]) [96;104;112;120;128;136;144;152;160;168] THEN
    ASM_REWRITE_TAC[]));;

let chacha20_keep_bank run steady =
  let run=SPEC_ALL run and steady=SPEC_ALL steady in
  let g=mk_conj(fst(dest_imp(concl run)),fst(dest_imp(concl steady))) in let a,b=CONJ_PAIR(ASSUME g) in
  GEN_ALL(DISCH g (BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ (MP steady b) (MP run a)))));;

let CANDIDATE_CHACHA20_STEP_BANK_ROWS =
  let stable=chacha20_bulk_bank_stable `chacha20_bulk_one_frame dest` [chacha20_bulk_one_frame;SOME_FLAGS] `[(dest:int64,64)]` in
  chacha20_keep_bank CANDIDATE_CHACHA20_STEP_ROWS
     (INST[`chacha20_bulk_address dst i`,`dest:int64`] (SPEC_ALL stable));;

let CANDIDATE_CHACHA20_BACK_BANK_ROWS =
  chacha20_keep_bank CANDIDATE_CHACHA20_BACK_ROWS
    (chacha20_bulk_bank_stable (chacha20_run_frame CANDIDATE_CHACHA20_BULK_BACK) [] `[(word 0:int64,0)]`);;

let CANDIDATE_CHACHA20_ENTER_BANK_ROWS =
  chacha20_add_rows CANDIDATE_CHACHA20_BULK_ENTER_BANK CANDIDATE_CHACHA20_ENTER_PRESERVES `0` `0`;;
let CANDIDATE_CHACHA20_LEAVE_BANK_ROWS =
  chacha20_add_rows CANDIDATE_CHACHA20_BULK_LEAVE_BANK CANDIDATE_CHACHA20_LEAVE_PRESERVES `n:num` `n:num`;;
let CANDIDATE_CHACHA20_BULK_BLOCKS_ABI =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let msg=mk_var("msg",mk_fun_ty `:num` (type_of v)) in
  let finish=INST [mk_binop `word_add:int32->int32->int32` (mk_comb(`chacha20_counter`,v)) `word n:int32`,`ctr:int32`]
                  (SPEC_ALL CANDIDATE_CHACHA20_LEAVE_BANK_ROWS) in
  let rows th i s = SPECL [`src:int64`;`dst:int64`;v;msg;`n:num`;i;s] th in
  let empty=prove(`!a b:int64 n. nonoverlapping (a,0) (b,n)`,SIMP_TAC[NONOVERLAPPING_TRIVIAL]) in
  let geometry=REWRITE_TAC[ALLPAIRS;ALL;empty] THEN REPEAT STRIP_TAC THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
    REWRITE_TAC[chacha20_bulk_address] THEN NONOVERLAPPING_TAC in
  let apply run before after =
    MP_TAC run THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN
    REWRITE_TAC[chacha20_bulk_one_frame;SOME_FLAGS;CHACHA20_CACHE_ADVANCE;CHACHA20_ADVANCE_STEP;
                CHACHA20_ADVANCE_ZERO] THEN
    MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN CONJ_TAC THENL [before;ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[chacha20_bulk_address] THEN SUBSUMED_MAYCHANGE_TAC;after] in
  let straightforward = REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CHACHA20_ROWS_EMPTY;CHACHA20_ROWS_FULL] in
  prove
  (chacha20_attach_bank CANDIDATE_CHACHA20_BULK_BLOCKS
    `chacha20_bulk_register_bank bank` `chacha20_bulk_register_bank bank`,
  REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_bulk_geometry;ALLPAIRS;ALL;SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN SUBGOAL_THEN `~(n=0) /\ n<2 EXP 64` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `n:num` `pc+112` `pc+828`
    `\i s. read SP s=sp /\ read X20 s=word i /\ chacha20_bulk_outer_regs (chacha20_advance i v) s /\
           chacha20_bulk_cache sp v s /\ chacha20_bulk_saved sp core src dst n link s /\
           chacha20_bulk_rows src dst v msg n i i s /\ chacha20_bulk_spilled_bank sp bank s /\ (i=0 \/ (read ZF s <=> i=n))` THEN
  ASM_REWRITE_TAC[CHACHA20_ADVANCE_ZERO] THEN REPEAT CONJ_TAC THENL
   [apply (SPEC_ALL CANDIDATE_CHACHA20_ENTER_BANK_ROWS) straightforward straightforward;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    apply (SPEC_ALL CANDIDATE_CHACHA20_STEP_BANK_ROWS)
     (X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN MP_TAC(rows CHACHA20_ROWS_SPLIT `i:num` `s:armstate`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[])
     (MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN STRIP_TAC THEN MP_TAC(rows CHACHA20_ROWS_JOIN `i:num` `t:armstate`) THEN ASM_REWRITE_TAC[]);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN apply (SPEC_ALL CANDIDATE_CHACHA20_BACK_BANK_ROWS)
     (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]) straightforward;
    apply finish
      (X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[chacha20_bulk_saved]) THEN
       MP_TAC(SPECL[mk_comb(`chacha20_advance n`,v);`s:armstate`] CHACHA20_OUTER_COUNTER) THEN
       ASM_REWRITE_TAC[CHACHA20_COUNTER_ADVANCE] THEN ASM_MESON_TAC[])
      (REWRITE_TAC[CHACHA20_ROWS_FULL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
       FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[])]);;
let CANDIDATE_CHACHA20_BULK_SUBROUTINE =
  let old=SPEC_ALL CANDIDATE_CHACHA20_BULK_BLOCKS in
  let guard,ens=dest_imp(concl old) in let h,a=strip_comb ens in
  let saved=map (fun k->"saved_x"^string_of_int k,mk_const("X"^string_of_int k,[])) (19--28) in
  let bank=mk_abs(`i:num`,itlist (fun k b->mk_cond(mk_eq(`i:num`,mk_small_numeral k),
        mk_var("saved_x"^string_of_int k,`:int64`),b)) (19--28) `word 0:int64`) in
  let detailed=CONV_RULE(DEPTH_CONV NUM_EQ_CONV)
    (BETA_RULE(REWRITE_RULE[chacha20_bulk_register_bank]
                (INST[bank,`bank:num->int64`] (SPEC_ALL CANDIDATE_CHACHA20_BULK_BLOCKS_ABI)))) in
  let detailed=REWRITE_RULE[] detailed in
  let narrow=`MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X30] ,,
    MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(sp,176);memory :> bytes(dst,64*n);memory :> bytes(word_add core (word 48),4)] ,,
    MAYCHANGE [events]` in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 1 a;el 2 a;narrow])),
    DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,r)->ENSURES_PRESERVED_TAC name r) saved THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS] (MP detailed (ASSUME guard))) THEN MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN
    BETA_TAC THEN CONJ_TAC THENL [REPEAT GEN_TAC THEN CONV_TAC TAUT;ALL_TAC] THEN
    CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;REPEAT GEN_TAC THEN CONV_TAC TAUT]));;
