let edwards_niels_copy = new_definition
 `edwards_niels_copy sp row s <=> !k. k<8 ==> !j. j<10 ==>
   read(memory :> bytes128(word_add sp (word(16+160*k+16*j)))) s =
     word_join ((row:num->int64)(2*j+1)) (row(2*j))`;;
let CANDIDATE_EDWARDS_TABLE_FILL =
 let s=`s:armstate` and f=`row:num->int64` in
 let read j=let p=edwards_select_offset `sp:int64` (1624+8*j) in mk_eq(edwards_select_read `bytes64` p,mk_comb(f,mk_small_numeral j)) in
 let regs=list_mk_conj(map2(fun n j->mk_eq(list_mk_icomb "read"[mk_const("X"^string_of_int n,[]);s],mk_comb(f,mk_small_numeral j)))
  [19;22;27;28;24](5--9)) in
 let pre=mk_abs(s,list_mk_conj[`aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\
    read PC s=word(pc+240) /\ read SP s=sp /\ read X29 s=word_add sp (word 1792)`;regs;list_mk_conj(map read(0--4 @ 10--19))]) in
 let post=mk_abs(s,`read PC s=word(pc+776) /\ read SP s=sp /\ read X26 s=word 0 /\
   read X27 s=word_add sp (word 1464) /\ read X28 s=word_add sp (word 1304) /\ edwards_niels_copy sp row s`) in
 let vec j st=let p=edwards_select_offset `sp:int64` (1624+8*j) in let g=vsubst[st,s](mk_eq(edwards_select_read `bytes128` p,edwards_row_vector f j)) in
   SUBGOAL_THEN g ASSUME_TAC THENL
    [ASM_REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC] in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `aligned 16 sp /\ nonoverlapping(sp,1888)(word pc,1260) ==> ensures arm P Q
   (MAYCHANGE[PC;X26;X27;X28] ,, MAYCHANGE[Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19] ,,
    MAYCHANGE[memory :> bytes(word_add sp (word 16),1280);memory :> bytes(word_add sp (word 1664),40)] ,, MAYCHANGE[events])`,
 STRIP_TAC THEN REWRITE_TAC[edwards_niels_copy] THEN ENSURES_INIT_TAC "s0" THEN
 MAP_EVERY(fun j->vec j `s0:armstate`)[0;2;10;12;14;16;18] THEN
 ARM_STEPS_TAC CANDIDATE_EDWARDS_TABLE_EXEC (1--16) THEN
 MAP_EVERY(fun j->vec j `s16:armstate`)[0;2;4;6;8;10;12;14;16;18] THEN
 ARM_STEPS_TAC CANDIDATE_EDWARDS_TABLE_EXEC (17--134) THEN ENSURES_FINAL_STATE_TAC THEN
 ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN
 CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ARITH]));;
