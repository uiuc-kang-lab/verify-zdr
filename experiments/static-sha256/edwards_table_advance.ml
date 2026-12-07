(* Insert the next Niels row at slot+160 and branch back exactly six times.
   The seventh insertion falls through to the final 1280 byte copy. *)
let CANDIDATE_EDWARDS_TABLE_ADD_CALL = prove
 (`!pc sp point off. pc=0xb46b08 /\ aligned 16 sp ==>
    ensures arm (\s. aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\ read PC s=word(pc+776) /\
      read SP s=sp /\ read X29 s=word_add sp (word 1792) /\ read X26 s=off /\
      read(memory :> bytes64(word_add sp (word 8))) s=point)
     (\s. read PC s=word 0xb46ff4 /\ read X30 s=word(pc+800) /\ read X0 s=point /\
       read X8 s=word_add sp (word 1624) /\ read X1 s=word_add(word_add sp (word 16))off /\
       read X22 s=word_add(word_add sp (word 16))off)
     (MAYCHANGE[PC;X0;X1;X8;X9;X22;X30] ,, MAYCHANGE[events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun g->let loc,al=CONJ_PAIR g in ASSUME_TAC al THEN
   ARM_SIM_TAC CANDIDATE_EDWARDS_TABLE_EXEC (1--6) THEN
   REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN TRY(CONV_TAC WORD_RULE)));;
let CANDIDATE_EDWARDS_TABLE_ADVANCE =
 let s=`s:armstate` and f=`row:num->int64` in
 let read j=let p=edwards_select_offset `sp:int64` (1304+8*j) in mk_eq(edwards_select_read `bytes64` p,mk_comb(f,mk_small_numeral j)) in
 let regs=list_mk_conj(map2(fun n j->mk_eq(list_mk_icomb "read"[mk_const("X"^string_of_int n,[]);s],mk_comb(f,mk_small_numeral j)))
  [24;21;20;23;19](5--9)) in
 let pre=mk_abs(s,list_mk_conj[`aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\
    read PC s=word(pc+1080) /\ read SP s=sp /\ read X22 s=slot /\ read X26 s=word(160*k)`;regs;list_mk_conj(map read(0--4 @ 10--19))]) in
 let cell j=let p=edwards_select_offset `slot:int64` (160+8*j) in mk_eq(edwards_select_read `bytes128` p,edwards_row_vector f j) in
 let post=mk_abs(s,mk_conj(`read PC s=word(pc+(if k=6 then 1212 else 776)) /\ read X26 s=word(160*(k+1))`,
  list_mk_conj(map cell [0;2;4;6;8;10;12;14;16;18]))) in
 let vec j st=let p=edwards_select_offset `sp:int64` (1304+8*j) in
   SUBGOAL_THEN(vsubst[st,s](mk_eq(edwards_select_read `bytes128` p,edwards_row_vector f j))) ASSUME_TAC THENL
    [ASM_REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC] in
 let last=prove(`!k. k<7 ==> (val(word(160*k+18446744073709550656):int64)=0 <=> k=6)`,
   CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV))) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `aligned 16 sp /\ k<7 /\ nonoverlapping(sp,1888)(word pc,1260) /\
   nonoverlapping(word_add slot (word 160),160)(word pc,1260) /\
   nonoverlapping(word_add slot (word 160),160)(word_add sp (word 1304),160) ==>
    ensures arm P Q (MAYCHANGE[PC;X8;X26] ,, MAYCHANGE[Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE[memory :> bytes(word_add sp (word 1344),40);memory :> bytes(word_add slot (word 160),160)] ,, MAYCHANGE[events])`,
 STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN MAP_EVERY(fun j->vec j `s0:armstate`)[0;2;10;12;14;16;18] THEN
 ARM_STEPS_TAC CANDIDATE_EDWARDS_TABLE_EXEC (1--9) THEN MAP_EVERY(fun j->vec j `s9:armstate`)[4;6;8] THEN
 ARM_STEPS_TAC CANDIDATE_EDWARDS_TABLE_EXEC (10--33) THEN ENSURES_FINAL_STATE_TAC THEN
 ASM_SIMP_TAC[WORD_ADD_ASSOC_CONSTS;ARITH;GSYM WORD_ADD;last;ARITH_RULE `160*(k+1)=160*k+160`] THEN
 ASM_CASES_TAC `k=6` THEN ASM_REWRITE_TAC[]));;
