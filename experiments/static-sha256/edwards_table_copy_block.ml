let edwards_copy_counter = new_definition
 `edwards_copy_counter i:int64 = word_sub (word 1136) (word(64*i))`;;
let EDWARDS_COPY_BRANCH = prove
 (`!i. i<18 ==> (64 < val(edwards_copy_counter i) <=> SUC i<18) /\
   ((64 <= val(edwards_copy_counter i) /\ ~(val(edwards_copy_counter(SUC i))=0)) <=> SUC i<18) /\
   (word_sub(edwards_copy_counter i)(word 64):int64=edwards_copy_counter(SUC i))`,
  REWRITE_TAC[edwards_copy_counter] THEN CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)));;
let CANDIDATE_EDWARDS_COPY1280_BLOCK =
 let s=`s:armstate` and f=`f:num->int64` and d=`dst:int64` and p=`src:int64` in
 let first=`m:num` and next=`m+8` in
 let pre=mk_abs(s,list_mk_conj[`aligned_bytes_loaded s (word pc) candidate_edwards_long_memcpy_mc /\
   read PC s=word(pc+304) /\ read X1 s=src /\ read X3 s=dst /\ read X2 s=edwards_copy_counter i`;
   edwards_copy_registers f first;edwards_copy_cells p 2 f next 8]) in
 let post=mk_abs(s,list_mk_conj[`read PC s=word(pc+if SUC i<18 then 304 else 344) /\
   read X1 s=word_add src (word 64) /\ read X3 s=word_add dst (word 64) /\ read X2 s=edwards_copy_counter(SUC i)`;
   edwards_copy_registers f next;edwards_copy_cells d 2 f first 8]) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
   `i<18 /\ nonoverlapping(word_add dst (word 16),64)(word pc,396) /\
    nonoverlapping(word_add dst (word 16),64)(word_add src (word 16),64) ==> ensures arm P Q
    (MAYCHANGE[PC;X1;X2;X3;X6;X7;X8;X9;X10;X11;X12;X13] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE[memory :> bytes(word_add dst (word 16),64)] ,, MAYCHANGE[events])`,
 STRIP_TAC THEN STRIP_ASSUME_TAC(MP (SPEC `i:num` EDWARDS_COPY_BRANCH) (ASSUME `i<18`)) THEN
 REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_LONG_MEMCPY_EXEC (1--10) THEN
 ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH;GSYM WORD_ADD] THEN
 CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
 ASM_CASES_TAC `SUC i<18` THEN ASM_REWRITE_TAC[] THEN
 CONV_TAC(TOP_DEPTH_CONV NUM_RED_CONV) THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE)));;
let CANDIDATE_EDWARDS_COPY1280_TAIL =
 let s=`s:armstate` and f=`f:num->int64` and d=`dst:int64` and p=`src:int64` in
 let pre=mk_abs(s,list_mk_conj[`aligned_bytes_loaded s (word pc) candidate_edwards_long_memcpy_mc /\
   read PC s=word(pc+344) /\ read X3 s=word_add dst (word 1152) /\ read X4 s=word_add src (word 1280) /\
   read X5 s=word_add dst (word 1280) /\ read X30 s=lr`; edwards_copy_registers f `146`;edwards_copy_cells p 152 f `152` 8]) in
 let post=mk_abs(s,mk_conj(`read PC s=lr`,edwards_copy_cells d 146 f `146` 14)) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `nonoverlapping(word_add dst (word 1168),112)(word pc,396) /\
   nonoverlapping(word_add dst (word 1168),112)(word_add src (word 1216),64) ==> ensures arm P Q
   (MAYCHANGE[PC;X6;X7;X8;X9;X10;X11;X14;X15] ,,
    MAYCHANGE[memory :> bytes(word_add dst (word 1168),112)] ,, MAYCHANGE[events])`,
 REWRITE_TAC[ARITH] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_LONG_MEMCPY_EXEC (1--13) THEN
 ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ARITH;WORD_ADD_ASSOC_CONSTS]));;
