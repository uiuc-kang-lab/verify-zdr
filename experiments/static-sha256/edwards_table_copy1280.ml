(* The table constructor copies its eight 160-byte rows to the aligned
   scalar-multiplication frame. This symbol also contains the short paths
   used by SHA, but this length jumps directly to the long path at +256. *)
let candidate_edwards_long_memcpy_mc = define_word_list "candidate_edwards_long_memcpy_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_MEMCPY_BIN")));;
let CANDIDATE_EDWARDS_LONG_MEMCPY_EXEC=ARM_MK_EXEC_RULE candidate_edwards_long_memcpy_mc;;
let edwards_copy_read p j=let addr=edwards_select_offset p (8*j) in
 list_mk_icomb "read" [list_mk_icomb ":>" [`memory:(armstate,int64->byte)component`;mk_icomb(`bytes64`,addr)];`s:armstate`];;
let edwards_copy_index start j=if j=0 then start else mk_binary "+" (start,mk_small_numeral j);;
let edwards_copy_registers f first = list_mk_conj(map(fun j->mk_eq(
 list_mk_icomb "read" [mk_const("X"^string_of_int(6+j),[]);`s:armstate`],
 mk_comb(f,edwards_copy_index first j)))(0--7));;
let edwards_copy_cells p offset f first count = list_mk_conj(map(fun j->mk_eq(
 edwards_copy_read p (offset+j),mk_comb(f,edwards_copy_index first j)))(0--(count-1)));;
let EDWARDS_COPY_ALIGNED = prove
 (`!p:int64. aligned 16 p ==>
   word_and p (word 15)=word 0 /\ word_and p (word 18446744073709551600)=p`,
 GEN_TAC THEN REWRITE_TAC[aligned] THEN STRIP_TAC THEN
 SUBGOAL_THEN `word_and p (word 15):int64=word 0` ASSUME_TAC THENL
  [ONCE_REWRITE_TAC[GSYM(ARITH_RULE `2 EXP 4-1=15`)] THEN REWRITE_TAC[WORD_AND_MASK_WORD;ARITH] THEN
   FIRST_ASSUM(fun h->if concl h=`16 divides val(p:int64)` then REWRITE_TAC[REWRITE_RULE[DIVIDES_MOD]h] else failwith "aligned") ;
   ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC WORD_BLAST]);;
let CANDIDATE_EDWARDS_COPY1280_SETUP =
 let f=`f:num->int64` and s=`s:armstate` and d=`dst:int64` and p=`src:int64` in
 let pre=mk_abs(s,mk_conj(`aligned_bytes_loaded s (word pc) candidate_edwards_long_memcpy_mc /\
   read PC s=word pc /\ read X0 s=dst /\ read X1 s=src /\ read X2 s=word 1280`,
   edwards_copy_cells p 0 f `0` 10)) in
 let post=mk_abs(s,list_mk_conj[`read PC s=word(pc+304) /\ read X1 s=word_add src (word 64) /\
   read X2 s=word 1136 /\ read X3 s=dst /\ read X4 s=word_add src (word 1280) /\
   read X5 s=word_add dst (word 1280)`;edwards_copy_registers f `2`;edwards_copy_cells d 0 f `0` 2]) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `aligned 16 dst /\ nonoverlapping(dst,16)(word pc,396) /\ nonoverlapping(dst,16)(src,80) ==> ensures arm P Q
   (MAYCHANGE[PC;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE[memory :> bytes(dst,16)] ,, MAYCHANGE[events])`,
  STRIP_TAC THEN STRIP_ASSUME_TAC(MP(SPEC `dst:int64` EDWARDS_COPY_ALIGNED)(ASSUME `aligned 16 (dst:int64)`)) THEN
  REWRITE_TAC[SOME_FLAGS;ARITH] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_EDWARDS_LONG_MEMCPY_EXEC (1--9) THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0;WORD_ADD_0]) THEN
  ARM_STEPS_TAC CANDIDATE_EDWARDS_LONG_MEMCPY_EXEC (10--16) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ARITH;WORD_SUB_0;WORD_ADD_0;WORD_ADD_ASSOC_CONSTS;GSYM WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV));;
