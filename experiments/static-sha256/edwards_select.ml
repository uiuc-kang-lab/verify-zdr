(* The scan retains a full ProjectiveNielsPoint in eight SIMD stack cells
   and four general registers. The indices refer to 20 consecutive limbs
   in (Y+X,Y-X,Z,2dT) order. *)
let candidate_edwards_select_mc = define_word_list "candidate_edwards_select_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_EDWARDS_SELECT_BIN")));;
let CANDIDATE_EDWARDS_SELECT_EXEC = ARM_MK_EXEC_RULE candidate_edwards_select_mc;;
let edwards_row_chunks = [0,48;2,32;5,64;7,16;10,96;12,0;16,112;18,80];;
let edwards_row_scalars = [4,22;9,23;14,20;15,21];;
let edwards_select_offset p off=if off=0 then p else
 vsubst[p,`base:int64`;mk_small_numeral off,`off:num`] `word_add base (word off):int64`;;
let edwards_select_read cmp ptr=list_mk_icomb "read" [list_mk_icomb ":>" [`memory:(armstate,int64->byte)component`;mk_icomb(cmp,ptr)];`s:armstate`];;
let edwards_row_vector p j=let f n=mk_comb(p,mk_small_numeral n) in
 vsubst[f(j+1),`h:int64`;f j,`l:int64`] `word_join (h:int64) (l:int64):int128`;;
let edwards_select_row_at row p=
 list_mk_conj(map(fun(j,_)->mk_eq(edwards_select_read `bytes128` (edwards_select_offset row (8*j)),edwards_row_vector p j)) edwards_row_chunks @
 map(fun(j,_)->mk_eq(edwards_select_read `bytes64` (edwards_select_offset row (8*j)),mk_comb(p,mk_small_numeral j))) edwards_row_scalars);;
let edwards_select_acc sp p=
 list_mk_conj(map(fun(j,o')->mk_eq(edwards_select_read `bytes128` (edwards_select_offset sp o'),edwards_row_vector p j)) edwards_row_chunks @
 map(fun(j,n)->mk_eq(list_mk_icomb "read"[mk_const("X"^string_of_int n,[]);`s:armstate`],mk_comb(p,mk_small_numeral j))) edwards_row_scalars);;
let CANDIDATE_EDWARDS_SELECT_ROW =
 let s=`s:armstate` and sp=`sp:int64` and row=`row:int64` and a=`a:num->int64` and b=`b:num->int64` in
 let pre=mk_abs(s,list_mk_conj[
 `aligned_bytes_loaded s (word pc) candidate_edwards_select_mc /\ read PC s=word(pc+132) /\
   read SP s=sp /\ read X29 s=word_add sp (word 128) /\ read X27 s=word_add row (word 128) /\
   read X28 s=word j /\ read X0 s=word(bitval take)`;edwards_select_row_at row b;edwards_select_acc sp a]) in
 let post=mk_abs(s,mk_conj(
 `read PC s=word(pc+if j=8 then 332 else 112) /\ read X27 s=word_add row (word 288) /\ read X28 s=word(j+1)`,
 edwards_select_acc sp `\k:num. if take then (b:num->int64) k else a k`)) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
 `1<=j /\ j<=8 /\ aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,128)] [(word pc,628);(row,160)] ==>
   ensures arm P Q (MAYCHANGE[PC;X8;X9;X10;X11;X12;X13;X20;X21;X22;X23;X27;X28] ,,
   MAYCHANGE[Q0;Q1;Q2;Q3;Q4] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE[memory :> bytes(sp,128)] ,, MAYCHANGE[events])`,
 REWRITE_TAC[ALL;ALLPAIRS;SOME_FLAGS] THEN STRIP_TAC THEN BETA_TAC THEN
 SUBGOAL_THEN `(word_add (word j) (word 1):int64=word 9) <=> j=8` ASSUME_TAC THENL
  [REWRITE_TAC[GSYM WORD_ADD;WORD_EQ;CONG] THEN ASM_SIMP_TAC[DIMINDEX_64;MOD_LT;ARITH_RULE `j<=8 ==> j+1<2 EXP 64`] THEN
   CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;ALL_TAC] THEN
 SUBGOAL_THEN `(word(j+1):int64=word 9) <=> j=8` ASSUME_TAC THENL
  [ASM_REWRITE_TAC[WORD_ADD];ALL_TAC] THEN
 SUBGOAL_THEN `(val(word_add (word j) (word 18446744073709551608):int64)=0) <=> j=8` ASSUME_TAC THENL
  [REWRITE_TAC[VAL_EQ_0;GSYM(WORD_REDUCE_CONV `word_neg(word 8):int64`);
     WORD_RULE `word_add a (word_neg b):int64=word_sub a b`;WORD_SUB_EQ_0;WORD_EQ;CONG;DIMINDEX_64] THEN
   ASM_SIMP_TAC[MOD_LT;ARITH_RULE `j<=8 ==> j<2 EXP 64`;ARITH];ALL_TAC] THEN
 ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_SELECT_EXEC (1--50) THEN ENSURES_FINAL_STATE_TAC THEN
 ASM_CASES_TAC `take:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES;WORD_ADD_ASSOC_CONSTS;ARITH;GSYM WORD_ADD] THEN
 CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
 REWRITE_TAC[GSYM(WORD_REDUCE_CONV `word_not(word 0):int128`);GSYM(WORD_REDUCE_CONV `word_not(word 0):int64`)] THEN
 ASM_REWRITE_TAC[WORD_AND_0;WORD_AND_NOT0;WORD_OR_0;WORD_XOR_0;WORD_NOT_NOT;ARITH;WORD_ADD_ASSOC_CONSTS] THEN
 ASM_CASES_TAC `j=8` THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
 TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN CONV_TAC WORD_BLAST));;
