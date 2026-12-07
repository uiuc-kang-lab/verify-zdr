(* General Edwards addition receives an extended point (X,Y,Z,T) and a
   projective Niels point (Y+X,Y-X,Z,2dXY). *)
let candidate_edwards_add_mc = define_word_list "candidate_edwards_add_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_EDWARDS_ADD_BIN")));;
let CANDIDATE_EDWARDS_ADD_EXEC = ARM_MK_EXEC_RULE candidate_edwards_add_mc;;
let edwards_saved_register n =
 if n=29 then `fp:int64` else if n=30 then `lr:int64` else mk_var("r"^string_of_int n,`:int64`);;
let edwards_save_arguments slots = list_mk_conj(map(fun (n,_)->
 let component=mk_const("X"^string_of_int n,[]) in
 vsubst [component,`c:(armstate,int64)component`;edwards_saved_register n,`v:int64`] `read (c:(armstate,int64)component) s=v`) slots);;
let edwards_save_slots slots = list_mk_conj(map(fun(n,off)->
  vsubst [mk_small_numeral off,`n:num`;edwards_saved_register n,`v:int64`]
   `read(memory :> bytes64(word_add sp (word n))) s=v`) slots);;
let edwards_add_slots=[29,256;30,264;28,272;27,280;26,288;25,296;24,304;23,312;22,320;21,328;20,336;19,344];;
let CANDIDATE_EDWARDS_ADD_INPUTS =
 let s=`s:armstate` in let pre=mk_abs(s,mk_conj(
 `aligned_bytes_loaded s (word pc) candidate_edwards_add_mc /\ read PC s=word pc /\
   read SP s=word_add sp (word 352) /\ read X0 s=point /\ read X1 s=niels /\ read X8 s=out /\
   dalek_field51_at point x s /\ dalek_field51_at (word_add point (word 40)) y s`,edwards_save_arguments edwards_add_slots)) in
 let post=mk_abs(s,mk_conj(
 `read PC s=word 0xb45f20 /\ read X30 s=word(pc+228) /\ read SP s=sp /\
   read X8 s=word_add sp (word 88) /\ read X0 s=word_add sp (word 8) /\ read X1 s=niels /\
   read X19 s=out /\ read X20 s=niels /\ read X21 s=point /\ read X29 s=word_add sp (word 256) /\
   read X22 s=word 36028797018963952 /\ read X23 s=word 36028797018963664 /\ read X24 s=word 19 /\
   dalek_field51_at (word_add sp (word 8)) (\i. y i+x i) s /\
   dalek_field51_at (word_add sp (word 48)) (dalek_field51_diff y x) s`,edwards_save_slots edwards_add_slots)) in
 let normalize=CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias] in
 let limb bounds j=let i=mk_small_numeral j in
   let both=MP (SPEC i bounds) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` i `5`))) in
   let h=MP(SPECL[`y:num->num`;`x:num->num`;i] DALEK_FIELD51_RAW_WORD) both in let li=el 2(CONJUNCTS h) in
   MAP_EVERY(ASSUME_TAC o normalize)(CONJUNCTS h @ CONJUNCTS(MP(SPEC(lhand(concl li)) DALEK_FIELD51_WORD_BITS) li)) in
 GEN_ALL(prove(vsubst [pre,`P:armstate->bool`;post,`Q:armstate->bool`]
 `pc=0xb46ff4 /\ aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,352)] [(word pc,628);(point,160)] /\
  (!i. i<5 ==> y i<2 EXP 52 /\ x i<2 EXP 52) ==> ensures arm P Q
   (MAYCHANGE [PC;SP;X0;X1;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X24;X29;X30] ,,
    MAYCHANGE [memory :> bytes(sp,352)] ,, MAYCHANGE [events])`,
  DISCH_THEN(fun g->let phys,rest=CONJ_PAIR g in
   STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] rest) THEN
   MAP_EVERY (limb(ASSUME `!i. i<5 ==> y i<2 EXP 52 /\ x i<2 EXP 52`)) (0--4) THEN
   REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_ADD_EXEC (1--57) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[dalek_field51_diff] THEN CONV_TAC NUM_REDUCE_CONV THEN
   ASM_REWRITE_TAC[GSYM WORD_ADD;MULT_SYM;ADD_SYM] THEN REWRITE_TAC[phys;WORD_ADD] THEN
   CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN CONV_TAC WORD_RULE)));;
