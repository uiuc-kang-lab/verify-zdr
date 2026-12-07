(* The last five limbs represent 2dT. Negating a ProjectiveNielsPoint
   exchanges Y+X and Y-X and subtracts 2dT from zero modulo 2^255-19. *)
let edwards_select_signed_row = new_definition
 `edwards_select_signed_row neg a k:int64 =
   if ~neg then a k else
   if k<5 then a(k+5) else if k<10 then a(k-5) else if k<15 then a k else
     word(dalek_field51_diff (\i. 0) (\i. val(a(15+i):int64)) (k-15))`;;
let edwards_select_output_at out a =
 let pair j=mk_eq(edwards_select_read `bytes128` (edwards_select_offset out (8*j)),edwards_row_vector a j)
 and lane j=mk_eq(edwards_select_read `bytes64` (edwards_select_offset out (8*j)),mk_comb(a,mk_small_numeral j)) in
 list_mk_conj(map pair [0;2;6;8;10;12;16;18] @ map lane [4;5;14;15]);;
let edwards_select_output = new_definition
 (mk_iff(list_mk_comb(mk_var("edwards_select_output",`:int64->(num->int64)->armstate->bool`),
 [`out:int64`;`a:num->int64`;`s:armstate`]),edwards_select_output_at `out:int64` `a:num->int64`));;
let EDWARDS_SELECT_LANES = prove
 (`(!(h:int64) (l:int64). word_subword (word_join h l:int128) (0,64):int64=l /\
                word_subword (word_join h l:int128) (64,64):int64=h) /\
   (!x:int64. word_subword (word_zx x:int128) (0,64):int64=x) /\
   (!(d:int64) (c:int64) (b:int64) (a:int64). word_subword (word_join (word_join d c:int128) (word_join b a:int128):int256) (64,128):int128=word_join c b) /\
   (!(h:int64) (l:int64). word_and (word 41538374868278602583751696737894399) (word_join h l:int128) =
      word_join (word_and h (word 2251799813685247)) (word_and l (word 2251799813685247)))`,
   REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;
let CANDIDATE_EDWARDS_SELECT_SIGNED_RETURN =
 let s=`s:armstate` and a=`a:num->int64` in let slots=map(fun(n,off)->n,off-128)edwards_add_slots in
 let pre=mk_abs(s,list_mk_conj[
  `aligned_bytes_loaded s (word pc) candidate_edwards_select_mc /\ read PC s=word(pc+340) /\ read SP s=sp /\
   read X0 s=word(bitval neg) /\ read X19 s=out /\ read X29 s=word_add sp (word 128)`;
   edwards_select_acc `sp:int64` a;edwards_save_slots slots]) in
 let post=mk_abs(s,list_mk_conj[
  `read PC s=lr /\ read SP s=word_add sp (word 224) /\ edwards_select_output out (edwards_select_signed_row neg a) s`;
   edwards_save_arguments slots]) in
 let bounds=`!i. i<5 ==> val((a:num->int64)(15+i))<2 EXP 52` in
 let limb g j=let i=mk_small_numeral j in
  let raw=BETA_RULE(SPECL[`\i:num. 0`;`\i:num. val((a:num->int64)(15+i))`;i] DALEK_FIELD51_RAW_WORD) in
  let w=MP raw(CONJ(EQT_ELIM(NUM_REDUCE_CONV(lhand(lhand(concl raw)))))(MP(SPEC i g)(EQT_ELIM(NUM_REDUCE_CONV(lhand(concl(SPEC i g))))))) in
  let small=el 2(CONJUNCTS w) in
  MAP_EVERY (ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias;ADD_CLAUSES;WORD_VAL;WORD_ADD_0])
    (CONJUNCTS w @ CONJUNCTS(MP(SPEC(lhand(concl small))DALEK_FIELD51_WORD_BITS)small)) in
 GEN_ALL(prove(mk_imp(mk_conj(`aligned 16 (sp:int64) /\ nonoverlapping (sp,224) (out,160) /\ nonoverlapping (out,160) (word pc,628)`,bounds),
  vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `ensures arm P Q (MAYCHANGE[PC;SP;X8;X9;X10;X11;X12;X13;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
    MAYCHANGE[Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23] ,,
    MAYCHANGE[memory :> bytes(out,160)] ,, MAYCHANGE[events])`),
 STRIP_TAC THEN MAP_EVERY(limb(ASSUME bounds))(0--4) THEN REWRITE_TAC[edwards_select_output] THEN
 ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_SELECT_EXEC (1--72) THEN ENSURES_FINAL_STATE_TAC THEN
 ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[edwards_select_signed_row;BITVAL_CLAUSES;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
 CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIMINDEX_CONV)) THEN
 REWRITE_TAC[GSYM(WORD_REDUCE_CONV `word_not(word 0):int128`);GSYM(WORD_REDUCE_CONV `word_not(word 0):int64`)] THEN
 ASM_REWRITE_TAC[WORD_AND_0;WORD_AND_NOT0;WORD_OR_0;WORD_XOR_0;WORD_NOT_NOT;usimd2;SIMD2;
  WORD_SUBWORD_JOIN_LOWER;WORD_SUBWORD_JOIN_UPPER;WORD_SUBWORD_TRIVIAL;DIMINDEX_64;DIMINDEX_128;ARITH;WORD_VAL;dalek_field51_diff] THEN
 CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIMINDEX_CONV)) THEN
 ASM_REWRITE_TAC[EDWARDS_SELECT_LANES;WORD_VAL;GSYM WORD_ADD;ARITH] THEN
 ASM_REWRITE_TAC[EDWARDS_SELECT_LANES;WORD_VAL;GSYM WORD_ADD;ADD_SYM;MULT_SYM] THEN
 REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN TRY(CONV_TAC WORD_BLAST)));;
