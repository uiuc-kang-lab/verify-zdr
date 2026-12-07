(* The ladder's final conditional swap writes the projective point into its
   stack frame. BL enters as_affine and its return address selects the ladder
   epilogue; that epilogue restores registers without writing the output. *)
let CANDIDATE_DALEK_MUL_ENCODE_EXEC =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:(byte list)->num` candidate_dalek_mul_mc) in
  let _,slice,exec = mk_sublist_of_mc "candidate_dalek_output_mc"
    candidate_dalek_mul_mc (`656`,`40`) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_dalek_mul_mc slice 656)) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  Array.iteri (fun i -> function None -> () | Some th ->
    let code = MATCH_MP (SPECL [`s:armstate`;`pc+656`] th) loaded in
    decoded.(656+i) <- Some(GENL [`s:armstate`;`pc:num`] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL code))))) (snd exec);
  size,decoded;;

let CANDIDATE_DALEK_LADDER_CALLS_AFFINE = prove
 (`!pc sp out. pc = 0xb461b8 /\ aligned 16 sp
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+656) /\
            read SP s = sp /\ read X0 s = word_add sp (word 48) /\
            read (memory :> bytes64 sp) s = out)
       (\s. read PC s = word 0xb455f0 /\ read SP s = sp /\ read X0 s = word_add sp (word 48) /\
            read X8 s = out /\ read X30 s = word(pc+664))
       (MAYCHANGE [PC;X8;X30] ,,
        MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2 th) THEN
    ARM_SIM_TAC CANDIDATE_DALEK_MUL_ENCODE_EXEC (1--2) THEN REWRITE_TAC[CONJUNCT1 th] THEN
    REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV));;

let CANDIDATE_DALEK_LADDER_OUTPUT_RETURN = prove
 (`!pc sp out result lr fp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28.
    aligned 16 sp ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+664) /\
           read SP s = sp /\ read (memory :> bytes(out,32)) s = result /\
           read (memory :> bytes64(word_add sp (word 256))) s = fp /\
           read (memory :> bytes64(word_add sp (word 264))) s = lr /\
           read (memory :> bytes64(word_add sp (word 272))) s = r28 /\
           read (memory :> bytes64(word_add sp (word 280))) s = r27 /\
           read (memory :> bytes64(word_add sp (word 288))) s = r26 /\
           read (memory :> bytes64(word_add sp (word 296))) s = r25 /\
           read (memory :> bytes64(word_add sp (word 304))) s = r24 /\
           read (memory :> bytes64(word_add sp (word 312))) s = r23 /\
           read (memory :> bytes64(word_add sp (word 320))) s = r22 /\
           read (memory :> bytes64(word_add sp (word 328))) s = r21 /\
           read (memory :> bytes64(word_add sp (word 336))) s = r20 /\
           read (memory :> bytes64(word_add sp (word 344))) s = r19)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 352) /\
           read X30 s = lr /\ read X29 s = fp /\ read X28 s = r28 /\ read X27 s = r27 /\
           read X26 s = r26 /\ read X25 s = r25 /\ read X24 s = r24 /\ read X23 s = r23 /\
           read X22 s = r22 /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
           read (memory :> bytes(out,32)) s = result)
      (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_DALEK_MUL_ENCODE_EXEC (1--8));;

(* Join the five field-product limbs at the affine encoder entry to the
   outer Montgomery multiply's return to its caller. asp and sp name the
   affine frame and ladder frame respectively. Both returns use saved PCs. *)
let CANDIDATE_DALEK_LADDER_ENCODE_RETURN =
  let value = `dalek_field51_value (val(a:int64)) (val(b:int64)) (val(c:int64))
                   (val(d:int64)) (val(e:int64)) MOD (2 EXP 255 - 19)` in
  let inner = INST [`apc:num`,`pc:num`;`asp:int64`,`sp:int64`;`word(pc+664):int64`,`lr:int64`;
                    `afp:int64`,`fp:int64`;`ar21:int64`,`r21:int64`;`ar20:int64`,`r20:int64`;
                    `ar19:int64`,`r19:int64`] (SPEC_ALL CANDIDATE_DALEK_AFFINE_ENCODE) in
  let outer = INST [value,`result:num`] (SPEC_ALL CANDIDATE_DALEK_LADDER_OUTPUT_RETURN) in
  let ig,iex = dest_imp(concl inner) and og,oex = dest_imp(concl outer) in
  let head,ots = strip_comb oex in
  let _,its = strip_comb iex in
  let s,ip = dest_abs(el 1 its) and _,op = dest_abs(el 1 ots) in
  let needed = conjuncts op in
  let pre = mk_abs(s,list_mk_conj(conjuncts ip @ (hd needed :: snd(chop_list 4 needed)))) in
  let frame = `MAYCHANGE [PC;SP;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X19;X20;X21;X22;
                           X23;X24;X25;X26;X27;X28;X29;X30] ,,
               MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events]` in
  let guard = list_mk_conj [`pc = 0xb461b8`;`apc = 0xb455f0`;ig;og;
    `word_add asp (word 208):int64 = sp`;`nonoverlapping ((out:int64),32) (word pc,716)`;
    `nonoverlapping ((out:int64),32) (sp,352)`] in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[hd ots;pre;el 2 ots;frame])),
    STRIP_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (el 1 ots) THEN
    CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
     [MP_TAC inner THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
      ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun x -> CONJ (fst x) TRUTH)
        [CANDIDATE_DALEK_AFFINE_EXEC;CANDIDATE_DALEK_MUL_ENCODE_EXEC]) "s0" "s1" THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (el 3 ots) THEN CONJ_TAC THENL
       [SUBSUMED_MAYCHANGE_TAC;MATCH_MP_TAC outer THEN ASM_REWRITE_TAC[]]]));;
