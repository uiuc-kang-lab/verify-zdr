let CANDIDATE_CHACHA_SAVE_EXEC =
  let size = fst CANDIDATE_CHACHA_ROUNDS_EXEC in
  let _,suffix,exec = mk_sublist_of_mc "candidate_chacha_save_mc" candidate_chacha_block_mc (`428`,`4`) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_chacha_block_mc suffix 428)) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  Array.iteri (fun i -> function None -> () | Some th ->
    let code = MATCH_MP (SPECL [`s:armstate`;`pc+428`] th) loaded in
    decoded.(i+428) <- Some(GENL [`s:armstate`;`pc:num`] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL code))))) (snd exec);
  size,decoded;;

(* The pinned model stops on the two missing FMOV operations. This premise
   describes only those instructions and their exact register frame. *)
let chacha20_fmov_contract = new_definition
 `chacha20_fmov_contract pc <=> !working.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word(pc+432) /\
            chacha20_working_regs working s)
       (\s. read PC s = word(pc+440) /\ chacha20_seed_lanes working s)
       (MAYCHANGE [PC] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events])`;;

let CHACHA20_MEMORY_WORD_FIELDS =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM(ISPEC tm PAIR) in
      let x,y = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand x),expand y))
    else REFL tm in
  let ty = fst(dest_fun_ty(type_of `chacha20_words_at src`)) in
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV[chacha20_words_at]))
    (AP_THM (AP_TERM `chacha20_words_at src` (expand (mk_var("v",ty)))) `s:armstate`);;

let CANDIDATE_CHACHA20_BLOCK_WITH_FMOV = prove
 (`!pc sp src dst v link saved.
    aligned 16 sp /\ nonoverlapping (sp,16) (word pc,576) /\ nonoverlapping (sp,16) (src,64) /\
    nonoverlapping (sp,16) (dst,64) /\ nonoverlapping (src,64) (dst,64) /\
    nonoverlapping (word pc,576) (src,64) /\ nonoverlapping (word pc,576) (dst,64) /\
    chacha20_fmov_contract pc
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word pc /\
            read X0 s = src /\ read X1 s = dst /\ read SP s = word_add sp (word 16) /\
            read X30 s = link /\ read X19 s = saved /\ chacha20_words_at src v s)
       (\s. read PC s = link /\ read SP s = word_add sp (word 16) /\ read X19 s = saved /\
            chacha20_words_at dst (chacha20_block v) s /\
            read (memory :> bytes32(word_add src (word 48))) s = word_add (chacha20_counter v) (word 1))
       (MAYCHANGE [PC;SP;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19] ,,
        MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [memory :> bytes(dst,64);memory :> bytes(word_add src (word 48),4);memory :> bytes(sp,16)] ,,
        MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS;chacha20_fmov_contract;chacha20_block;CHACHA20_MEMORY_WORD_FIELDS] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`;`src:int64`;`v:(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)`]
    CANDIDATE_CHACHA20_ROUNDS) THEN REWRITE_TAC[SOME_FLAGS;CHACHA20_REG_FIELDS;CHACHA20_MEMORY_WORD_FIELDS] THEN
  ARM_BIGSTEP_TAC CANDIDATE_CHACHA_SAVE_EXEC "s1" THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_SAVE_EXEC [2] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `chacha20_rounds 10 v`) THEN REWRITE_TAC[CHACHA20_REG_FIELDS] THEN
  ARM_BIGSTEP_TAC CANDIDATE_CHACHA_SAVE_EXEC "s3" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`src:int64`;`dst:int64`;`v:(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)`;
               `chacha20_rounds 10 v`;`link:int64`;`saved:int64`] CANDIDATE_CHACHA20_FEEDFORWARD) THEN
  ASM_REWRITE_TAC[CHACHA20_REG_FIELDS;CHACHA20_MEMORY_WORD_FIELDS] THEN ARM_BIGSTEP_TAC CANDIDATE_CHACHA_SAVE_EXEC "s4" THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
