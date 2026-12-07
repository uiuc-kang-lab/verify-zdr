(* Feed-forward starts after two scalar FMOV instructions absent from the
   pinned decoder. These two input lanes are explicit preconditions. *)
let CANDIDATE_CHACHA_SUFFIX_EXEC =
  let size = fst CANDIDATE_CHACHA_ROUNDS_EXEC in
  let _,suffix,exec = mk_sublist_of_mc "candidate_chacha_suffix_mc" candidate_chacha_block_mc (`440`,`136`) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_chacha_block_mc suffix 440)) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  Array.iteri (fun i -> function None -> () | Some th ->
    let code = MATCH_MP (SPECL [`s:armstate`;`pc+440`] th) loaded in
    decoded.(i+440) <- Some(GENL [`s:armstate`;`pc:num`] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL code))))) (snd exec);
  size,decoded;;

let chacha20_seed_lanes = new_definition
 `chacha20_seed_lanes (((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)):(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)) s <=>
    read Q0 s = word_zx(a1:int32) /\ read Q1 s = word_zx(b1:int32)`;;

let chacha20_counter = new_definition
 `chacha20_counter (((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)):(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)) = (d0:int32)`;;

let CANDIDATE_CHACHA20_FEEDFORWARD = prove
 (`!pc sp src dst original working link saved.
    aligned 16 sp /\ nonoverlapping (src,64) (dst,64) /\ nonoverlapping (sp,16) (dst,64) /\
    nonoverlapping (sp,16) (src,64) /\ nonoverlapping (word pc,576) (src,64) /\
    nonoverlapping (word pc,576) (dst,64)
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word(pc+440) /\
            read X0 s = src /\ read X1 s = dst /\ read SP s = sp /\ read X30 s = link /\
            read (memory :> bytes64 sp) s = saved /\ chacha20_words_at src original s /\
            chacha20_working_regs working s /\ chacha20_seed_lanes working s)
       (\s. read PC s = link /\ read SP s = word_add sp (word 16) /\ read X19 s = saved /\
            chacha20_words_at dst (chacha20_feedforward original working) s /\
            read (memory :> bytes32(word_add src (word 48))) s = word_add (chacha20_counter original) (word 1))
       (MAYCHANGE [PC;SP;X2;X4;X5;X6;X7;X8;X10;X15;X16;X18;X19] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
        MAYCHANGE [memory :> bytes(dst,64);memory :> bytes(word_add src (word 48),4)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_seed_lanes;chacha20_counter;chacha20_words_at;chacha20_feedforward;chacha20_working_regs] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun tm -> MP_TAC(READ_MEMORY_MERGE_CONV 2 tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`read (memory :> bytes128(word_add src (word 4))) s0`;`read (memory :> bytes128(word_add src (word 20))) s0`] THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_SUFFIX_EXEC (1--34) THEN MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CHACHA20_ZX32;WORD_ADD_SYM] THEN
  CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[WORD_ADD_SYM]);;
