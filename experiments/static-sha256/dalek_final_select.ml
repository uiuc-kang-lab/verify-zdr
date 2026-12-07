(* The zero mask produced by the final clamped bit selects the entire left
   projective point. The pinned decoder is missing precisely BSL in this
   window. Its single-instruction, zero-mask transfer is an explicit premise. *)
let DALEK_FINAL_SELECT_HEAD_EXEC =
  cipher_caller_exec candidate_dalek_mul_mc "candidate_dalek_final_select_head_mc" 596 44;;
let DALEK_FINAL_SELECT_TAIL_EXEC =
  cipher_caller_exec candidate_dalek_mul_mc "candidate_dalek_final_select_tail_mc" 644 20;;

let DALEK_FINAL_BSL_BYTES =
  CONV_RULE (RAND_CONV (REWRITE_CONV[candidate_dalek_mul_mc] THENC SUB_LIST_CONV))
    (REFL `SUB_LIST (640,4) candidate_dalek_mul_mc`);;

let CANDIDATE_DALEK_FINAL_SELECT = prove
 (`!pc sp out (a:int128) b c d e.
    (!ip v. ensures arm
       (\s. aligned_bytes_loaded s (word ip) [word 0xa0;word 0x1c;word 0x64;word 0x6e] /\
            read PC s = word ip /\ read Q0 s = word 0 /\ read Q4 s = v)
       (\s. read PC s = word(ip+4) /\ read Q0 s = v)
       (MAYCHANGE [PC] ,, MAYCHANGE [Q0] ,, MAYCHANGE [events])) /\
    pc = 0xb461b8 /\ aligned 16 sp /\ nonoverlapping (sp,352) (word pc,716)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+596) /\
           read SP s = sp /\ read X8 s = word 0 /\ read X29 s = word_add sp (word 256) /\
           read (memory :> bytes64 sp) s = out /\ read Q2 s = a /\ read Q3 s = b /\
           read (memory :> bytes128(word_add sp (word 48))) s = a /\
           read (memory :> bytes128(word_add sp (word 64))) s = b /\
           read (memory :> bytes128(word_add sp (word 80))) s = c /\
           read (memory :> bytes128(word_add sp (word 96))) s = d /\
           read (memory :> bytes128(word_add sp (word 112))) s = e)
      (\s. read PC s = word 0xb455f0 /\ read SP s = sp /\ read X0 s = word_add sp (word 48) /\
           read X8 s = out /\ read X30 s = word(pc+664) /\
           read (memory :> bytes128(word_add sp (word 48))) s = a /\
           read (memory :> bytes128(word_add sp (word 64))) s = b /\
           read (memory :> bytes128(word_add sp (word 80))) s = c /\
           read (memory :> bytes128(word_add sp (word 96))) s = d /\
           read (memory :> bytes128(word_add sp (word 112))) s = e /\
           read (memory :> bytes8(word_add sp (word 208))) s = word 0)
      (MAYCHANGE [PC;X0;X8;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 48),80);
                  memory :> bytes(word_add sp (word 208),1)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bsl") STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `pc = 0xb461b8` THEN DISCH_THEN(fun address ->
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY ABBREV_TAC [`right = read X22 s0`;`v1 = read Q1 s0`;
    `r1 = read (memory :> bytes128(word_add right (word 16))) s0`;
    `r2 = read (memory :> bytes128(word_add right (word 32))) s0`;
    `r3 = read (memory :> bytes128(word_add right (word 48))) s0`;
    `r4 = read (memory :> bytes128(word_add right (word 64))) s0`] THEN
  ARM_STEPS_TAC DALEK_FINAL_SELECT_HEAD_EXEC (1--11) THEN
  SUBGOAL_THEN `read Q0 s11 = word 0 /\ read Q2 s11 = c /\ read Q6 s11 = d /\
    read (memory :> bytes128(word_add sp (word 48))) s11 = a /\
    read (memory :> bytes128(word_add sp (word 64))) s11 = b` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST;ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE
    candidate_dalek_mul_mc (REFL(rhs(concl DALEK_FINAL_BSL_BYTES))) 640)) THEN
  USE_THEN "bsl" (MP_TAC o SPECL [`pc+640`;`e:int128`]) THEN
  REWRITE_TAC[GSYM ADD_ASSOC;ARITH] THEN ARM_BIGSTEP_TAC DALEK_FINAL_SELECT_HEAD_EXEC "s12" THEN
  ARM_STEPS_TAC DALEK_FINAL_SELECT_TAIL_EXEC (13--17) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[address] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  CONV_TAC WORD_BLAST));;
