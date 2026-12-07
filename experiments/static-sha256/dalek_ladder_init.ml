(* The actual iterator starts from the exclusive end 256. Rev::nth(1)
   discards bit 255 and returns bit 254, updating the end cursor to 254. *)
let CANDIDATE_DALEK_NTH_FIRST = prove
 (`!pc sp iter seed (raw:int256) lr fp.
    aligned 16 sp /\ nonoverlapping (sp,16) (word pc,164) /\
    nonoverlapping (iter,24) (word pc,164) /\ nonoverlapping (sp,16) (iter,24) /\
    nonoverlapping (sp,16) (seed,32) /\ nonoverlapping (iter,24) (seed,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_nth_mc /\ read PC s = word pc /\
           read SP s = word_add sp (word 16) /\ read X29 s = fp /\ read X30 s = lr /\
           read X0 s = iter /\ read X1 s = word 1 /\ read (memory :> bytes64 iter) s = seed /\
           read (memory :> bytes64(word_add iter (word 8))) s = word 0 /\
           read (memory :> bytes64(word_add iter (word 16))) s = word 256 /\
           read (memory :> bytes256 seed) s = raw)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 16) /\ read X29 s = fp /\
           read X0 s = word(bitval(bit 254 raw)) /\ read (memory :> bytes64(word_add iter (word 16))) s = word 254)
      (MAYCHANGE [PC;SP;X0;X1;X8;X9;X10;X11;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,16);memory :> bytes(word_add iter (word 16),8)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`seed:int64`;`raw:int256`;`31`;`s0:armstate`] DALEK_SCALAR_BYTE) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_NTH_EXEC (1--28) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[word_jushr] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST);;

let DALEK_LADDER_INIT_TAC =
  let merge tm = MP_TAC (READ_MEMORY_MERGE_CONV 1 tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC in
  let resolve fixed reg = FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = reg then ASSUME_TAC
      (CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV THENC NUM_REDUCE_CONV))
                 (REWRITE_RULE[fixed] th)) else failwith "resolve") in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (sp,352) (word 0xad4f80:int64,16)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM(WORD_ADD_CONV `word_add (word 0xad4f70:int64) (word 16)`)] THEN
    NONOVERLAPPING_TAC; ALL_TAC] THEN
  UNDISCH_THEN `pc = 0xb461b8` (fun fixed ->
  REWRITE_TAC[dalek_ladder_point;dalek_peer_limbs] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP DALEK_LADDER_LOADED) THEN
  MAP_EVERY (fun i -> MP_TAC(SPECL [`peer:int64`;`raw:int256`;mk_small_numeral i;`s0:armstate`] DALEK_PEER_LOAD)
    THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC) [0;6;12;19;24] THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (1--26) THEN
  merge `read (memory :> bytes128(word_add sp (word 8))) s26` THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (27--33) THEN resolve fixed `read X9 s33` THEN
  merge `read (memory :> bytes128(word_add sp (word 24))) s33` THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (34--39) THEN resolve fixed `read X8 s39` THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (40--49) THEN MEMORY_SPLIT_TAC 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let CANDIDATE_DALEK_LADDER_INIT = prove
 (`!pc sp peer seed (raw:int256) output.
    pc = 0xb461b8 /\ aligned 16 sp /\ nonoverlapping (sp,352) (word pc,716) /\ nonoverlapping (sp,352) (peer,32) /\
    nonoverlapping (sp,352) (word 0xad4f70,32) /\ nonoverlapping (sp,352) (word 0x200380,16)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word pc /\
           read SP s = word_add sp (word 352) /\ read X0 s = peer /\ read X1 s = seed /\ read X8 s = output /\
           read (memory :> bytes(peer,32)) s = val raw /\
           read (memory :> bytes128(word 0xad4f70)) s = word 1 /\
           read (memory :> bytes128(word 0xad4f80)) s = word 0 /\
           read (memory :> bytes128(word 0x200380)) s = word(256 * 2 EXP 64))
      (\s. read PC s = word(pc+528) /\ read SP s = sp /\ read X0 s = word 0 /\
           read X20 s = word 1 /\ read X21 s = word 0 /\ read X22 s = word_add sp (word 128) /\
           read X29 s = word_add sp (word 256) /\ read (memory :> bytes64 sp) s = output /\
           read (memory :> bytes64(word_add sp (word 208))) s = seed /\
           read (memory :> bytes64(word_add sp (word 216))) s = word 0 /\
           read (memory :> bytes64(word_add sp (word 224))) s = word 256 /\ dalek_peer_limbs sp raw s /\
           dalek_ladder_point sp 48 (\i. if i=0 then word 1 else word 0) s /\
           dalek_ladder_point sp 128 (\i. if i<5 then word_subword raw (51*i,51) else
                                           if i=5 then word 1 else word 0) s)
      (MAYCHANGE [PC;SP;X0;X8;X9;X10;X11;X12;X20;X21;X22;X29] ,,
       MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [memory :> bytes(sp,352)] ,, MAYCHANGE [events])`,
  DALEK_LADDER_INIT_TAC);;
