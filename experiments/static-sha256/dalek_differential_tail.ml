(* The final stores copy four five-limb coordinates to the two
   caller-owned projective points, then restore the 880-byte frame. *)
let CANDIDATE_DALEK_DIFF_TAIL_EXEC = dalek_field_window "candidate_dalek_diff_tail_mc" 720 240;;

let DALEK_TAIL_JOIN_LANES = prove
 (`!hi lo:int64. word_subword (word_join hi lo:int128) (0,64):int64 = lo /\
               word_subword (word_join hi lo:int128) (64,64):int64 = hi`, CONV_TAC WORD_BLAST);;

let DALEK_DIFF_WRITEBACK = prove
 (`!pc sp p q px pz qx qz fp lr r19 r20 r21 r22 r23 r24 r25 r26 r28.
   aligned 16 sp /\ ALLPAIRS nonoverlapping [(p,80);(q,80)] [(sp,880);(word pc,960)] /\
   nonoverlapping (p,80) (q,80) ==>
   ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc /\ read PC s = word(pc+848) /\
          read SP s = sp /\ read X29 s = word_add sp (word 784) /\ read X23 s = word_add sp (word 496) /\
          read X20 s = p /\ read X19 s = q /\
          dalek_field51_at (word_add sp (word 616)) px s /\ dalek_field51_at (word_add sp (word 704)) pz s /\
          dalek_field51_at (word_add sp (word 496)) qx s /\ dalek_field51_at (word_add sp (word 744)) qz s /\
          read (memory :> bytes64(word_add sp (word 784))) s = fp /\ read (memory :> bytes64(word_add sp (word 792))) s = lr /\
          read (memory :> bytes64(word_add sp (word 800))) s = r28 /\ read (memory :> bytes64(word_add sp (word 816))) s = r26 /\
          read (memory :> bytes64(word_add sp (word 824))) s = r25 /\ read (memory :> bytes64(word_add sp (word 832))) s = r24 /\
          read (memory :> bytes64(word_add sp (word 840))) s = r23 /\ read (memory :> bytes64(word_add sp (word 848))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 856))) s = r21 /\ read (memory :> bytes64(word_add sp (word 864))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 872))) s = r19)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 880) /\ read X29 s = fp /\ read X30 s = lr /\
          read X19 s = r19 /\ read X20 s = r20 /\ read X21 s = r21 /\ read X22 s = r22 /\
          read X23 s = r23 /\ read X24 s = r24 /\ read X25 s = r25 /\ read X26 s = r26 /\ read X28 s = r28 /\
          dalek_field51_at p px s /\ dalek_field51_at (word_add p (word 40)) pz s /\
          dalek_field51_at q qx s /\ dalek_field51_at (word_add q (word 40)) qz s)
     (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X22;X23;X24;X25;X26;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [memory :> bytes(p,80);memory :> bytes(q,80)] ,, MAYCHANGE [events])`,
  let load f off i =
    let lo = mk_comb(f,mk_small_numeral i) and hi = mk_comb(f,mk_small_numeral (i+1)) in
    let tm = vsubst [mk_small_numeral(off+8*i),`off:num`;lo,`lo:num`;hi,`hi:num`]
      `read(memory :> bytes128(word_add sp (word off))) s0 = word_join (word hi:int64) (word lo:int64)` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  EVERY(map (fun (f,o') -> load f o' 0 THEN load f o' 2)
     [`px:num->num`,616;`pz:num->num`,704;`qx:num->num`,496;`qz:num->num`,744]) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_DIFF_TAIL_EXEC (1--28) THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);WORD_ADD_ASSOC_CONSTS]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN ASM_REWRITE_TAC[DALEK_TAIL_JOIN_LANES]);;

(* These short fall-through blocks prepare six calls between the larger
   arithmetic fragments. Check the callee, its return address and each input
   and output pointer against the linked instructions. *)
let CANDIDATE_DALEK_DIFF_SETUP_EXEC = dalek_field_window "candidate_dalek_diff_setup_calls_mc" 380 468;;
let dalek_diff_dispatch start count target left right dst needed =
  let k = mk_small_numeral and addr n = mk_binary "+" (`pc:num`,mk_small_numeral n) in
  let pc_at n = mk_comb(`word:num->int64`,addr n) in
  let req = [`aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc`;
             mk_eq(`read PC s:int64`,pc_at start);`read SP s = sp`] @ needed in
  let post = [mk_eq(`read PC s:int64`,mk_comb(`word:num->int64`,k target));mk_eq(`read X30 s:int64`,pc_at(start+4*count));
      mk_eq(`read X0 s:int64`,left);mk_eq(`read X1 s:int64`,right);mk_eq(`read X8 s:int64`,dst);`read SP s=sp`] in
  let pred xs = mk_abs(`s:armstate`,list_mk_conj xs) in
  let ens = list_mk_comb(`ensures arm`,[pred req;pred post;`MAYCHANGE [PC;X0;X1;X8;X30] ,, MAYCHANGE [events]`]) in
  GEN_ALL(prove(mk_imp(`pc=0xb45adc`,ens),DISCH_THEN(fun pc ->
    ARM_SIM_TAC CANDIDATE_DALEK_DIFF_SETUP_EXEC (1--count) THEN REWRITE_TAC[pc] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE)));;

let dalek_diff_slot n = mk_comb(mk_comb(`word_add:int64->int64->int64`,`sp:int64`),
                                   mk_comb(`word:num->int64`,mk_small_numeral n));;
let dalek_diff_fp = [`read X29 s = word_add sp (word 784)`];;
let CANDIDATE_DALEK_DIFF_CALL_BB = dalek_diff_dispatch 380 4 0xb457d4 (dalek_diff_slot 96) `word 1:int64` (dalek_diff_slot 256) [];;
let CANDIDATE_DALEK_DIFF_CALL_CB = dalek_diff_dispatch 536 4 0xb45f20 (dalek_diff_slot 96) (dalek_diff_slot 136) (dalek_diff_slot 376) [];;
let CANDIDATE_DALEK_DIFF_CALL_MINUS_SQUARED = dalek_diff_dispatch 720 4 0xb457d4 (dalek_diff_slot 456) `word 1:int64` (dalek_diff_slot 536) dalek_diff_fp;;
let CANDIDATE_DALEK_DIFF_CALL_A24 = dalek_diff_dispatch 736 5 0xb45f20 `word 0xad4f98:int64` (dalek_diff_slot 296) (dalek_diff_slot 576) dalek_diff_fp;;
let CANDIDATE_DALEK_DIFF_CALL_PX = dalek_diff_dispatch 756 4 0xb45f20 (dalek_diff_slot 216) (dalek_diff_slot 256) (dalek_diff_slot 616) dalek_diff_fp;;
let CANDIDATE_DALEK_DIFF_CALL_QZ = dalek_diff_dispatch 832 4 0xb45f20 `u:int64` (dalek_diff_slot 536) (dalek_diff_slot 744) (`read X21 s=u`::dalek_diff_fp);;

(* The copied BB lanes and 121666*E form the five exact uint64 additions in
   the doubling denominator. The subsequent multiply takes E and this sum. *)
let DALEK_TAIL_EXT_LANES = prove
 (`!a b c d:int64.
     word_subword (word_subword (word_join (word_join a b:int128) (word_join c d:int128):int256)
       (64,128):int128) (0,64):int64 = c /\
     word_subword (word_subword (word_join (word_join a b:int128) (word_join c d:int128):int256)
       (64,128):int128) (64,64):int64 = b`,CONV_TAC WORD_BLAST);;

let CANDIDATE_DALEK_DIFF_CALL_PZ = prove
 (`!pc sp bb c. aligned 16 sp /\ nonoverlapping (sp,880) (word pc,960) ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc /\ read PC s=word(pc+772) /\
         read SP s=sp /\ read X29 s=word_add sp (word 784) /\ read X23 s=word_add sp (word 496) /\
         dalek_field51_at (word_add sp (word 576)) c s /\
         read (memory :> bytes64 sp) s=word(bb 0) /\ read (memory :> bytes64(word_add sp (word 8))) s=word(bb 1) /\
         read (memory :> bytes64(word_add sp (word 16))) s=word(bb 1) /\ read (memory :> bytes64(word_add sp (word 24))) s=word(bb 2) /\
         read (memory :> bytes64(word_add sp (word 32))) s=word(bb 3) /\ read (memory :> bytes64(word_add sp (word 40))) s=word(bb 4))
    (\s. read PC s=word(pc+1092) /\ read X30 s=word(pc+832) /\ read SP s=sp /\
         read X0 s=word_add sp (word 296) /\ read X1 s=word_add sp (word 656) /\ read X8 s=word_add sp (word 704) /\
         dalek_field51_at (word_add sp (word 656)) (\i. bb i+c i) s)
    (MAYCHANGE [PC;X0;X1;X8;X9;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 656),40)] ,, MAYCHANGE [events])`,
  let load off lo hi =
    let tm = vsubst [mk_small_numeral off,`off:num`;lo,`lo:num`;hi,`hi:num`]
      `read(memory :> bytes128(word_add sp (word off))) s0 = word_join (word hi:int64) (word lo:int64)` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;WORD_ADD_0] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THEN
  EVERY [load 0 `bb 0:num` `bb 1:num`; load 16 `bb 1:num` `bb 2:num`; load 32 `bb 3:num` `bb 4:num`;
         load 576 `c 0:num` `c 1:num`;load 592 `c 2:num` `c 3:num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN ARM_STEPS_TAC CANDIDATE_DALEK_DIFF_TAIL_EXEC (1--15) THEN
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);WORD_ADD_ASSOC_CONSTS]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[WORD_ADD;DALEK_TAIL_JOIN_LANES;DALEK_TAIL_EXT_LANES;WORD_ADD_SYM]);;
