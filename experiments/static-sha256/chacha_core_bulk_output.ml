let CANDIDATE_CHACHA_BULK_OUTPUT_EXEC =
  let size = fst CANDIDATE_CHACHA_BULK_ROUNDS_EXEC in
  let _,suffix,exec = mk_sublist_of_mc "candidate_chacha_bulk_output_mc" candidate_chacha_apply_mc (`612`,`260`) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_chacha_apply_mc suffix 612)) in
  let decoded = Array.copy(snd CANDIDATE_CHACHA_BULK_ROUNDS_EXEC) in
  Array.iteri (fun i -> function None -> () | Some th ->
    let code = MATCH_MP (SPECL [`s:armstate`;`pc+612`] th) loaded in
    decoded.(i+612) <- Some(GENL [`s:armstate`;`pc:num`] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL code))))) (snd exec);
  size,decoded;;

(* Register and spill layout immediately after the fourth scalar FMOV.
   The low vector lanes already contain the indicated feed-forward sums. *)
let chacha20_bulk_feedforward_ready = new_definition
 `chacha20_bulk_feedforward_ready sp ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) ((a0',a1',a2',a3'),(b0',b1',b2',b3'),(c0',c1',c2',c3'),(d0',d1',d2',d3')) s <=>
    read Q0 s = (word_zx (word_add (c0:int32) c0'):int128) /\
    read Q1 s = word_insert (word_zx (word_add (a0:int32) a0'):int128) (32,32) (word_add (a1:int32) a1') /\
    read Q2 s = word_insert (word_zx (word_add (b0:int32) b0'):int128) (32,32) (word_add (b1:int32) b1') /\
    read Q3 s = (word_zx (word_add (d0:int32) d0'):int128) /\
    read X11 s = word_zx (a2:int32) /\
    read X13 s = word_zx (a2':int32) /\
    read X24 s = word_zx (a3':int32) /\
    read X28 s = word_zx (b2':int32) /\
    read X25 s = word_zx (b3':int32) /\
    read X2 s = word_zx (c1':int32) /\
    read X26 s = word_zx (c2':int32) /\
    read X23 s = word_zx (c3':int32) /\
    read X6 s = word_zx (d1':int32) /\
    read X27 s = word_zx (d2':int32) /\
    read X22 s = word_zx (d3':int32) /\
    read X8 s = word_zx (c1:int32) /\
    read X4 s = word_zx (d0:int32) /\
    read (memory :> bytes32(word_add sp (word 52))) s = (a3:int32) /\
    read (memory :> bytes32(word_add sp (word 40))) s = (b2:int32) /\
    read (memory :> bytes32(word_add sp (word 36))) s = (b3:int32) /\
    read (memory :> bytes32(word_add sp (word 24))) s = (c2:int32) /\
    read (memory :> bytes32(word_add sp (word 20))) s = (c3:int32) /\
    read (memory :> bytes32(word_add sp (word 16))) s = (d1:int32) /\
    read (memory :> bytes32(word_add sp (word 12))) s = (d2:int32) /\
    read (memory :> bytes32(word_add sp (word 8))) s = (d3:int32)`;;

let chacha20_xor = new_definition
 `chacha20_xor ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) ((a0',a1',a2',a3'),(b0',b1',b2',b3'),(c0',c1',c2',c3'),(d0',d1',d2',d3')) =
    ((word_xor (a0:int32) a0',word_xor (a1:int32) a1',word_xor (a2:int32) a2',word_xor (a3:int32) a3'),(word_xor (b0:int32) b0',word_xor (b1:int32) b1',word_xor (b2:int32) b2',word_xor (b3:int32) b3'),(word_xor (c0:int32) c0',word_xor (c1:int32) c1',word_xor (c2:int32) c2',word_xor (c3:int32) c3'),(word_xor (d0:int32) d0',word_xor (d1:int32) d1',word_xor (d2:int32) d2',word_xor (d3:int32) d3'))`;;

(* Process the only block of a one-block descriptor. Source and destination
   may overlap, including the in-place case. *)
let CANDIDATE_CHACHA20_BULK_XOR = prove
 (`!pc sp core src dst original working plaintext link.
    aligned 16 sp /\ nonoverlapping (sp,176) (dst,64) /\
    nonoverlapping (sp,176) (word_add core (word 48),4) /\
    nonoverlapping (dst,64) (word_add core (word 48),4) /\
    nonoverlapping (word pc,872) (dst,64) /\ nonoverlapping (word pc,872) (word_add core (word 48),4)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+612) /\
           read SP s = sp /\ read X20 s = word 0 /\
           read (memory :> bytes64 sp) s = core /\
           read (memory :> bytes64(word_add sp (word 64))) s = dst /\
           read (memory :> bytes64(word_add sp (word 72))) s = src /\
           read (memory :> bytes64(word_add sp (word 80))) s = link /\
           read (memory :> bytes64(word_add sp (word 88))) s = word 1 /\
           chacha20_bulk_feedforward_ready sp original working s /\ chacha20_words_at src plaintext s)
      (\s. read PC s = link /\ read SP s = word_add sp (word 176) /\
           chacha20_words_at dst (chacha20_xor plaintext (chacha20_feedforward original working)) s /\
           read (memory :> bytes32(word_add core (word 48))) s = word_add (chacha20_counter original) (word 1))
      (MAYCHANGE [PC;SP;X2;X4;X6;X8;X12;X13;X14;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(dst,64);memory :> bytes(word_add core (word 48),4)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;FORALL_PAIR_THM;chacha20_bulk_feedforward_ready;chacha20_counter;chacha20_words_at;chacha20_feedforward;chacha20_xor] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun tm -> MP_TAC(READ_MEMORY_MERGE_CONV 2 tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`read (memory :> bytes128 src) s0`;`read (memory :> bytes128(word_add src (word 16))) s0`;
     `read (memory :> bytes128(word_add src (word 32))) s0`;`read (memory :> bytes128(word_add src (word 48))) s0`] THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_OUTPUT_EXEC (1--65) THEN MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CHACHA20_ZX32;WORD_ADD_SYM;WORD_SUBWORD_XOR] THEN
  CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[WORD_ADD_SYM;WORD_XOR_SYM]);;

(* With a zero descriptor count, the linked bulk routine returns to its caller
   before loading the core or either buffer pointer. *)
let CANDIDATE_CHACHA20_BULK_EMPTY = prove
 (`!pc sp desc link.
    aligned 16 sp /\ nonoverlapping (sp,176) (word pc,872) /\ nonoverlapping (sp,176) (word_add desc (word 16),8)
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word pc /\
            read SP s = word_add sp (word 176) /\ read X1 s = desc /\ read X30 s = link /\
            read (memory :> bytes64(word_add desc (word 16))) s = word 0)
       (\s. read PC s = link /\ read SP s = word_add sp (word 176))
       (MAYCHANGE [PC;X8] ,, MAYCHANGE [memory :> bytes(sp,176)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("saved_" ^ fst(dest_const c)) c)
   [`X19`;`X20`;`X21`;`X22`;`X23`;`X24`;`X25`;`X26`;`X27`;`X28`] THEN
  ARM_SIM_TAC CANDIDATE_CHACHA_BULK_OUTPUT_EXEC (1--17));;

(* Bind each undecoded instruction to its byte offset inside the linked image. *)
(* The back edge and exit both produce a ciphertext block. The two base pointers in the descriptor are expressed relative to the current block, with 64-bit address arithmetic. *)
let CANDIDATE_CHACHA20_BULK_OUTPUT_ITERATION = prove
 (`!pc sp src dst cursor count original working plaintext.
    aligned 16 sp /\ nonoverlapping (word pc,872) (dst,64)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+612) /\
           read SP s = sp /\ read X20 s = cursor /\
           read (memory :> bytes64(word_add sp (word 64))) s = word_sub dst (word_shl cursor 6) /\
           read (memory :> bytes64(word_add sp (word 72))) s = word_sub src (word_shl cursor 6) /\
           read (memory :> bytes64(word_add sp (word 88))) s = count /\
           chacha20_bulk_feedforward_ready sp original working s /\ chacha20_words_at src plaintext s)
      (\s. read PC s = (if count = word_add cursor (word 1) then word(pc+832) else word(pc+112)) /\ read X20 s = word_add cursor (word 1) /\
           chacha20_words_at dst (chacha20_xor plaintext (chacha20_feedforward original working)) s /\
           read X4 s = word_zx (word_add (chacha20_counter original) (word 1)))
      (MAYCHANGE [PC;X2;X4;X6;X8;X12;X13;X14;X20;X22;X23;X24;X25;X26;X27;X28] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(dst,64)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;FORALL_PAIR_THM;chacha20_bulk_feedforward_ready;chacha20_counter;chacha20_words_at;chacha20_feedforward;chacha20_xor] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun tm -> MP_TAC(READ_MEMORY_MERGE_CONV 2 tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`read (memory :> bytes128 src) s0`;`read (memory :> bytes128(word_add src (word 16))) s0`;
     `read (memory :> bytes128(word_add src (word 32))) s0`;`read (memory :> bytes128(word_add src (word 48))) s0`] THEN
  SUBGOAL_THEN `word_add (word_sub dst (word_shl cursor 6)) (word_shl cursor 6):int64 = dst /\
                word_add (word_sub src (word_shl cursor 6)) (word_shl cursor 6):int64 = src` STRIP_ASSUME_TAC THENL
   [CONV_TAC WORD_RULE;ALL_TAC] THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_OUTPUT_EXEC (1--55) THEN
  ASM_CASES_TAC `count:int64 = word_add cursor (word 1)` THEN
  MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CHACHA20_ZX32;VAL_WORD_SUB_EQ_0;VAL_EQ;WORD_ADD_SYM;WORD_SUBWORD_XOR] THEN
  CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[WORD_ADD_SYM;WORD_XOR_SYM]);;
