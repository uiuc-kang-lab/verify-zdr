(* The initial skip and the first swap compose without a scalar-bit oracle.
   The old current bit starts at zero; the selected new bit is exactly 254. *)
let CANDIDATE_DALEK_LADDER_FIRST =
  let loaded = [CONJ(CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:byte list->num` candidate_dalek_mul_mc)) TRUTH;
    CONJ(fst CANDIDATE_DALEK_NTH_EXEC) TRUTH; CONJ(fst CANDIDATE_DALEK_BLACK_BOX_EXEC) TRUTH] in
  let b = `bit 254 (raw:int256)` in
  let live extras = mk_abs(`s:armstate`,list_mk_conj
    ([`aligned_bytes_loaded s (word(pc+716)) candidate_dalek_nth_mc`;
      `aligned_bytes_loaded s (word(pc+880)) candidate_dalek_black_box_mc`;
      `read SP s = sp`;`read X29 s = word_add sp (word 256)`;`read X21 s = word 0`;
      `dalek_ladder_point sp 48 p s`;`dalek_ladder_point sp 128 q s`] @
      map(vsubst [b,`b:bool`]) extras)) in
  let expanded = CONV_RULE (ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) o
                 REWRITE_RULE[dalek_ladder_point;C_ARGUMENTS;WORD_ZX_BITVAL;SOME_FLAGS;WORD_ADD_ASSOC_CONSTS] in
  let use th = MP_TAC(expanded th) THEN ARM_ENSURES_SUBSUBLEMMA_TAC loaded "s0" "s1" THEN ASM_REWRITE_TAC[] in
  let call th = MP_TAC th THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);DISCH_THEN use] in
  let join pc keep = ENSURES_SEQUENCE_TAC pc (live keep) THEN REWRITE_TAC[dalek_ladder_point] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC in
  prove(`!pc bb sp seed (raw:int256) p q.
    aligned 16 sp /\ aligned 16 bb /\ word_add bb (word 16) = sp /\
    ALLPAIRS nonoverlapping [(sp,352);(bb,16)] [(word pc,716);(word(pc+716),164);(word(pc+880),20);(seed,32)] /\
    nonoverlapping (bb,16) (sp,352)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+528) /\
           aligned_bytes_loaded s (word(pc+716)) candidate_dalek_nth_mc /\
           aligned_bytes_loaded s (word(pc+880)) candidate_dalek_black_box_mc /\ read SP s = sp /\
           read X0 s = word 0 /\ read X20 s = word 1 /\ read X21 s = word 0 /\
           read X29 s = word_add sp (word 256) /\ read (memory :> bytes256 seed) s = raw /\
           read (memory :> bytes64(word_add sp (word 208))) s = seed /\
           read (memory :> bytes64(word_add sp (word 216))) s = word 0 /\
           read (memory :> bytes64(word_add sp (word 224))) s = word 256 /\
           dalek_ladder_point sp 48 p s /\ dalek_ladder_point sp 128 q s)
      (\s. read PC s = word_sub (word pc) (word 1756) /\ read X30 s = word(pc+520) /\ read SP s = sp /\
           C_ARGUMENTS [word_add sp (word 48);word_add sp (word 128);word_add sp (word 8)] s /\
           read X23 s = word(bitval(bit 254 raw)) /\ read X20 s = word 0 /\ read X29 s = word_add sp (word 256) /\
           read (memory :> bytes64(word_add sp (word 224))) s = word 254 /\
           dalek_ladder_point sp 48 (if bit 254 raw then q else p) s /\
           dalek_ladder_point sp 128 (if bit 254 raw then p else q) s)
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                  X19;X20;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 48),160);memory :> bytes(word_add sp (word 224),16);
                  memory :> bytes(bb,16)] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;SOME_FLAGS;C_ARGUMENTS;dalek_ladder_point] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    join `pc+716` [`read X30 s = word(pc+548)`;`read X0 s = word_add sp (word 208)`;`read X1 s = word 1`;
      `read X23 s = word 0`;`read (memory :> bytes64(word_add sp (word 232))) s = word 0`;
      `read (memory :> bytes64(word_add sp (word 208))) s = seed`;`read (memory :> bytes256 seed) s = raw`;
      `read (memory :> bytes64(word_add sp (word 216))) s = word 0`;
      `read (memory :> bytes64(word_add sp (word 224))) s = word 256`] THENL
     [call(SPECL [`pc:num`;`sp:int64`] CANDIDATE_DALEK_LADDER_FIRST_CALL);ALL_TAC] THEN
    join `pc+548` [`read X0 s = word(bitval b)`;`read X23 s = word 0`;
      `read (memory :> bytes64(word_add sp (word 232))) s = word 0`;
      `read (memory :> bytes64(word_add sp (word 224))) s = word 254`] THENL
     [call(SPECL [`pc+716`;`bb:int64`;`word_add sp (word 208):int64`;`seed:int64`;`raw:int256`;
        `word(pc+548):int64`;`word_add sp (word 256):int64`] CANDIDATE_DALEK_NTH_FIRST);ALL_TAC] THEN
    let state = [`read X20 s = word 0`;`read X23 s = word(bitval b)`;`read X0 s = word(bitval b)`;
                 `read (memory :> bytes64(word_add sp (word 224))) s = word 254`] in
    join `pc+880` (`read X30 s = word(pc+260)`::state) THENL
     [use(SPECL [`pc:num`;`sp:int64`;b] CANDIDATE_DALEK_LADDER_FIRST_CHOICE);ALL_TAC] THEN
    join `pc+260` state THENL
     [call(SPECL [`pc+880`;`bb:int64`;`word(pc+260):int64`;mk_comb(`\b. word(bitval b):byte`,b)]
          CANDIDATE_DALEK_CHOICE_ID |> BETA_RULE);ALL_TAC] THEN
    call(SPECL [`pc:num`;`sp:int64`;b;`p:num->int64`;`q:num->int64`] CANDIDATE_DALEK_LADDER_SWAP));;
