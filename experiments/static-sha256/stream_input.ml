(* The input method's mask drops the high bit as well as the six offset bits.
   The Rust slice bound makes the high bit zero. *)
let SHA_STREAM_MASK = prove
 (`!len:int64. val len < 2 EXP 63
       ==> word_and len (word 0x7fffffffffffffc0) = word(64 * (val len DIV 64))`,
  GEN_TAC THEN DISCH_TAC THEN
  let mask = CONV_RULE NUM_REDUCE_CONV (ISPECL [`len:int64`;`63`] (CONJUNCT1 WORD_AND_MASK_WORD)) in
  let align = ISPECL [`len:int64`;`6`] (CONJUNCT1 WORD_AND_NOT_MASK_WORD) in
  SUBGOAL_THEN `word_and (len:int64) (word 0x7fffffffffffffff) = len` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN REWRITE_TAC[mask] THEN ASM_SIMP_TAC[MOD_LT;WORD_VAL;ARITH]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM (WORD_REDUCE_CONV
    `word_and (word 0x7fffffffffffffff:int64) (word_not (word 63))`)] THEN
  ASM_REWRITE_TAC[WORD_AND_ASSOC] THEN
  MATCH_ACCEPT_TAC (CONV_RULE NUM_REDUCE_CONV align));;

let SHA_STREAM_SPLIT = prove
 (`!src n input s. read (memory :> bytes(src,n)) s = input
    ==> read (memory :> bytes(src,64*(n DIV 64))) s = input MOD 2 EXP (8*(64*(n DIV 64))) /\
        read (memory :> bytes(word_add src (word(64*(n DIV 64))),n MOD 64)) s =
          input DIV 2 EXP (8*(64*(n DIV 64)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_MOD;READ_BYTES_DIV] THEN
  SUBGOAL_THEN `MIN n (64*(n DIV 64)) = 64*(n DIV 64) /\ n - 64*(n DIV 64) = n MOD 64`
    STRIP_ASSUME_TAC THENL
    [MP_TAC(SPECL [`n:num`;`64`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC;
     ASM_REWRITE_TAC[]]);;

(* Express the memcpy code load as a stable memory component. This preserves
   the linked helper across the preceding compression subroutine call. *)
let SHA_STREAM_CODE_IMAGE = prove
   (`!s pc code. aligned_bytes_loaded s pc code <=>
      4 divides val pc /\ read (memory :> bytes(pc,LENGTH code)) s = num_of_bytelist code`,
    REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
      SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;

let SHA_STREAM_MEMCPY_IMAGE =
  GENL [`s:armstate`;`a:int64`] (REWRITE_RULE[fst CANDIDATE_MEMCPY_EXEC]
     (SPECL [`s:armstate`;`a:int64`;`candidate_memcpy_mc:byte list`] SHA_STREAM_CODE_IMAGE));;

(* Incoming input is split into q complete blocks followed by r bytes. The
   proof follows both branches and uses the data contracts of both native callees. *)
let CANDIDATE_SHA256_INPUT_EMPTY_PARTS = prove
 (`!pc sp cs obj src len iv counter blocks suffix lr.
    aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    val len < 2 EXP 63 /\ val obj + 105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (cs,176) /\
    nonoverlapping (obj,105) (cs,176) /\
    ALLPAIRS nonoverlapping [(sp,48);(cs,176);(obj,105)]
        [(src,val len);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
           aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
           aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
           read SP s = word_add sp (word 48) /\ read X30 s = lr /\ C_ARGUMENTS [obj;src;len] s /\
           sha256_state_at obj (sha256_chain iv blocks 0) s /\
           read (memory :> bytes64(word_add obj (word 32))) s = counter /\
           read (memory :> bytes8(word_add obj (word 104))) s = word 0 /\
           read (memory :> bytes(src,64*(val len DIV 64))) s = blocks /\
           read (memory :> bytes(word_add src (word(64*(val len DIV 64))),val len MOD 64)) s = suffix)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
           sha256_state_at obj (sha256_chain iv blocks (val len DIV 64)) s /\
           read (memory :> bytes64(word_add obj (word 32))) s = word_add counter (word(val len DIV 64)) /\
           read (memory :> bytes8(word_add obj (word 104))) s = word(val len MOD 64) /\
           read (memory :> bytes(word_add obj (word 40),val len MOD 64)) s = suffix)
      (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48);memory :> bytes(cs,176)])`,
  let step i =
    let state = "s" ^ string_of_int i in
    ARM_VERBOSE_SUBSTEP_TAC SHA_INPUT_PREFIX_EXEC
      [CONJ (fst CANDIDATE_COMPRESS_EXEC) TRUTH] state THEN
    DISCARD_OLDSTATE_TAC state THEN CLARIFY_TAC in
  let cursor = REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_64;DIMINDEX_32;
                           DIMINDEX_8;MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV in
  let copy ret state =
    MP_TAC(SPECL [`val(len:int64) MOD 64`;`pc+305872`;`word_add obj (word 40):int64`;
                  `word_add src (word(64*(val(len:int64) DIV 64))):int64`;ret;`suffix:num`]
                 CANDIDATE_MEMCPY_BOUNDED_COPY) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC;NONOVERLAPPING_TAC]; ALL_TAC] THEN
    ASM_REWRITE_TAC(SHA_STREAM_MEMCPY_IMAGE::candidate_compress_abi @ [WORD_ADD_0;MULT_CLAUSES;WORD_VAL]) THEN
    ARM_BIGSTEP_TAC SHA_INPUT_PREFIX_EXEC state THEN
    TRY (ASM_REWRITE_TAC[WORD_ADD_0;WORD_VAL] THEN NO_TAC) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  REWRITE_TAC (C_ARGUMENTS::SHA256_MEM_FIELDS::SHA_STREAM_MEMCPY_IMAGE::candidate_compress_abi) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c)
    [`X19`;`X20`;`X21`;`X22`;`X29`] THEN
  SUBGOAL_THEN `val(len:int64) DIV 64 < 2 EXP 58 /\ val len MOD 64 < 64 /\
                64*(val len DIV 64)+val len MOD 64 = val len` STRIP_ASSUME_TAC THENL
    [MP_TAC(SPECL [`val(len:int64)`;`64`] DIVISION) THEN REWRITE_TAC[ARITH;RDIV_LT_EQ] THEN
     ASM_ARITH_TAC; ALL_TAC] THEN
  ASSUME_TAC (CONV_RULE NUM_REDUCE_CONV
    (ISPECL [`len:int64`;`6`] (CONJUNCT1 WORD_AND_MASK_WORD))) THEN
  ASM_CASES_TAC `val(len:int64) < 64` THENL
   [SUBGOAL_THEN `val(len:int64) DIV 64 = 0 /\ val len MOD 64 = val len` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DIV_LT;MOD_LT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[WORD_ADD_0;MULT_CLAUSES;WORD_VAL] THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `~(64 <= val(len:int64))` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    MAP_EVERY step (1--14) THEN copy `word(pc+56):int64` "s15" THEN
    MAP_EVERY step (16--21) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [cursor;
      ABBREV_TAC `n = val(len:int64)` THEN
      SUBGOAL_THEN `n < 64` ASSUME_TAC THENL [EXPAND_TAC "n" THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM (ASSUME `n = val(len:int64)`)]) THEN MONOTONE_MAYCHANGE_TAC];
    SUBGOAL_THEN `~(val (word_ushr (len:int64) 6) = 0)` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_USHR;DIV_EQ_0;ARITH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `64 <= val(len:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `word_and (len:int64) (word 0x7fffffffffffffc0) = word(64*(val len DIV 64))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[SHA_STREAM_MASK];ALL_TAC] THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY step (1--23) THEN
    MP_TAC(SPECL [`pc+20780`;`cs:int64`;`obj:int64`;`src:int64`;`val(len:int64) DIV 64`;
                  `word(pc+180):int64`;`iv:num->int32`;`blocks:num`] CANDIDATE_SHA256_COMPRESS_BLOCKS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC(C_ARGUMENTS::SHA256_MEM_FIELDS::word_ushr::ARITH::candidate_compress_abi) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[word_ushr;ARITH]) THEN ARM_BIGSTEP_TAC SHA_INPUT_PREFIX_EXEC "s24" THEN
    MAP_EVERY step (25--29) THEN copy `word(pc+200):int64` "s30" THEN
    MAP_EVERY step (31--35) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[word_ushr;ARITH] THEN cursor]);;

let CANDIDATE_SHA256_INPUT_EMPTY_CORRECT = prove
 (`!pc sp cs obj src len iv counter input lr.
    aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    val len < 2 EXP 63 /\ val obj + 105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (cs,176) /\
    nonoverlapping (obj,105) (cs,176) /\
    ALLPAIRS nonoverlapping [(sp,48);(cs,176);(obj,105)]
        [(src,val len);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
           aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
           aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
           read SP s = word_add sp (word 48) /\ read X30 s = lr /\ C_ARGUMENTS [obj;src;len] s /\
           sha256_state_at obj (sha256_chain iv input 0) s /\
           read (memory :> bytes64(word_add obj (word 32))) s = counter /\
           read (memory :> bytes8(word_add obj (word 104))) s = word 0 /\
           read (memory :> bytes(src,val len)) s = input)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
           sha256_state_at obj (sha256_chain iv (input MOD 2 EXP (8*(64*(val len DIV 64)))) (val len DIV 64)) s /\
           read (memory :> bytes64(word_add obj (word 32))) s = word_add counter (word(val len DIV 64)) /\
           read (memory :> bytes8(word_add obj (word 104))) s = word(val len MOD 64) /\
           read (memory :> bytes(word_add obj (word 40),val len MOD 64)) s =
             input DIV 2 EXP (8*(64*(val len DIV 64))))
      (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48);memory :> bytes(cs,176)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`cs:int64`;`obj:int64`;`src:int64`;`len:int64`;
                `iv:num->int32`;`counter:int64`;`input MOD 2 EXP (8*(64*(val(len:int64) DIV 64)))`;
                `input DIV 2 EXP (8*(64*(val(len:int64) DIV 64)))`;`lr:int64`]
          CANDIDATE_SHA256_INPUT_EMPTY_PARTS) THEN
  ASM_REWRITE_TAC[ensures;CONJUNCT1 sha256_chain] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
    MATCH_MP_TAC (SPEC `s:armstate` th)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SHA_STREAM_SPLIT THEN ASM_REWRITE_TAC[]);;

(* Common suffix entered after any partially occupied block has been consumed.
   The six saved registers are the original caller's stack frame. *)
let CANDIDATE_SHA256_INPUT_TAIL_PARTS = prove
 (`!pc sp cs obj src n iv counter blocks suffix lr fp r22 r21 r20 r19.
    aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    n < 2 EXP 63 /\ val obj + 105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (cs,176) /\
    nonoverlapping (obj,105) (cs,176) /\
    ALLPAIRS nonoverlapping [(sp,48);(cs,176);(obj,105)]
        [(src,n);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word(pc+136) /\
           aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
           aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
           read SP s = sp /\ read X19 s = obj /\ read X1 s = src /\ read X2 s = word n /\
           read (memory :> bytes64 sp) s = fp /\
           read (memory :> bytes64(word_add sp (word 8))) s = lr /\
           read (memory :> bytes64(word_add sp (word 16))) s = r22 /\
           read (memory :> bytes64(word_add sp (word 24))) s = r21 /\
           read (memory :> bytes64(word_add sp (word 32))) s = r20 /\
           read (memory :> bytes64(word_add sp (word 40))) s = r19 /\
           sha256_state_at obj (sha256_chain iv blocks 0) s /\
           read (memory :> bytes64(word_add obj (word 32))) s = counter /\
           read (memory :> bytes(src,64*(n DIV 64))) s = blocks /\
           read (memory :> bytes(word_add src (word(64*(n DIV 64))),n MOD 64)) s = suffix)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
           read X29 s = fp /\ read X22 s = r22 /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
           sha256_state_at obj (sha256_chain iv blocks (n DIV 64)) s /\
           read (memory :> bytes64(word_add obj (word 32))) s = word_add counter (word(n DIV 64)) /\
           read (memory :> bytes8(word_add obj (word 104))) s = word(n MOD 64) /\
           read (memory :> bytes(word_add obj (word 40),n MOD 64)) s = suffix)
      (MAYCHANGE [SP;X18;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(cs,176)])`,
  let step i =
    let state = "s" ^ string_of_int i in
    ARM_VERBOSE_SUBSTEP_TAC SHA_INPUT_PREFIX_EXEC [CONJ (fst CANDIDATE_COMPRESS_EXEC) TRUTH] state THEN
    DISCARD_OLDSTATE_TAC state THEN CLARIFY_TAC in
  let copy =
    MP_TAC(SPECL [`n MOD 64`;`pc+305872`;`word_add obj (word 40):int64`;
                  `word_add src (word(64*(n DIV 64))):int64`;`word(pc+200):int64`;`suffix:num`]
                 CANDIDATE_MEMCPY_BOUNDED_COPY) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC;NONOVERLAPPING_TAC]; ALL_TAC] THEN
    ASM_REWRITE_TAC(SHA_STREAM_MEMCPY_IMAGE::candidate_compress_abi @ [WORD_ADD_0;MULT_CLAUSES]) THEN
    ARM_BIGSTEP_TAC SHA_INPUT_PREFIX_EXEC "copyret" THEN
    TRY (ASM_REWRITE_TAC[WORD_ADD_0;WORD_VAL] THEN NO_TAC) in
  let finish = MAP_EVERY step (31--35) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[word_ushr;ARITH] THEN
    SIMP_TAC[WORD_ZX_WORD_SIMPLE;DIMINDEX_8;DIMINDEX_32;DIMINDEX_64;ARITH] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  REWRITE_TAC (SHA256_MEM_FIELDS::SHA_STREAM_MEMCPY_IMAGE::candidate_compress_abi) THEN
  SUBGOAL_THEN `val (word n:int64) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n DIV 64 < 2 EXP 58 /\ n MOD 64 < 64 /\ 64*(n DIV 64)+n MOD 64 = n` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`;`64`] DIVISION) THEN REWRITE_TAC[ARITH;RDIV_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_and (word n:int64) (word 63) = word(n MOD 64) /\
                word_and (word n:int64) (word 0x7fffffffffffffc0) = word(64*(n DIV 64))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MP_TAC (CONV_RULE NUM_REDUCE_CONV
      (ISPECL [`word n:int64`;`6`] (CONJUNCT1 WORD_AND_MASK_WORD))) THEN ASM_REWRITE_TAC[];
     MP_TAC (SPEC `word n:int64` SHA_STREAM_MASK) THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  ASM_CASES_TAC `n < 64` THENL
   [SUBGOAL_THEN `n DIV 64 = 0 /\ n MOD 64 = n` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[DIV_LT;MOD_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `word_ushr (word n:int64) 6 = word 0` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[word_ushr;ARITH]; ALL_TAC] THEN
    ASM_REWRITE_TAC[WORD_ADD_0;MULT_CLAUSES] THEN REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY step (1--8) THEN copy THEN finish;
    SUBGOAL_THEN `~(val (word_ushr (word n:int64) 6) = 0)` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[VAL_WORD_USHR;DIV_EQ_0;ARITH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY step (1--11) THEN
    MP_TAC(SPECL [`pc+20780`;`cs:int64`;`obj:int64`;`src:int64`;`n DIV 64`;
                 `word(pc+180):int64`;`iv:num->int32`;`blocks:num`] CANDIDATE_SHA256_COMPRESS_BLOCKS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC(C_ARGUMENTS::SHA256_MEM_FIELDS::word_ushr::ARITH::candidate_compress_abi) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[word_ushr;ARITH]) THEN ARM_BIGSTEP_TAC SHA_INPUT_PREFIX_EXEC "compressed" THEN
    MAP_EVERY step (25--29) THEN copy THEN finish]);;

let CANDIDATE_SHA256_INPUT_TAIL_CORRECT = prove
 (`!pc sp cs obj src n iv counter input lr fp r22 r21 r20 r19.
    aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    n < 2 EXP 63 /\ val obj + 105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (cs,176) /\
    nonoverlapping (obj,105) (cs,176) /\
    ALLPAIRS nonoverlapping [(sp,48);(cs,176);(obj,105)]
        [(src,n);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word(pc+136) /\
           aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
           aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
           read SP s = sp /\ read X19 s = obj /\ read X1 s = src /\ read X2 s = word n /\
           read (memory :> bytes64 sp) s = fp /\
           read (memory :> bytes64(word_add sp (word 8))) s = lr /\
           read (memory :> bytes64(word_add sp (word 16))) s = r22 /\
           read (memory :> bytes64(word_add sp (word 24))) s = r21 /\
           read (memory :> bytes64(word_add sp (word 32))) s = r20 /\
           read (memory :> bytes64(word_add sp (word 40))) s = r19 /\
           sha256_state_at obj (sha256_chain iv input 0) s /\
           read (memory :> bytes64(word_add obj (word 32))) s = counter /\
           read (memory :> bytes(src,n)) s = input)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
           read X29 s = fp /\ read X22 s = r22 /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
           sha256_state_at obj (sha256_chain iv (input MOD 2 EXP (8*(64*(n DIV 64)))) (n DIV 64)) s /\
           read (memory :> bytes64(word_add obj (word 32))) s = word_add counter (word(n DIV 64)) /\
           read (memory :> bytes8(word_add obj (word 104))) s = word(n MOD 64) /\
           read (memory :> bytes(word_add obj (word 40),n MOD 64)) s = input DIV 2 EXP (8*(64*(n DIV 64))))
      (MAYCHANGE [SP;X18;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(cs,176)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`cs:int64`;`obj:int64`;`src:int64`;`n:num`;
                `iv:num->int32`;`counter:int64`;`input MOD 2 EXP (8*(64*(n DIV 64)))`;
                `input DIV 2 EXP (8*(64*(n DIV 64)))`;`lr:int64`;`fp:int64`;
                `r22:int64`;`r21:int64`;`r20:int64`;`r19:int64`] CANDIDATE_SHA256_INPUT_TAIL_PARTS) THEN
  ASM_REWRITE_TAC[ensures;CONJUNCT1 sha256_chain] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN MATCH_MP_TAC (SPEC `s:armstate` th)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SHA_STREAM_SPLIT THEN ASM_REWRITE_TAC[]);;
