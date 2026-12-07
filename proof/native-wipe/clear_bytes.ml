(* Exact production clear_bytes leaf under the pinned s2n-bignum ARM model.
 * The checker supplies the bytes extracted from the linked service symbol.
 * This theorem concerns architectural memory on normal return; it does not
 * establish caller coverage, asynchronous cleanup or physical erasure. *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/consttime.ml";;

let clear_bytes_mc = define_assert_word_list "clear_bytes_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CLEAR_BYTES_BIN")))
[
  0xb40000a1;       (* CBZ X1, pc + 20 *)
  0xf1000421;       (* SUBS X1, X1, #1 *)
  0x3900001f;       (* STRB WZR, [X0] *)
  0x91000400;       (* ADD X0, X0, #1 *)
  0x54ffffa1;       (* B.NE pc - 12 *)
  0xd65f03c0        (* RET X30 *)
];;

let CLEAR_BYTES_EXEC = ARM_MK_EXEC_RULE clear_bytes_mc;;

let CLEAR_BYTES_PREFIX_STEP = prove
 (`!z i s.
      read (memory :> bytes(z,i + 1)) s =
      read (memory :> bytes(z,i)) s +
      2 EXP (8 * i) *
      val(read (memory :> bytes8(word_add z (word i))) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE;
              READ_BYTES_BYTES8]);;

let CLEAR_BYTES_CORRECT = prove
 (`!z n pc.
      n < 2 EXP 63 /\ val z + n < 2 EXP 64 /\
      nonoverlapping (word pc,24) (z,n)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) clear_bytes_mc /\
                read PC s = word pc /\
                C_ARGUMENTS [z; word n] s)
           (\s. read PC s = word (pc + 20) /\
                read X0 s = word_add z (word n) /\
                read X1 s = word 0 /\
                read (memory :> bytes(z,n)) s = 0)
           (MAYCHANGE [PC; X0; X1] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(z,n)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN VAL_INT64_TAC `n:num` THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CLEAR_BYTES_EXEC [1] THEN
    REWRITE_TAC[WORD_ADD_0; READ_MEMORY_BYTES_TRIVIAL]; ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `n:num` `pc + 4` `pc + 16`
   `\i s. read X0 s = word_add z (word i) /\
          read X1 s = word(n - i) /\
          read (memory :> bytes(z,i)) s = 0 /\
          (i = 0 \/ (read ZF s <=> i = n))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ARM_SIM_TAC CLEAR_BYTES_EXEC [1] THEN
    ASM_REWRITE_TAC[WORD_ADD_0; SUB_0; READ_MEMORY_BYTES_TRIVIAL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `n - i:num` THEN
    REWRITE_TAC[CLEAR_BYTES_PREFIX_STEP] THEN
    ARM_SIM_TAC CLEAR_BYTES_EXEC (1--3) THEN
    ASM_REWRITE_TAC[VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE;
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
       [AP_TERM_TAC THEN ARITH_TAC; ASM_ARITH_TAC];
      ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      ASM_ARITH_TAC];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ARM_SIM_TAC CLEAR_BYTES_EXEC [1];
    ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CLEAR_BYTES_EXEC [1] THEN
    ASM_REWRITE_TAC[SUB_REFL]]);;

let CLEAR_BYTES_SUBROUTINE_CORRECT = prove
 (`!z n pc returnaddress.
      n < 2 EXP 63 /\ val z + n < 2 EXP 64 /\
      nonoverlapping (word pc,24) (z,n)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) clear_bytes_mc /\
                read PC s = word pc /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; word n] s)
           (\s. read PC s = returnaddress /\
                read X0 s = word_add z (word n) /\
                read X1 s = word 0 /\
                read (memory :> bytes(z,n)) s = 0)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,n)])`,
  ARM_ADD_RETURN_NOSTACK_TAC CLEAR_BYTES_EXEC CLEAR_BYTES_CORRECT);;

(* The event theorem rules out intermediate architectural data reads and out-of-range
 * writes. Length, address and control-flow locations are public parameters.
 * It is separate from the postcondition/frame theorem above. *)
let CLEAR_BYTES_SUBROUTINE_SAFE = prove
 (`exists f_events.
    forall e z n pc returnaddress.
      n < 2 EXP 63 /\ val z + n < 2 EXP 64 /\
      nonoverlapping (word pc,24) (z,n)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) clear_bytes_mc /\
                read PC s = word pc /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; word n] s /\
                read events s = e)
           (\s. read PC s = returnaddress /\
                exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events z n pc returnaddress /\
                  memaccess_inbounds e2 [] [z,n])
           (\s s'. true)`,
  CONCRETIZE_F_EVENTS_TAC
   `\(z:int64) (n:num) (pc:num) (returnaddress:int64).
      if n = 0 then f_ev_zero z n pc returnaddress
      else APPEND (f_ev_post z n pc returnaddress)
             (APPEND (ENUMERATEL n (f_ev_loop z n pc returnaddress))
                     (f_ev_pre z n pc returnaddress)) :uarch_event list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`z:int64`; `n:num`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN VAL_INT64_TAC `n:num` THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
      ~canonicalize_pc_diff:false CLEAR_BYTES_EXEC (1--2) THEN
    DISCHARGE_SAFETY_PROPERTY_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `n:num` `pc + 4` `pc + 20`
   `\i s. read X0 s = word_add z (word i) /\
          read X1 s = word(n - i) /\
          read X30 s = returnaddress` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
      ~canonicalize_pc_diff:false CLEAR_BYTES_EXEC [1] THEN
    ASM_REWRITE_TAC[WORD_ADD_0; SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `n - i:num` THEN
    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
      ~canonicalize_pc_diff:false CLEAR_BYTES_EXEC (1--4) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      ASM_ARITH_TAC;
      CONV_TAC WORD_RULE;
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
       [AP_TERM_TAC THEN ARITH_TAC; ASM_ARITH_TAC];
      DISCHARGE_SAFETY_PROPERTY_TAC];
    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
      ~canonicalize_pc_diff:false CLEAR_BYTES_EXEC [1] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

(* Actual Noise Primitives::wipe adapter in the same linked image: the Rust
 * receiver occupies X0, while the slice pointer/length occupy X1/X2. *)
let noise_wipe_mc = define_assert_word_list "noise_wipe_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_NOISE_WIPE_BIN")))
[
  0xaa0103e0;       (* MOV X0, X1 *)
  0xaa0203e1;       (* MOV X1, X2 *)
  0x17fffcec        (* B pc - 3152: helper at adapter entry - 3144 *)
];;

let NOISE_WIPE_EXEC = ARM_MK_EXEC_RULE noise_wipe_mc;;

(* Preserve the independently loaded helper while stepping the adapter. *)
let NOISE_WIPE_PREFIX_TAC =
  REWRITE_TAC[C_ARGUMENTS] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun s ->
    ARM_VERBOSE_SUBSTEP_TAC NOISE_WIPE_EXEC
      [CONJ (fst CLEAR_BYTES_EXEC) TRUTH] s THEN DISCARD_OLDSTATE_TAC s)
    ["s1"; "s2"; "s3"] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let NOISE_WIPE_SUBROUTINE_CORRECT = prove
 (`!receiver z n pc returnaddress.
      n < 2 EXP 63 /\ val z + n < 2 EXP 64 /\
      nonoverlapping (word pc,24) (z,n) /\
      nonoverlapping (word (pc + 3144),12) (z,n)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) clear_bytes_mc /\
                read PC s = word (pc + 3144) /\
                aligned_bytes_loaded s (word (pc + 3144)) noise_wipe_mc /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [receiver; z; word n] s)
           (\s. read PC s = returnaddress /\
                read X0 s = word_add z (word n) /\
                read X1 s = word 0 /\
                read (memory :> bytes(z,n)) s = 0)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,n)])`,
  MAP_EVERY X_GEN_TAC
   [`receiver:int64`; `z:int64`; `n:num`; `pc:num`; `returnaddress:int64`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc:num`
   `\s. read X30 s = returnaddress /\ C_ARGUMENTS [z; word n] s` THEN
  CONJ_TAC THENL
   [ABBREV_TAC `adapter_pc = pc + 3144` THEN
    NOISE_WIPE_PREFIX_TAC THEN
    EXPAND_TAC "adapter_pc" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[WORD_ADD_0];
    MATCH_MP_TAC (REWRITE_RULE
      [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
       MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS]
      CLEAR_BYTES_SUBROUTINE_CORRECT) THEN ASM_REWRITE_TAC[]]);;

let NOISE_WIPE_SUBROUTINE_SAFE = prove
 (`exists f_events.
    forall e receiver z n pc returnaddress.
      n < 2 EXP 63 /\ val z + n < 2 EXP 64 /\
      nonoverlapping (word pc,24) (z,n) /\
      nonoverlapping (word (pc + 3144),12) (z,n)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) clear_bytes_mc /\
                read PC s = word (pc + 3144) /\
                aligned_bytes_loaded s (word (pc + 3144)) noise_wipe_mc /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [receiver; z; word n] s /\
                read events s = e)
           (\s. read PC s = returnaddress /\
                exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events z n pc returnaddress /\
                  memaccess_inbounds e2 [] [z,n])
           (\s s'. true)`,
  MP_TAC CLEAR_BYTES_SUBROUTINE_SAFE THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f_clear:int64->num->num->int64->uarch_event list`
    (LABEL_TAC "H_CLEAR_SAFE")) THEN
  EXISTS_TAC
   `\(z:int64) (n:num) (pc:num) (returnaddress:int64).
      APPEND (f_clear z n pc returnaddress)
             [EventJump (word (pc + 3152),word pc)]` THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
  EXISTS_TAC
   `\s. aligned_bytes_loaded s (word pc) clear_bytes_mc /\
        read PC s = word pc /\ read X30 s = returnaddress /\
        C_ARGUMENTS [z;word n] s /\
        read events s = CONS (EventJump (word (pc + 3152),word pc)) e` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; seq]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ABBREV_TAC `adapter_pc = pc + 3144` THEN
    NOISE_WIPE_PREFIX_TAC THEN
    EXPAND_TAC "adapter_pc" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[WORD_ADD_0];
    ENSURES_POSTCONDITION_TAC
     `\s. read PC s = returnaddress /\
          exists e2.
            read events s =
              APPEND e2 (CONS (EventJump (word (pc + 3152),word pc)) e) /\
            e2 = f_clear z n pc returnaddress /\
            memaccess_inbounds e2 [] [z,n]` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `e2:uarch_event list` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `APPEND (e2:uarch_event list)
        [EventJump (word (pc + 3152),word pc)]` THEN
      ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; MEMACCESS_INBOUNDS_APPEND;
                      memaccess_inbounds; ALL];
      USE_THEN "H_CLEAR_SAFE" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;
