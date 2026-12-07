(* The concrete SHA-256 candidate HMAC calls its hash adapter twice, then
 * calls clear_bytes directly on each 64-byte pad. All 71 words, including
 * the four branch displacements, are bound to the extracted symbol. *)

needs "arm/proofs/base.ml";;

let candidate_hmac_mc = define_assert_word_list "candidate_hmac_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_HMAC_BIN")))
  [
    0xd10303ff; 0xa90a7bfd; 0xa90b4ff4; 0x910283fd; 0x4f01e6c0; 0x4f02e781;
    0xaa0103f3; 0xad400c42; 0xaa0003f4; 0xd10083a8; 0x910003e1; 0xaa1303e0;
    0x52800802; 0xad0103e0; 0x6e201c44; 0x6e201c60; 0xad0307e1; 0x6e211c42;
    0x6e211c61; 0xad0003e4; 0xad0207e2; 0x94001dff; 0x910103e1; 0xd10083a3;
    0xaa1403e8; 0xaa1303e0; 0x52800802; 0x52800404; 0x94001df8; 0x910003e0;
    0x52800801; 0x9400e82d; 0x910103e0; 0x52800801; 0x9400e82a; 0x381e03bf;
    0x381e13bf; 0x381e23bf; 0x381e33bf; 0x381e43bf; 0x381e53bf; 0x381e63bf;
    0x381e73bf; 0x381e83bf; 0x381e93bf; 0x381ea3bf; 0x381eb3bf; 0x381ec3bf;
    0x381ed3bf; 0x381ee3bf; 0x381ef3bf; 0x381f03bf; 0x381f13bf; 0x381f23bf;
    0x381f33bf; 0x381f43bf; 0x381f53bf; 0x381f63bf; 0x381f73bf; 0x381f83bf;
    0x381f93bf; 0x381fa3bf; 0x381fb3bf; 0x381fc3bf; 0x381fd3bf; 0x381fe3bf;
    0x381ff3bf; 0xa94b4ff4; 0xa94a7bfd; 0x910303ff; 0xd65f03c0;
  ];;

let CANDIDATE_HMAC_EXEC = ARM_MK_EXEC_RULE candidate_hmac_mc;;

let candidate_hmac_hash_offset = mk_small_numeral 30800;;
let candidate_hmac_clear_offset = mk_small_numeral 237872;;

(* First native hash entry. The theorem deliberately leaves the hash's
 * functional result and the receiver domain to the native contract. *)
let CANDIDATE_HMAC_FIRST_HASH_CALL = prove
 (vsubst [candidate_hmac_hash_offset,`hashpc:num`]
  `!pc sp result receiver key data len fp lr x19 x20.
     aligned 16 sp /\ nonoverlapping (word pc,284) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\ read PC s = word pc /\
            read SP s = word_add sp (word 192) /\
            C_ARGUMENTS [result;receiver;key;data;len] s /\
            read X29 s = fp /\ read X30 s = lr /\
            read X19 s = x19 /\ read X20 s = x20)
       (\s. read PC s = word(pc + hashpc) /\ read X30 s = word(pc + 88) /\
            read SP s = sp /\ read X29 s = word_add sp (word 160) /\
            read X19 s = receiver /\ read X20 s = result /\
            C_ARGUMENTS [receiver;sp;word 64;data;len] s /\
            read X8 s = word_add sp (word 128) /\
            read (memory :> bytes64(word_add sp (word 160))) s = fp /\
            read (memory :> bytes64(word_add sp (word 168))) s = lr /\
            read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
            read (memory :> bytes64(word_add sp (word 184))) s = x19)
       (MAYCHANGE [PC; SP; X0; X1; X2; X8; X19; X20; X29; X30] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(sp,192)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
  ARM_SIM_TAC CANDIDATE_HMAC_EXEC (1--22) THEN CONV_TAC WORD_RULE);;

let CANDIDATE_HMAC_SECOND_HASH_CALL = prove
 (vsubst [candidate_hmac_hash_offset,`hashpc:num`]
  `!pc sp result receiver.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\
            read PC s = word(pc + 88) /\ read SP s = sp /\
            read X29 s = word_add sp (word 160) /\
            read X19 s = receiver /\ read X20 s = result)
       (\s. read PC s = word(pc + hashpc) /\ read X30 s = word(pc + 116) /\
            C_ARGUMENTS [receiver;word_add sp (word 64);word 64;
                         word_add sp (word 128);word 32] s /\ read X8 s = result)
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X8; X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC CANDIDATE_HMAC_EXEC (1--7) THEN CONV_TAC WORD_RULE);;

(* Compose the two pointer/length instructions and BL with the leaf theorem. *)
let candidate_hmac_wipe_call_zero outer =
  let num = mk_small_numeral in
  let entry = num (if outer then 128 else 116)
  and resume = num (if outer then 140 else 128)
  and pad = if outer then `word_add (sp:int64) (word 64)` else `sp:int64` in
  let inst = vsubst [candidate_hmac_clear_offset,`helper:num`;entry,`entry:num`;resume,`resume:num`;
                     pad,`z:int64`] in
  prove
   (list_mk_forall ([`pc:num`;`sp:int64`],inst `
       val z + 64 < 2 EXP 64 /\
       nonoverlapping (word(pc + helper),24) (z,64)
       ==> ensures arm
         (\s. aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
              read PC s = word(pc + entry) /\
              aligned_bytes_loaded s (word pc) candidate_hmac_mc /\
              read SP s = sp)
         (\s. read PC s = word(pc + resume) /\
              read X0 s = word_add z (word 64) /\ read X1 s = word 0 /\
              read (memory :> bytes(z,64)) s = 0)
         (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(z,64)])`),
    MAP_EVERY X_GEN_TAC [`pc:num`;`sp:int64`] THEN STRIP_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
                MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
    ENSURES_SEQUENCE_TAC (inst `pc + helper`)
      (inst `\s. read X30 s = word(pc + resume) /\ C_ARGUMENTS [z;word 64] s`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[C_ARGUMENTS] THEN REWRITE_TAC(!simulation_precanon_thms) THEN
      ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY (fun s ->
        ARM_VERBOSE_SUBSTEP_TAC CANDIDATE_HMAC_EXEC
          [CONJ (fst CLEAR_BYTES_EXEC) TRUTH] s THEN
        DISCARD_OLDSTATE_TAC s) ["s1";"s2";"s3"] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
      EXISTS_TAC (inst `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE [memory :> bytes(z,64)]`) THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
                  MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
      CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [pad;`64`;inst `pc + helper`;inst `word(pc + resume):int64`]
                   CLEAR_BYTES_SUBROUTINE_CORRECT) THEN
      REWRITE_TAC[GSYM ADD_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
      RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;

let CANDIDATE_HMAC_INNER_WIPE_ZERO = candidate_hmac_wipe_call_zero false;;
let CANDIDATE_HMAC_OUTER_WIPE_ZERO = candidate_hmac_wipe_call_zero true;;

(* From the second hash return, keep the first pad's value across the second
 * wipe and carry both across the digest stores and register restoration. *)
let CANDIDATE_HMAC_POSTHASH_RESTORE_PADS_ZERO =
  let inst = vsubst [candidate_hmac_clear_offset,`helper:num`] in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let apply th =
    MP_TAC (REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC
      (map (fun ex -> CONJ (fst ex) TRUTH) [CANDIDATE_HMAC_EXEC;CLEAR_BYTES_EXEC])
      "s0" "s1" THEN ASM_REWRITE_TAC[] in
  prove
   (inst `!pc sp lr fp x19 x20.
     aligned 16 sp /\ val sp + 192 < 2 EXP 64 /\
     nonoverlapping (word pc,284) (sp,192) /\
     nonoverlapping (word(pc + helper),24) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\
            read PC s = word(pc + 116) /\
            aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
            read SP s = sp /\
            read X29 s = word_add sp (word 160) /\
            read (memory :> bytes64(word_add sp (word 168))) s = lr /\
            read (memory :> bytes64(word_add sp (word 160))) s = fp /\
            read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
            read (memory :> bytes64(word_add sp (word 184))) s = x19)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
            read (memory :> bytes(sp,64)) s = 0 /\
            read (memory :> bytes(word_add sp (word 64),64)) s = 0 /\
            read (memory :> bytes256(word_add sp (word 128))) s = word 0 /\
            read X19 s = x19 /\ read X20 s = x20 /\ read X29 s = fp /\ read X30 s = lr)
       (MAYCHANGE [SP; X19; X20; X29; X30] ,,
        MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,160)])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC abi THEN
    ENSURES_SEQUENCE_TAC `pc + 128` (inst
     `\s. aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
          read SP s = sp /\
          read X29 s = word_add sp (word 160) /\
          read (memory :> bytes64(word_add sp (word 168))) s = lr /\
          read (memory :> bytes64(word_add sp (word 160))) s = fp /\
          read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
          read (memory :> bytes64(word_add sp (word 184))) s = x19 /\
          read (memory :> bytes(sp,64)) s = 0`) THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`] CANDIDATE_HMAC_INNER_WIPE_ZERO) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC);
                       DISCH_THEN apply]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 140`
     `\s. read SP s = sp /\ read X29 s = word_add sp (word 160) /\
          read (memory :> bytes64(word_add sp (word 168))) s = lr /\
          read (memory :> bytes64(word_add sp (word 160))) s = fp /\
          read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
          read (memory :> bytes64(word_add sp (word 184))) s = x19 /\
          read (memory :> bytes(sp,64)) s = 0 /\
          read (memory :> bytes(word_add sp (word 64),64)) s = 0` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`] CANDIDATE_HMAC_OUTER_WIPE_ZERO) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
        REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
        DISCH_THEN apply];
      REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC CANDIDATE_HMAC_EXEC (1--36) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;

(* H supplies the native hash domain. A call may write its digest to dst
 * and may use an adapter frame, hash state and a private method frame. The
 * two alternatives
 * are precisely the hash calls in this caller. The receiver holds three
 * fat trait pointers and one thin boxed SHA-256 pointer (56 bytes). The
 * linked Linux compression code also uses X18 as a scratch register. *)
let CANDIDATE_HMAC_STABLE_FRAME_RULE = prove
 (`!H F C P Q.
     (!s s'. H s /\ F s s' ==> H s') /\ C subsumed F /\ ensures arm P Q C
     ==> ensures arm (\s. P s /\ H s) (\s. Q s /\ H s) C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subsumed] THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_MESON_TAC[]);;

let CANDIDATE_HMAC_SUBROUTINE_PADS_ZERO =
  let inst = vsubst [candidate_hmac_hash_offset,`hashpc:num`;
                     candidate_hmac_clear_offset,`helper:num`] in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let local_frame = `MAYCHANGE [SP; X19; X20; X29; X30] ,,
                     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                     MAYCHANGE [memory :> bytes(sp,192)]` in
  let protected = inst
    `aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
     read SP s = sp /\ read X29 s = word_add sp (word 160) /\
     read X19 s = receiver /\ read X20 s = result /\
     read (memory :> bytes64(word_add sp (word 160))) s = fp /\
     read (memory :> bytes64(word_add sp (word 168))) s = lr /\
     read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
     read (memory :> bytes64(word_add sp (word 184))) s = x19` in
  let live extra = mk_abs(`s:armstate`,mk_conj(protected,extra)) in
  let apply th =
    MP_TAC (REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC
      (map (fun ex -> CONJ (fst ex) TRUTH) [CANDIDATE_HMAC_EXEC;CLEAR_BYTES_EXEC])
      "s0" "s1" THEN ASM_REWRITE_TAC[] in
  let local th =
    let frame = rand(concl th) in
    let below = prove(vsubst [frame,`C:armstate->armstate->bool`; local_frame,`large:armstate->armstate->bool`] `(C:armstate->armstate->bool) subsumed large`,
                      REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC) in
    USE_THEN "domain" (fun stable ->
      apply (BETA_RULE (MATCH_MP CANDIDATE_HMAC_STABLE_FRAME_RULE
        (CONJ stable (CONJ below th))))) in
  let hash args =
    USE_THEN "hash" (fun th -> apply (REWRITE_RULE[] (SPECL args th))) in
  prove
   (inst `!pc sp result receiver key data len fp lr x19 x20 hs ns hd nd ms mn H.
     (aligned 16 sp /\ val sp + 192 < 2 EXP 64 /\
      ALLPAIRS nonoverlapping [(sp,192); (result,32); (hs,ns); (hd,nd); (ms,mn)]
        [(word pc,284); (word(pc + helper),24);
         (word(pc + hashpc),272)] /\
      ALLPAIRS nonoverlapping [(sp,192)] [(result,32); (hs,ns); (hd,nd); (ms,mn);
                                             (key,32); (data,val len); (receiver,56)] /\
      ALLPAIRS nonoverlapping [(result,32)] [(hs,ns); (hd,nd); (ms,mn); (receiver,56)]) /\
     (!s s'. H s /\
             (MAYCHANGE [SP; X19; X20; X29; X30] ,,
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(sp,192)]) s s' ==> H s') /\
     (!left right n dst ret.
        ((left = sp /\ right = data /\ n = len /\
          dst = word_add sp (word 128) /\ ret = word(pc + 88)) \/
         (left = word_add sp (word 64) /\ right = word_add sp (word 128) /\
          n = word 32 /\ dst = result /\ ret = word(pc + 116)))
        ==> ensures arm
          (\s. H s /\ read PC s = word(pc + hashpc) /\
               read SP s = sp /\ read X30 s = ret /\ read X8 s = dst /\
               C_ARGUMENTS [receiver;left;word 64;right;n] s)
          (\s. H s /\ read PC s = ret)
          (MAYCHANGE [X18; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(dst,32); memory :> bytes(hs,ns);
                      memory :> bytes(hd,nd); memory :> bytes(ms,mn)]))
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
            H s /\ read SP s = word_add sp (word 192) /\
            C_ARGUMENTS [result;receiver;key;data;len] s /\
            read X29 s = fp /\ read X30 s = lr /\
            read X19 s = x19 /\ read X20 s = x20)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
            read X19 s = x19 /\ read X20 s = x20 /\ read X29 s = fp /\ read X30 s = lr /\
            read (memory :> bytes(sp,64)) s = 0 /\
            read (memory :> bytes(word_add sp (word 64),64)) s = 0 /\
            read (memory :> bytes256(word_add sp (word 128))) s = word 0)
       (MAYCHANGE [SP; X18; X19; X20; X29; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,192); memory :> bytes(result,32);
                   memory :> bytes(hs,ns); memory :> bytes(hd,nd); memory :> bytes(ms,mn)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "domain") (LABEL_TAC "hash"))) THEN
    REWRITE_TAC abi THEN
    ENSURES_SEQUENCE_TAC (inst `pc + hashpc`) (live
     `H s /\ read X30 s = word(pc + 88) /\ read X8 s = word_add sp (word 128) /\
      C_ARGUMENTS [receiver;sp;word 64;data;len] s`) THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`;`result:int64`;`receiver:int64`;`key:int64`;
                    `data:int64`;`len:int64`;`fp:int64`;`lr:int64`;`x19:int64`;`x20:int64`]
             CANDIDATE_HMAC_FIRST_HASH_CALL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; DISCH_THEN local]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 88` (live `(H:armstate->bool) s`) THEN
    CONJ_TAC THENL [hash [`sp:int64`;`data:int64`;`len:int64`;
                          `word_add sp (word 128):int64`;`word(pc + 88):int64`]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC (inst `pc + hashpc`) (live
     `H s /\ read X30 s = word(pc + 116) /\ read X8 s = result /\
      C_ARGUMENTS [receiver;word_add sp (word 64);word 64;word_add sp (word 128);word 32] s`) THEN
    CONJ_TAC THENL [local (SPECL [`pc:num`;`sp:int64`;`result:int64`;`receiver:int64`]
                                CANDIDATE_HMAC_SECOND_HASH_CALL); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 116` (live `(H:armstate->bool) s`) THEN
    CONJ_TAC THENL [hash [`word_add sp (word 64):int64`;`word_add sp (word 128):int64`;
                          `word 32:int64`;`result:int64`;`word(pc + 116):int64`]; ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`;`sp:int64`;`lr:int64`;`fp:int64`;
                  `x19:int64`;`x20:int64`] CANDIDATE_HMAC_POSTHASH_RESTORE_PADS_ZERO) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
                    DISCH_THEN apply]);;
