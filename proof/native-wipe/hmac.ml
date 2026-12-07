(* Exact production HMAC bytes, call-site lemmas and post-hash pad cleanup.
 * hmac_entry.ml composes these from function entry through normal return
 * under explicit native hash domain, return and frame contracts.
 * HMAC_CLEANUP_SUFFIX_SAFE remains open. It must cover both wipes and
 * rule out reads of each cleared pad before frame release.
 *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/consttime.ml";;

let hmac_bytes = load_file (Sys.getenv "ZDR_HMAC_BIN");;

(* Select one reviewed link layout from the first BL. The subsequent binding
 * checks all 73 words, including every BL in that same layout. *)
let hmac_call_delta =
  match Bytes.get_int32_le hmac_bytes 84 with
  | 0x9400dec7l -> 0
  | 0x9400e240l -> 3556
  | _ -> failwith "Unrecognized HMAC hash call";;

let hmac_bl original = original + hmac_call_delta / 4;;

let hmac_mc = define_assert_word_list "hmac_mc"
  (term_of_bytes hmac_bytes)
[
  0xd10303ff; (* +0 *)
  0xa90a7bfd; (* +4 *)
  0xa90b4ff4; (* +8 *)
  0x910283fd; (* +12 *)
  0x4f01e6c0; (* +16 *)
  0x4f02e781; (* +20 *)
  0xaa0103f3; (* +24 *)
  0xad400c42; (* +28 *)
  0xaa0003f4; (* +32 *)
  0xd10083a8; (* +36 *)
  0x910003e1; (* +40 *)
  0xaa1303e0; (* +44 *)
  0x52800802; (* +48 *)
  0xad0103e0; (* +52 *)
  0x6e201c44; (* +56 *)
  0x6e201c60; (* +60 *)
  0xad0307e1; (* +64 *)
  0x6e211c42; (* +68 *)
  0x6e211c61; (* +72 *)
  0xad0003e4; (* +76 *)
  0xad0207e2; (* +80 *)
  hmac_bl 0x9400dec7; (* +84 *)
  0x910103e1; (* +88 *)
  0xd10083a3; (* +92 *)
  0xaa1403e8; (* +96 *)
  0xaa1303e0; (* +100 *)
  0x52800802; (* +104 *)
  0x52800404; (* +108 *)
  hmac_bl 0x9400dec0; (* +112 *)
  0x910003e1; (* +116 *)
  0xaa1303e0; (* +120 *)
  0x52800802; (* +124 *)
  hmac_bl 0x9400df5c; (* +128 *)
  0x910103e1; (* +132 *)
  0xaa1303e0; (* +136 *)
  0x52800802; (* +140 *)
  hmac_bl 0x9400df58; (* +144 *)
  0x381e03bf; (* +148 *)
  0x381e13bf; (* +152 *)
  0x381e23bf; (* +156 *)
  0x381e33bf; (* +160 *)
  0x381e43bf; (* +164 *)
  0x381e53bf; (* +168 *)
  0x381e63bf; (* +172 *)
  0x381e73bf; (* +176 *)
  0x381e83bf; (* +180 *)
  0x381e93bf; (* +184 *)
  0x381ea3bf; (* +188 *)
  0x381eb3bf; (* +192 *)
  0x381ec3bf; (* +196 *)
  0x381ed3bf; (* +200 *)
  0x381ee3bf; (* +204 *)
  0x381ef3bf; (* +208 *)
  0x381f03bf; (* +212 *)
  0x381f13bf; (* +216 *)
  0x381f23bf; (* +220 *)
  0x381f33bf; (* +224 *)
  0x381f43bf; (* +228 *)
  0x381f53bf; (* +232 *)
  0x381f63bf; (* +236 *)
  0x381f73bf; (* +240 *)
  0x381f83bf; (* +244 *)
  0x381f93bf; (* +248 *)
  0x381fa3bf; (* +252 *)
  0x381fb3bf; (* +256 *)
  0x381fc3bf; (* +260 *)
  0x381fd3bf; (* +264 *)
  0x381fe3bf; (* +268 *)
  0x381ff3bf; (* +272 *)
  0xa94b4ff4; (* +276 *)
  0xa94a7bfd; (* +280 *)
  0x910303ff; (* +284 *)
  0xd65f03c0 (* +288 *)
];;

let HMAC_EXEC = ARM_MK_EXEC_RULE hmac_mc;;

let hmac_hash_offset = mk_small_numeral (228208 + hmac_call_delta);;

(* First native hash entry. The theorem deliberately leaves the hash's
 * functional result and the receiver domain to the native contract. *)
let HMAC_FIRST_HASH_CALL = prove
 (vsubst [hmac_hash_offset,`hashpc:num`]
  `!pc sp result receiver key data len fp lr x19 x20.
     aligned 16 sp /\ nonoverlapping (word pc,292) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hmac_mc /\ read PC s = word pc /\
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
  ARM_SIM_TAC HMAC_EXEC (1--22) THEN CONV_TAC WORD_RULE);;

let HMAC_SECOND_HASH_CALL = prove
 (vsubst [hmac_hash_offset,`hashpc:num`]
  `!pc sp result receiver.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) hmac_mc /\
            read PC s = word(pc + 88) /\ read SP s = sp /\
            read X29 s = word_add sp (word 160) /\
            read X19 s = receiver /\ read X20 s = result)
       (\s. read PC s = word(pc + hashpc) /\ read X30 s = word(pc + 116) /\
            C_ARGUMENTS [receiver;word_add sp (word 64);word 64;
                         word_add sp (word 128);word 32] s /\ read X8 s = result)
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X8; X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC HMAC_EXEC (1--7) THEN CONV_TAC WORD_RULE);;

(* The second hash returns at +116. Its ABI contract must preserve SP and
 * X19. Each lemma below executes the three argument instructions and the BL,
 * stopping on entry to the adapter with the actual link register. *)
let hmac_wipe_adapter_offset = mk_small_numeral (228848 + hmac_call_delta);;

let HMAC_WIPE_CALL_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC HMAC_EXEC (1--4) THEN CONV_TAC WORD_RULE;;

let HMAC_INNER_WIPE_CALL = prove
 (vsubst [hmac_wipe_adapter_offset,`adapter:num`]
  `!pc sp receiver.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) hmac_mc /\
            read PC s = word(pc + 116) /\ read SP s = sp /\
            read X19 s = receiver)
       (\s. read PC s = word(pc + adapter) /\
            read X30 s = word(pc + 132) /\
            C_ARGUMENTS [receiver; sp; word 64] s)
       (MAYCHANGE [PC; X0; X1; X2; X30] ,, MAYCHANGE [events])`,
  HMAC_WIPE_CALL_TAC);;

let HMAC_OUTER_WIPE_CALL = prove
 (vsubst [hmac_wipe_adapter_offset,`adapter:num`]
  `!pc sp receiver.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) hmac_mc /\
            read PC s = word(pc + 132) /\ read SP s = sp /\
            read X19 s = receiver)
       (\s. read PC s = word(pc + adapter) /\
            read X30 s = word(pc + 148) /\
            C_ARGUMENTS [receiver; word_add sp (word 64); word 64] s)
       (MAYCHANGE [PC; X0; X1; X2; X30] ,, MAYCHANGE [events])`,
  HMAC_WIPE_CALL_TAC);;

(* After the second hash there are no further hash-domain premises. From
 * the second wipe return to RET, track *intermediate* loads/stores as well
 * as the eventual return PC. Neither permitted range includes a pad. *)
let HMAC_EPILOGUE_ACCESSES = prove
 (`!pc sp returnaddress e.
     aligned 16 sp /\ nonoverlapping (word pc,292) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hmac_mc /\
            read PC s = word(pc + 148) /\ read SP s = sp /\
            read X29 s = word_add sp (word 160) /\
            read (memory :> bytes64(word_add sp (word 168))) s = returnaddress /\
            read events s = e)
       (\s. read PC s = returnaddress /\
            read SP s = word_add sp (word 192) /\
            exists e2. read events s = APPEND e2 e /\
                memaccess_inbounds e2 [word_add sp (word 160),32]
                                      [word_add sp (word 128),32])
       (MAYCHANGE [PC; SP; X19; X20; X29; X30] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 128),32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ARM_SIM_TAC HMAC_EXEC (1--36) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Carry the real call-site setup through the adapter's zeroing theorem. *)
let hmac_wipe_call_zero outer =
  let num = mk_small_numeral in
  let helper = num (225704 + hmac_call_delta)
  and entry = num (if outer then 132 else 116)
  and resume = num (if outer then 148 else 132)
  and pad = if outer then `word_add (sp:int64) (word 64)` else `sp:int64` in
  let inst = vsubst [helper,`helper:num`;entry,`entry:num`;resume,`resume:num`;
                     hmac_wipe_adapter_offset,`adapter:num`;pad,`z:int64`] in
  prove
   (list_mk_forall ([`pc:num`;`sp:int64`;`receiver:int64`],inst `
       val z + 64 < 2 EXP 64 /\
       nonoverlapping (word(pc + helper),24) (z,64) /\
       nonoverlapping (word(pc + adapter),12) (z,64)
       ==> ensures arm
         (\s. aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
              read PC s = word(pc + entry) /\
              aligned_bytes_loaded s (word(pc + adapter)) noise_wipe_mc /\
              aligned_bytes_loaded s (word pc) hmac_mc /\
              read SP s = sp /\ read X19 s = receiver)
         (\s. read PC s = word(pc + resume) /\
              read X0 s = word_add z (word 64) /\ read X1 s = word 0 /\
              read (memory :> bytes(z,64)) s = 0)
         (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(z,64)])`),
    MAP_EVERY X_GEN_TAC [`pc:num`;`sp:int64`;`receiver:int64`] THEN STRIP_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
                MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
    ENSURES_SEQUENCE_TAC (inst `pc + adapter`)
      (inst `\s. aligned_bytes_loaded s (word(pc + adapter)) noise_wipe_mc /\
                 read X30 s = word(pc + resume) /\ C_ARGUMENTS [receiver;z;word 64] s`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[C_ARGUMENTS] THEN REWRITE_TAC(!simulation_precanon_thms) THEN
      ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY (fun s ->
        ARM_VERBOSE_SUBSTEP_TAC HMAC_EXEC
          [CONJ (fst CLEAR_BYTES_EXEC) TRUTH; CONJ (fst NOISE_WIPE_EXEC) TRUTH] s THEN
        DISCARD_OLDSTATE_TAC s) ["s1";"s2";"s3";"s4"] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
      EXISTS_TAC (inst `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE [memory :> bytes(z,64)]`) THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
                  MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
      CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`receiver:int64`;pad;`64`;inst `pc + helper`;inst `word(pc + resume):int64`]
                   NOISE_WIPE_SUBROUTINE_CORRECT) THEN
      REWRITE_TAC[GSYM ADD_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
      RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;

let HMAC_INNER_WIPE_ZERO = hmac_wipe_call_zero false;;
let HMAC_OUTER_WIPE_ZERO = hmac_wipe_call_zero true;;

(* From the second hash return, keep the first pad's value across the second
 * wipe and carry both across the digest stores and register restoration. *)
let HMAC_POSTHASH_RESTORE_PADS_ZERO =
  let inst = vsubst [mk_small_numeral (225704 + hmac_call_delta),`helper:num`;
                     hmac_wipe_adapter_offset,`adapter:num`] in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let apply th =
    MP_TAC (REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC
      (map (fun ex -> CONJ (fst ex) TRUTH) [HMAC_EXEC;CLEAR_BYTES_EXEC;NOISE_WIPE_EXEC])
      "s0" "s1" THEN ASM_REWRITE_TAC[] in
  prove
   (inst `!pc sp receiver lr fp x19 x20.
     aligned 16 sp /\ val sp + 192 < 2 EXP 64 /\
     nonoverlapping (word pc,292) (sp,192) /\
     nonoverlapping (word(pc + helper),24) (sp,192) /\
     nonoverlapping (word(pc + adapter),12) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hmac_mc /\
            read PC s = word(pc + 116) /\
            aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
            aligned_bytes_loaded s (word(pc + adapter)) noise_wipe_mc /\
            read SP s = sp /\ read X19 s = receiver /\
            read X29 s = word_add sp (word 160) /\
            read (memory :> bytes64(word_add sp (word 168))) s = lr /\
            read (memory :> bytes64(word_add sp (word 160))) s = fp /\
            read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
            read (memory :> bytes64(word_add sp (word 184))) s = x19)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
            read (memory :> bytes(sp,64)) s = 0 /\
            read (memory :> bytes(word_add sp (word 64),64)) s = 0 /\
            read X19 s = x19 /\ read X20 s = x20 /\ read X29 s = fp /\ read X30 s = lr)
       (MAYCHANGE [SP; X19; X20; X29; X30] ,,
        MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,160)])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC abi THEN
    ENSURES_SEQUENCE_TAC `pc + 132` (inst
     `\s. aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
          aligned_bytes_loaded s (word(pc + adapter)) noise_wipe_mc /\
          read SP s = sp /\ read X19 s = receiver /\
          read X29 s = word_add sp (word 160) /\
          read (memory :> bytes64(word_add sp (word 168))) s = lr /\
          read (memory :> bytes64(word_add sp (word 160))) s = fp /\
          read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
          read (memory :> bytes64(word_add sp (word 184))) s = x19 /\
          read (memory :> bytes(sp,64)) s = 0`) THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`;`receiver:int64`] HMAC_INNER_WIPE_ZERO) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC);
                       DISCH_THEN apply]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 148`
     `\s. read SP s = sp /\ read X29 s = word_add sp (word 160) /\
          read (memory :> bytes64(word_add sp (word 168))) s = lr /\
          read (memory :> bytes64(word_add sp (word 160))) s = fp /\
          read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
          read (memory :> bytes64(word_add sp (word 184))) s = x19 /\
          read (memory :> bytes(sp,64)) s = 0 /\
          read (memory :> bytes(word_add sp (word 64),64)) s = 0` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`;`receiver:int64`] HMAC_OUTER_WIPE_ZERO) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
        REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
        DISCH_THEN apply];
      REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC HMAC_EXEC (1--36) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* Forget the restored values for clients that only require pad erasure. The
 * stronger theorem is instantiated with the actual saved words at +116. *)
let HMAC_POSTHASH_PADS_ZERO =
  let inst = vsubst [mk_small_numeral (225704 + hmac_call_delta),`helper:num`;
                     hmac_wipe_adapter_offset,`adapter:num`] in
  prove
   (inst `!pc sp receiver lr.
     aligned 16 sp /\ val sp + 192 < 2 EXP 64 /\
     nonoverlapping (word pc,292) (sp,192) /\
     nonoverlapping (word(pc + helper),24) (sp,192) /\
     nonoverlapping (word(pc + adapter),12) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hmac_mc /\
            read PC s = word(pc + 116) /\
            aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
            aligned_bytes_loaded s (word(pc + adapter)) noise_wipe_mc /\
            read SP s = sp /\ read X19 s = receiver /\
            read X29 s = word_add sp (word 160) /\
            read (memory :> bytes64(word_add sp (word 168))) s = lr)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
            read (memory :> bytes(sp,64)) s = 0 /\
            read (memory :> bytes(word_add sp (word 64),64)) s = 0)
       (MAYCHANGE [SP; X19; X20; X29; X30] ,,
        MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,160)])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
    X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`pc:num`;`sp:int64`;`receiver:int64`;`lr:int64`;
      `read (memory :> bytes64(word_add sp (word 160))) s0`;
      `read (memory :> bytes64(word_add sp (word 184))) s0`;
      `read (memory :> bytes64(word_add sp (word 176))) s0`]
      HMAC_POSTHASH_RESTORE_PADS_ZERO) THEN
    ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    SIMP_TAC[]);;
