(* Exact direct-call adapter in the experimental SHA-256 ELF.
   Load the ELF-bound CANDIDATE_SHA256_RESET_SUBROUTINE first. *)

let candidate_hash_mc = define_assert_word_list "candidate_hash_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_HASH_BIN")))
 [
  0xd10183ff; 0xa9027bfd; 0xa9035ff8; 0xa90457f6;
  0xa9054ff4; 0x910083fd; 0xf9401017; 0xaa0403f3;
  0xaa0303f4; 0xaa0203f5; 0xaa0103f6; 0xaa0803f8;
  0xaa1703e0; 0x9400cee7; 0xaa1703e0; 0xaa1603e1;
  0xaa1503e2; 0x9400ceac; 0xaa1703e0; 0xaa1403e1;
  0xaa1303e2; 0x9400cea8; 0x6f00e400; 0x910003e1;
  0xaa1703e0; 0x52800402; 0xad0003e0; 0x9400cee2;
  0xad4007e0; 0xad000700; 0x390003ff; 0x390007ff;
  0x39000bff; 0x39000fff; 0x390013ff; 0x390017ff;
  0x39001bff; 0x39001fff; 0x390023ff; 0x390027ff;
  0x39002bff; 0x39002fff; 0x390033ff; 0x390037ff;
  0x39003bff; 0x39003fff; 0x390043ff; 0x390047ff;
  0x39004bff; 0x39004fff; 0x390053ff; 0x390057ff;
  0x39005bff; 0x39005fff; 0x390063ff; 0x390067ff;
  0x39006bff; 0x39006fff; 0x390073ff; 0x390077ff;
  0x39007bff; 0x39007fff; 0xa9454ff4; 0xa94457f6;
  0xa9435ff8; 0xa9427bfd; 0x910183ff; 0xd65f03c0];;
let CANDIDATE_HASH_EXEC = ARM_MK_EXEC_RULE candidate_hash_mc;;

let CANDIDATE_HASH_RESET_CALL = prove
 (`!pc sp receiver obj out left nl right nr fp lr x24 x23 x22 x21 x20 x19.
     aligned 16 sp /\ nonoverlapping (sp,96) (word pc,272) /\
     nonoverlapping (sp,96) (receiver,40)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hash_mc /\
          read PC s = word pc /\
          read SP s = word_add sp (word 96) /\
          read X8 s = out /\
          C_ARGUMENTS [receiver;left;nl;right;nr] s /\
          read (memory :> bytes64(word_add receiver (word 32))) s = obj /\
          read X29 s = fp /\
          read X30 s = lr /\
          read X24 s = x24 /\
          read X23 s = x23 /\
          read X22 s = x22 /\
          read X21 s = x21 /\
          read X20 s = x20 /\
          read X19 s = x19)
       (\s. read PC s = word(pc + 211920) /\
          read SP s = sp /\
          read X30 s = word(pc + 56) /\
          read X0 s = obj /\
          read X23 s = obj /\
          read X24 s = out /\
          read X22 s = left /\
          read X21 s = nl /\
          read X20 s = right /\
          read X19 s = nr /\
          read (memory :> bytes64(word_add sp (word 32))) s = fp /\
          read (memory :> bytes64(word_add sp (word 40))) s = lr /\
          read (memory :> bytes64(word_add sp (word 48))) s = x24 /\
          read (memory :> bytes64(word_add sp (word 56))) s = x23 /\
          read (memory :> bytes64(word_add sp (word 64))) s = x22 /\
          read (memory :> bytes64(word_add sp (word 72))) s = x21 /\
          read (memory :> bytes64(word_add sp (word 80))) s = x20 /\
          read (memory :> bytes64(word_add sp (word 88))) s = x19)
       (MAYCHANGE [PC; SP; X0; X19; X20; X21; X22; X23; X24; X29; X30] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 32),64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
  ARM_SIM_TAC CANDIDATE_HASH_EXEC (1--14) THEN CONV_TAC WORD_RULE);;

let CANDIDATE_HASH_LEFT_CALL = prove
 (`!pc obj src n. ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hash_mc /\
          read PC s = word(pc + 56) /\
          read X23 s = obj /\
          read X22 s = src /\
          read X21 s = n)
       (\s. read PC s = word(pc + 211700) /\
          C_ARGUMENTS [obj;src;n] s /\
          read X30 s = word(pc + 72))
       (MAYCHANGE [PC; X0; X1; X2; X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC CANDIDATE_HASH_EXEC (1--4) THEN CONV_TAC WORD_RULE);;

let CANDIDATE_HASH_RIGHT_CALL = prove
 (`!pc obj src n. ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hash_mc /\
          read PC s = word(pc + 72) /\
          read X23 s = obj /\
          read X20 s = src /\
          read X19 s = n)
       (\s. read PC s = word(pc + 211700) /\
          C_ARGUMENTS [obj;src;n] s /\
          read X30 s = word(pc + 88))
       (MAYCHANGE [PC; X0; X1; X2; X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC CANDIDATE_HASH_EXEC (1--4) THEN CONV_TAC WORD_RULE);;

let CANDIDATE_HASH_RESULT_CALL = prove
 (`!pc sp obj. aligned 16 sp /\ nonoverlapping (sp,32) (word pc,272)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hash_mc /\
          read PC s = word(pc + 88) /\
          read SP s = sp /\
          read X23 s = obj)
       (\s. read PC s = word(pc + 211956) /\
          C_ARGUMENTS [obj;sp;word 32] s /\
          read X30 s = word(pc + 112) /\
          read (memory :> bytes128 sp) s = word 0 /\
          read (memory :> bytes128(word_add sp (word 16))) s = word 0)
       (MAYCHANGE [PC; X0; X1; X2; X30] ,, MAYCHANGE [Q0] ,,
        MAYCHANGE [memory :> bytes(sp,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
  ARM_SIM_TAC CANDIDATE_HASH_EXEC (1--6) THEN CONV_TAC WORD_RULE);;

let CANDIDATE_HASH_RETURN = prove
 (`!pc sp out lo hi fp lr x24 x23 x22 x21 x20 x19.
     aligned 16 sp /\ nonoverlapping (sp,96) (word pc,272) /\
     nonoverlapping (out,32) (word pc,272) /\ nonoverlapping (out,32) (sp,96)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hash_mc /\
          read PC s = word(pc + 112) /\
          read SP s = sp /\
          read X24 s = out /\
          read (memory :> bytes128 sp) s = lo /\
          read (memory :> bytes128(word_add sp (word 16))) s = hi /\
          read (memory :> bytes64(word_add sp (word 32))) s = fp /\
          read (memory :> bytes64(word_add sp (word 40))) s = lr /\
          read (memory :> bytes64(word_add sp (word 48))) s = x24 /\
          read (memory :> bytes64(word_add sp (word 56))) s = x23 /\
          read (memory :> bytes64(word_add sp (word 64))) s = x22 /\
          read (memory :> bytes64(word_add sp (word 72))) s = x21 /\
          read (memory :> bytes64(word_add sp (word 80))) s = x20 /\
          read (memory :> bytes64(word_add sp (word 88))) s = x19)
       (\s. read PC s = lr /\
          read SP s = word_add sp (word 96) /\
          read X29 s = fp /\
          read X30 s = lr /\
          read X24 s = x24 /\
          read X23 s = x23 /\
          read X22 s = x22 /\
          read X21 s = x21 /\
          read X20 s = x20 /\
          read X19 s = x19 /\
          read (memory :> bytes128 out) s = lo /\
          read (memory :> bytes128(word_add out (word 16))) s = hi /\
          read (memory :> bytes128 sp) s = word 0 /\
          read (memory :> bytes128(word_add sp (word 16))) s = word 0)
       (MAYCHANGE [PC; SP; X19; X20; X21; X22; X23; X24; X29; X30] ,,
        MAYCHANGE [Q0; Q1] ,, MAYCHANGE [memory :> bytes(sp,32); memory :> bytes(out,32)] ,,
        MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_HASH_EXEC (1--40) THEN
  REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* Transfer the actual initialized cursor byte out of the reset theorem. *)
let CANDIDATE_RESET_CURSOR =
  let reset = SPEC_ALL CANDIDATE_SHA256_RESET_SUBROUTINE in
  let guard,goal = dest_imp(concl reset) in
  let step,pre,post,frame = match snd(strip_comb goal) with
    [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let cursor_post = `\s:armstate. read PC s = lr /\
    read (memory :> bytes8(word_add obj (word 104))) s = word 0` in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(fst(strip_comb goal),[step;pre;cursor_post;frame])),
    DISCH_TAC THEN ENSURES_POSTCONDITION_TAC post THEN BETA_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `word 0:int128` &&
           free_in `89` (concl th) then
          STRIP_ASSUME_TAC(CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)
           (REWRITE_RULE[READ_MEMORY_BYTESIZED_UNSPLIT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th))
        else failwith "expected final reset store") THEN
      ASM_REWRITE_TAC[VAL_WORD_0; ARITH];
      ASM_MESON_TAC[reset]]));;

(* Each returned 128-bit digest half was unconstrained on return from SHA.
   Instantiating both with the actual scratch contents keeps the erasure fact. *)
let CANDIDATE_HASH_RETURN_ZERO =
  let detailed = SPEC_ALL CANDIDATE_HASH_RETURN in
  let guard,goal = dest_imp(concl detailed) in
  let step,pre,post,frame = match snd(strip_comb goal) with
    [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let forget_digest p =
    let s,b = dest_abs p in mk_abs(s,list_mk_conj
      (filter (fun w -> not (vfree_in `lo:int128` w || vfree_in `hi:int128` w)) (conjuncts b))) in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(fst(strip_comb goal),
      [step;forget_digest pre;forget_digest post;frame])),
    DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN
    STRIP_TAC THEN MP_TAC(INST
      [`read (memory :> bytes128 sp) s0`,`lo:int128`;
       `read (memory :> bytes128(word_add sp (word 16))) s0`,`hi:int128`] detailed) THEN
    ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    SIMP_TAC[]));;

let CANDIDATE_DOMAIN_FRAME_RULE = prove
 (`!D F C P Q. (!s s'. D s /\ F s s' ==> D s') /\ C subsumed F /\ ensures arm P Q C
    ==> ensures arm (\s. P s /\ D s) (\s. Q s /\ D s) C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subsumed] THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_MESON_TAC[]);;

let CANDIDATE_INPUT_CURSOR_BOUND = prove
 (`!n:int64. val(word(val n MOD 64):byte) < 64`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MP_TAC(SPEC `val(n:int64)` (ARITH_RULE `!x. x MOD 64 < 64`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x < 64 ==> x < 256`]);;

(* The persistent domain D may bind the input/result code and their read-only
   data. The reset is replayed directly from its instruction and IV bindings.
   The first 64-byte input leaves the cursor zero for the second. Each input
   may write the 105-byte object and the declared private method
   stack. The result may also write exactly the 32-byte adapter scratch. *)
let CANDIDATE_HASH_SUBROUTINE_RESTORES =
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let entire = `MAYCHANGE [SP; X18; X19; X20; X21; X22; X23; X24; X29; X30] ,,
       MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,96); memory :> bytes(out,32); memory :> bytes(obj,105); memory :> bytes(ms,mn)]` in
  let apply th =
    MP_TAC(REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC
      (map (fun ex -> CONJ (fst ex) TRUTH) [CANDIDATE_HASH_EXEC;SHA256_RESET_EXEC])
      "s0" "s1" THEN ASM_REWRITE_TAC[CANDIDATE_INPUT_CURSOR_BOUND;
        WORD_REDUCE_CONV `word(val(word 64:int64) MOD 64):byte`] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV in
  let carry th =
    let c = rand(concl th) in
    let below = prove(vsubst [c,`C:armstate->armstate->bool`;entire,`large:armstate->armstate->bool`]
      `(C:armstate->armstate->bool) subsumed large`, REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC) in
    USE_THEN "stable" (fun stable -> apply(BETA_RULE(MATCH_MP CANDIDATE_DOMAIN_FRAME_RULE
      (CONJ stable (CONJ below th))))) in
  let protected = `D s /\
          read SP s = sp /\
          read X23 s = obj /\
          read X24 s = out /\
          read X22 s = left /\
          read X21 s = nl /\
          read X20 s = right /\
          read X19 s = nr /\
          read (memory :> bytes64(word_add sp (word 32))) s = fp /\
          read (memory :> bytes64(word_add sp (word 40))) s = lr /\
          read (memory :> bytes64(word_add sp (word 48))) s = x24 /\
          read (memory :> bytes64(word_add sp (word 56))) s = x23 /\
          read (memory :> bytes64(word_add sp (word 64))) s = x22 /\
          read (memory :> bytes64(word_add sp (word 72))) s = x21 /\
          read (memory :> bytes64(word_add sp (word 80))) s = x20 /\
          read (memory :> bytes64(word_add sp (word 88))) s = x19` in
  let mid extra = mk_abs(`s:armstate`,mk_conj(protected,extra)) in
  let guard th =
    MP_TAC th THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
      DISCH_THEN carry] in
  prove
   (`!pc sp receiver obj out left nl right nr fp lr x24 x23 x22 x21 x20 x19 ms mn D.
    (pc = 0xb0ec5c /\ aligned 16 sp /\ nl = word 64 /\
     ALLPAIRS nonoverlapping [(sp,96);(out,32);(obj,105);(ms,mn)] [(word pc,272)] /\
     ALLPAIRS nonoverlapping [(sp,96)]
       [(receiver,40);(out,32);(obj,105);(ms,mn);(word(pc + 211920),36);(word 0x202d18,16);(word 0x202d28,16)] /\
     nonoverlapping (obj,105) (word(pc + 211920),36)) /\
    (!s s'. D s /\ (MAYCHANGE [SP; X18; X19; X20; X21; X22; X23; X24; X29; X30] ,,
       MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,96); memory :> bytes(out,32); memory :> bytes(obj,105); memory :> bytes(ms,mn)]) s s' ==> D s') /\
    (!src n ret.
       ((src = left /\ n = nl /\ ret = word(pc + 72)) \/
        (src = right /\ n = nr /\ ret = word(pc + 88))) ==>
       ensures arm
       (\s. D s /\
          read PC s = word(pc + 211700) /\
          read SP s = sp /\
          read X30 s = ret /\
          C_ARGUMENTS [obj;src;n] s /\
          read (memory :> bytes8(word_add obj (word 104))) s = word 0)
       (\s. read PC s = ret /\
          read (memory :> bytes8(word_add obj (word 104))) s = word(val n MOD 64))
       (MAYCHANGE [X18; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,105); memory :> bytes(ms,mn)])) /\
    ensures arm
       (\s. D s /\
          read PC s = word(pc + 211956) /\
          read SP s = sp /\
          read X30 s = word(pc + 112) /\
          C_ARGUMENTS [obj;sp;word 32] s /\
          val(read (memory :> bytes8(word_add obj (word 104))) s) < 64)
       (\s. read PC s = word(pc + 112))
       (MAYCHANGE [X18; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,105); memory :> bytes(ms,mn); memory :> bytes(sp,32)])
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hash_mc /\
          read PC s = word pc /\
          D s /\
          read SP s = word_add sp (word 96) /\
          read X8 s = out /\
          C_ARGUMENTS [receiver;left;nl;right;nr] s /\
          read (memory :> bytes64(word_add receiver (word 32))) s = obj /\
          aligned_bytes_loaded s (word(pc + 211920)) sha256_reset_mc /\
          read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
          read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
          read X29 s = fp /\
          read X30 s = lr /\
          read X24 s = x24 /\
          read X23 s = x23 /\
          read X22 s = x22 /\
          read X21 s = x21 /\
          read X20 s = x20 /\
          read X19 s = x19)
       (\s. read PC s = lr /\
          D s /\
          read SP s = word_add sp (word 96) /\
          read X29 s = fp /\
          read X30 s = lr /\
          read X24 s = x24 /\
          read X23 s = x23 /\
          read X22 s = x22 /\
          read X21 s = x21 /\
          read X20 s = x20 /\
          read X19 s = x19 /\
          read (memory :> bytes128 sp) s = word 0 /\
          read (memory :> bytes128(word_add sp (word 16))) s = word 0)
       (MAYCHANGE [SP; X18; X19; X20; X21; X22; X23; X24; X29; X30] ,,
       MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,96); memory :> bytes(out,32); memory :> bytes(obj,105); memory :> bytes(ms,mn)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "stable")
        (CONJUNCTS_THEN2 (LABEL_TAC "input") (LABEL_TAC "result")))) THEN
    REWRITE_TAC abi THEN
    ENSURES_SEQUENCE_TAC `pc + 211920` (mid `aligned_bytes_loaded s (word(pc + 211920)) sha256_reset_mc /\
          read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
          read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
          read X0 s = obj /\
          read X30 s = word(pc + 56)`) THEN
    CONJ_TAC THENL
     [guard (SPEC_ALL CANDIDATE_HASH_RESET_CALL); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 56` (mid `read (memory :> bytes8(word_add obj (word 104))) s = word 0`) THEN
    CONJ_TAC THENL
     [(let reset = INST [`pc + 211920`,`pc:num`;`word(pc + 56):int64`,`lr:int64`]
        (SPEC_ALL CANDIDATE_RESET_CURSOR) in
      MP_TAC reset THEN ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]; DISCH_THEN carry]); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 211700` (mid `read (memory :> bytes8(word_add obj (word 104))) s = word 0 /\
          C_ARGUMENTS [obj;left;nl] s /\
          read X30 s = word(pc + 72)`) THEN
    CONJ_TAC THENL
     [carry (SPECL [`pc:num`;`obj:int64`;`left:int64`;`nl:int64`] CANDIDATE_HASH_LEFT_CALL); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 72` (mid `read (memory :> bytes8(word_add obj (word 104))) s = word 0`) THEN
    CONJ_TAC THENL
     [USE_THEN "input" (carry o REWRITE_RULE[] o SPECL [`left:int64`;`nl:int64`;`word(pc + 72):int64`]); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 211700` (mid `read (memory :> bytes8(word_add obj (word 104))) s = word 0 /\
          C_ARGUMENTS [obj;right;nr] s /\
          read X30 s = word(pc + 88)`) THEN
    CONJ_TAC THENL
     [carry (SPECL [`pc:num`;`obj:int64`;`right:int64`;`nr:int64`] CANDIDATE_HASH_RIGHT_CALL); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 88` (mid `val(read (memory :> bytes8(word_add obj (word 104))) s) < 64`) THEN
    CONJ_TAC THENL
     [USE_THEN "input" (carry o REWRITE_RULE[] o SPECL [`right:int64`;`nr:int64`;`word(pc + 88):int64`]); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 211956` (mid `val(read (memory :> bytes8(word_add obj (word 104))) s) < 64 /\
          C_ARGUMENTS [obj;sp;word 32] s /\
          read X30 s = word(pc + 112)`) THEN
    CONJ_TAC THENL
     [guard (SPEC_ALL CANDIDATE_HASH_RESULT_CALL); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 112` (mid `T`) THEN
    CONJ_TAC THENL
     [USE_THEN "result" carry; ALL_TAC] THEN
    guard (SPEC_ALL CANDIDATE_HASH_RETURN_ZERO));;

(* Scrub the restored callee-saved registers and SP from the modification
   relation. X18 is caller-saved in this Linux image's compression routine. *)
let CANDIDATE_HASH_SUBROUTINE =
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let preserved = ["fp",`X29`;"x24",`X24`;"x23",`X23`;"x22",`X22`;
                   "x21",`X21`;"x20",`X20`;"x19",`X19`] in
  let forget_saved p =
    let s,b = dest_abs p in
    let observations = map (fun (_,r) -> list_mk_icomb "read" [r;s]) preserved in
    let keep t = not(is_eq t && mem (lhs t) observations) in
    mk_abs(s,list_mk_conj (filter keep (conjuncts b))) in
  let broad = SPEC_ALL CANDIDATE_HASH_SUBROUTINE_RESTORES in
  let guard,goal = dest_imp(concl broad) in
  let step,pre,post,frame = match snd(strip_comb goal) with
    [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let narrow = `MAYCHANGE [X18; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,96); memory :> bytes(out,32);
                   memory :> bytes(obj,105); memory :> bytes(ms,mn)]` in
  let body = mk_imp(guard,list_mk_comb(fst(strip_comb goal),
      [step;forget_saved pre;forget_saved post;narrow])) in
  let vars = fst (strip_forall(concl CANDIDATE_HASH_SUBROUTINE_RESTORES)) in
  GENL (filter (fun v -> vfree_in v body) vars) (prove(body,
    DISCH_TAC THEN REWRITE_TAC abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,r) -> ENSURES_PRESERVED_TAC name r) preserved THEN
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN
    BETA_TAC THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN
    CONJ_TAC THENL [REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC; ACCEPT_TAC (MP broad (ASSUME guard))]));;
