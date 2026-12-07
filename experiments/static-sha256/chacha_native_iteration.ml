(* One complete 64-byte iteration of the linked ApplyBlocksCtx outer loop.
   From +112 the native inner loop executes all ten double rounds.  At
   +828 the current output block and next counter are materialized, with
   ZF recording whether the next branch leaves the loop. *)
(* Original ChaCha rows resident at the bulk block back edge. *)
let chacha20_bulk_outer_regs = new_definition
 `chacha20_bulk_outer_regs (((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)):(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)) s <=>
    read X9 s = word_zx (a0:int32) /\
    read X10 s = word_zx (a1:int32) /\
    read X11 s = word_zx (a2:int32) /\
    read X24 s = word_zx (a3:int32) /\
    read X15 s = word_zx (b0:int32) /\
    read X16 s = word_zx (b1:int32) /\
    read X28 s = word_zx (b2:int32) /\
    read X25 s = word_zx (b3:int32) /\
    read X17 s = word_zx (c0:int32) /\
    read X2 s = word_zx (c1:int32) /\
    read X26 s = word_zx (c2:int32) /\
    read X23 s = word_zx (c3:int32) /\
    read X4 s = word_zx (d0:int32) /\
    read X6 s = word_zx (d1:int32) /\
    read X27 s = word_zx (d2:int32) /\
    read X22 s = word_zx (d3:int32)`;;

let chacha20_bulk_outer_kept = new_definition
 `chacha20_bulk_outer_kept (((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)):(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)) s <=>
    read X9 s = word_zx (a0:int32) /\
    read X10 s = word_zx (a1:int32) /\
    read X15 s = word_zx (b0:int32) /\
    read X16 s = word_zx (b1:int32) /\
    read X17 s = word_zx (c0:int32)`;;

let chacha20_bulk_cache = new_definition
 `chacha20_bulk_cache sp (((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)):(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)) s <=>
    read (memory :> bytes32(word_add sp (word 60))) s = (a0:int32) /\
    read (memory :> bytes32(word_add sp (word 32))) s = (a1:int32) /\
    read (memory :> bytes32(word_add sp (word 56))) s = (a2:int32) /\
    read (memory :> bytes32(word_add sp (word 52))) s = (a3:int32) /\
    read (memory :> bytes32(word_add sp (word 48))) s = (b0:int32) /\
    read (memory :> bytes32(word_add sp (word 44))) s = (b1:int32) /\
    read (memory :> bytes32(word_add sp (word 40))) s = (b2:int32) /\
    read (memory :> bytes32(word_add sp (word 36))) s = (b3:int32) /\
    read (memory :> bytes32(word_add sp (word 28))) s = (c1:int32) /\
    read (memory :> bytes32(word_add sp (word 24))) s = (c2:int32) /\
    read (memory :> bytes32(word_add sp (word 20))) s = (c3:int32) /\
    read (memory :> bytes32(word_add sp (word 16))) s = (d1:int32) /\
    read (memory :> bytes32(word_add sp (word 12))) s = (d2:int32) /\
    read (memory :> bytes32(word_add sp (word 8))) s = (d3:int32)`;;

let chacha20_advance = new_definition
 `chacha20_advance n ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) =
   ((a0:int32,a1:int32,a2:int32,a3:int32),(b0:int32,b1:int32,b2:int32,b3:int32),
    (c0:int32,c1:int32,c2:int32,c3:int32),(word_add (d0:int32) (word n),d1:int32,d2:int32,d3:int32))`;;

let CANDIDATE_CHACHA20_BULK_OUTPUT_NEXT = prove
 (`!pc sp src dst cursor count original working plaintext.
    aligned 16 sp /\ nonoverlapping (word pc,872) (dst,64)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+612) /\
           read SP s = sp /\ read X20 s = cursor /\
           read (memory :> bytes64(word_add sp (word 64))) s = word_sub dst (word_shl cursor 6) /\
           read (memory :> bytes64(word_add sp (word 72))) s = word_sub src (word_shl cursor 6) /\
           read (memory :> bytes64(word_add sp (word 88))) s = count /\
           chacha20_bulk_outer_kept original s /\ chacha20_bulk_feedforward_ready sp original working s /\ chacha20_words_at src plaintext s)
      (\s. read PC s = word(pc+828) /\ (read ZF s <=> count = word_add cursor (word 1)) /\ read X20 s = word_add cursor (word 1) /\
           chacha20_words_at dst (chacha20_xor plaintext (chacha20_feedforward original working)) s /\
           chacha20_bulk_outer_regs (chacha20_advance 1 original) s)
      (MAYCHANGE [PC;X2;X4;X6;X8;X12;X13;X14;X20;X22;X23;X24;X25;X26;X27;X28] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(dst,64)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[chacha20_bulk_outer_regs;chacha20_bulk_outer_kept;chacha20_advance;SOME_FLAGS;FORALL_PAIR_THM;chacha20_bulk_feedforward_ready;chacha20_counter;chacha20_words_at;chacha20_feedforward;chacha20_xor] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun tm -> MP_TAC(READ_MEMORY_MERGE_CONV 2 tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`read (memory :> bytes128 src) s0`;`read (memory :> bytes128(word_add src (word 16))) s0`;
     `read (memory :> bytes128(word_add src (word 32))) s0`;`read (memory :> bytes128(word_add src (word 48))) s0`] THEN
  SUBGOAL_THEN `word_add (word_sub dst (word_shl cursor 6)) (word_shl cursor 6):int64 = dst /\
                word_add (word_sub src (word_shl cursor 6)) (word_shl cursor 6):int64 = src` STRIP_ASSUME_TAC THENL
   [CONV_TAC WORD_RULE;ALL_TAC] THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_OUTPUT_EXEC (1--54) THEN
  ASM_CASES_TAC `count:int64 = word_add cursor (word 1)` THEN
  MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CHACHA20_ZX32;VAL_WORD_SUB_EQ_0;VAL_EQ;WORD_ADD_SYM;WORD_SUBWORD_XOR] THEN
  CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[WORD_ADD_SYM;WORD_XOR_SYM]);;

(* Expose the individual register equalities without expanding the symbolic
   result of the inner 20-round permutation. *)
let chacha20_bulk_state_fields pred def =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM(ISPEC tm PAIR) in
      let x,y = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand x),expand y))
    else REFL tm in
  let v = mk_var("v",fst(dest_fun_ty(type_of pred))) in
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV[def])) (AP_THM (AP_TERM pred (expand v)) `s:armstate`);;

let CHACHA20_OUTER_REG_FIELDS = chacha20_bulk_state_fields `chacha20_bulk_outer_regs` chacha20_bulk_outer_regs;;
let CHACHA20_OUTER_KEPT_FIELDS = chacha20_bulk_state_fields `chacha20_bulk_outer_kept` chacha20_bulk_outer_kept;;
let CHACHA20_OUTER_CACHE_FIELDS = chacha20_bulk_state_fields `chacha20_bulk_cache sp` chacha20_bulk_cache;;

let CANDIDATE_CHACHA_BULK_NATIVE_EXEC =
  let size,decoded = CANDIDATE_CHACHA_BULK_OUTPUT_EXEC in
  let _,feed = cipher_caller_exec candidate_chacha_apply_mc "candidate_chacha_bulk_feed_mc" 532 80 in
  size,Array.mapi (fun i prior -> match feed.(i) with None -> prior | instruction -> instruction) decoded;;

let CANDIDATE_CHACHA20_BULK_FEED = 
  let v = mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  prove
  (`!pc sp v. aligned 16 sp ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+112) /\
         read SP s = sp /\ chacha20_bulk_outer_regs v s /\ chacha20_bulk_cache sp v s)
    (\s. read PC s = word(pc+612) /\ chacha20_bulk_outer_kept v s /\
         chacha20_bulk_feedforward_ready sp v (chacha20_rounds 10 v) s)
    (MAYCHANGE [PC;X0;X1;X2;X3;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;
                X21;X22;X23;X24;X25;X26;X27;X28;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CHACHA20_OUTER_REG_FIELDS;CHACHA20_OUTER_CACHE_FIELDS;
    CHACHA20_OUTER_KEPT_FIELDS;CHACHA20_BULK_READY_FIELDS;SOME_FLAGS] THEN
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC (1--7) THEN
  MP_TAC(SPECL [`pc:num`;v] CANDIDATE_CHACHA20_BULK_LOOP) THEN
  REWRITE_TAC[SOME_FLAGS;CHACHA20_BULK_REG_FIELDS] THEN
  ARM_BIGSTEP_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC "s8" THEN TRY (ASM_REWRITE_TAC[CHACHA20_ZX32] THEN NO_TAC) THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC (9--28) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CHACHA20_ZX32;WORD_ADD_SYM]);;

let chacha20_bulk_saved = new_definition
 `chacha20_bulk_saved sp core src dst n link s <=>
    read (memory :> bytes64 sp) s = core /\
    read (memory :> bytes64(word_add sp (word 64))) s = dst /\
    read (memory :> bytes64(word_add sp (word 72))) s = src /\
    read (memory :> bytes64(word_add sp (word 80))) s = link /\
    read (memory :> bytes64(word_add sp (word 88))) s = word n`;;

let CANDIDATE_CHACHA20_BULK_ENTER = prove
 (`!pc sp core desc src dst n v link.
    0<n /\ n<2 EXP 64 /\ aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,176)] [(core,64);(desc,24);(word pc,872)] ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word pc /\
          read SP s = word_add sp (word 176) /\ read X0 s = core /\ read X1 s = desc /\ read X30 s = link /\
          read (memory :> bytes64 desc) s = src /\ read (memory :> bytes64(word_add desc (word 8))) s = dst /\
          read (memory :> bytes64(word_add desc (word 16))) s = word n /\ chacha20_words_at core v s)
     (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+112) /\
          read SP s = sp /\ read X20 s = word 0 /\ chacha20_bulk_outer_regs v s /\
          chacha20_bulk_cache sp v s /\ chacha20_bulk_saved sp core src dst n link s)
     (MAYCHANGE [PC;SP;X2;X4;X6;X8;X9;X10;X11;X15;X16;X17;X20;X22;X23;X24;X25;X26;X27;X28] ,,
      MAYCHANGE [memory :> bytes(sp,176)] ,, MAYCHANGE [events])`,
   REWRITE_TAC[FORALL_PAIR_THM;chacha20_bulk_outer_regs;chacha20_words_at;
     chacha20_bulk_cache;chacha20_bulk_saved;ALLPAIRS;ALL] THEN
   REPEAT STRIP_TAC THEN SUBGOAL_THEN `~(val(word n:int64)=0)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_ARITH_TAC;ALL_TAC] THEN
   ARM_SIM_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC (1--28) THEN ASM_REWRITE_TAC[CHACHA20_ZX32]);;

let CANDIDATE_CHACHA20_BULK_LEAVE = prove
 (`!pc sp core ctr link. aligned 16 sp /\ nonoverlapping (sp,176) (word_add core (word 48),4) /\
    nonoverlapping (word pc,872) (word_add core (word 48),4) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s=word(pc+828) /\ read ZF s /\
          read SP s=sp /\ read X4 s=word_zx(ctr:int32) /\
          read (memory :> bytes64 sp) s=core /\ read (memory :> bytes64(word_add sp (word 80))) s=link)
     (\s. read PC s=link /\ read SP s=word_add sp (word 176) /\
          read (memory :> bytes32(word_add core (word 48))) s=ctr)
     (MAYCHANGE [PC;SP;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
      MAYCHANGE [memory :> bytes(word_add core (word 48),4)] ,, MAYCHANGE [events])`,
   REPEAT STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC (1--11) THEN ASM_REWRITE_TAC[CHACHA20_ZX32]);;

let chacha20_bulk_address = new_definition
 `chacha20_bulk_address base i:int64 = word_add base (word(64*i))`;;

let CHACHA20_BULK_ADDRESS_SUB = prove
 (`!base i. word_sub (chacha20_bulk_address base i) (word_shl (word i:int64) 6) = base`,
  REWRITE_TAC[chacha20_bulk_address;WORD_SHL_WORD;ARITH_RULE `2 EXP 6 = 64`] THEN CONV_TAC WORD_RULE);;

let chacha20_bulk_one_frame = new_definition
 `chacha20_bulk_one_frame dest =
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
     MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(dest,64)] ,, MAYCHANGE [events])`;;

let CANDIDATE_CHACHA20_BULK_STEP =
  let v = mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let msg = mk_var("plaintext",type_of v) in
  let output=SPECL [`pc:num`;`sp:int64`;`chacha20_bulk_address src i`;`chacha20_bulk_address dst i`;
    `word i:int64`;`word n:int64`;v;mk_comb(`chacha20_rounds 10`,v);msg] CANDIDATE_CHACHA20_BULK_OUTPUT_NEXT in
  prove
  (`!pc sp core src dst i n v plaintext link.
     i<n /\ n<2 EXP 64 /\ aligned 16 sp /\
     nonoverlapping (chacha20_bulk_address dst i,64) (word pc,872) /\
     nonoverlapping (chacha20_bulk_address dst i,64) (sp,176) ==>
     ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s=word(pc+112) /\
           read SP s=sp /\ read X20 s=word i /\ chacha20_bulk_outer_regs v s /\
           chacha20_bulk_cache sp v s /\ chacha20_bulk_saved sp core src dst n link s /\
           chacha20_words_at (chacha20_bulk_address src i) plaintext s)
      (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s=word(pc+828) /\
           read SP s=sp /\ read X20 s=word(i+1) /\ (read ZF s <=> i+1=n) /\
           chacha20_bulk_outer_regs (chacha20_advance 1 v) s /\ chacha20_bulk_cache sp v s /\
           chacha20_bulk_saved sp core src dst n link s /\
           chacha20_words_at (chacha20_bulk_address dst i) (chacha20_xor plaintext (chacha20_block v)) s)
      (chacha20_bulk_one_frame (chacha20_bulk_address dst i))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_bulk_address;chacha20_bulk_one_frame;SOME_FLAGS;CHACHA20_OUTER_REG_FIELDS;
      CHACHA20_OUTER_CACHE_FIELDS;chacha20_bulk_saved;CHACHA20_MEMORY_WORD_FIELDS;chacha20_block] THEN
    STRIP_TAC THEN SUBGOAL_THEN `(word n:int64 = word(i+1) <=> i+1=n)` ASSUME_TAC THENL
      [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<n /\ n<2 EXP 64 ==> i+1<2 EXP 64`] THEN MESON_TAC[];ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`pc:num`;`sp:int64`;v] CANDIDATE_CHACHA20_BULK_FEED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[CHACHA20_OUTER_REG_FIELDS;CHACHA20_OUTER_CACHE_FIELDS;SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC "s1" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MP_TAC(REWRITE_RULE[CHACHA20_BULK_ADDRESS_SUB] output) THEN REWRITE_TAC[chacha20_bulk_address] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[SOME_FLAGS;CHACHA20_BULK_ADDRESS_SUB;CHACHA20_MEMORY_WORD_FIELDS;CHACHA20_OUTER_REG_FIELDS;GSYM WORD_ADD] THEN
    ARM_BIGSTEP_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC "s2" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_CHACHA20_BULK_BACK = prove
 (`!pc sp core src dst n i v link. i<n ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s=word(pc+828) /\
           ~(read ZF s) /\ read SP s=sp /\ read X20 s=word i /\ chacha20_bulk_outer_regs v s /\
           chacha20_bulk_cache sp v s /\ chacha20_bulk_saved sp core src dst n link s)
      (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s=word(pc+112) /\
           ~(read ZF s) /\ read SP s=sp /\ read X20 s=word i /\ chacha20_bulk_outer_regs v s /\
           chacha20_bulk_cache sp v s /\ chacha20_bulk_saved sp core src dst n link s)
      (MAYCHANGE [PC] ,, MAYCHANGE [events])`,
   REWRITE_TAC[CHACHA20_OUTER_REG_FIELDS;CHACHA20_OUTER_CACHE_FIELDS;chacha20_bulk_saved] THEN
   REPEAT STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_CHACHA_BULK_NATIVE_EXEC [1]);;
