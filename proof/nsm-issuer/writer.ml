(* The serde CBOR Vec writer's capacity check, allocator handoff, bounded
   native copy and Result return. *)
let nsm_write_all_mc = define_word_list "nsm_write_all_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_NSM_WRITE_ALL_BIN")));;
let NSM_WRITE_ALL_EXEC = ARM_MK_EXEC_RULE nsm_write_all_mc;;

let nsm_append_step i =
  let state = "s" ^ string_of_int i in
  ARM_VERBOSE_SUBSTEP_TAC NSM_WRITE_ALL_EXEC [CONJ (fst CANDIDATE_MEMCPY_EXEC) TRUTH] state THEN
  DISCARD_OLDSTATE_TAC state THEN CLARIFY_TAC;;

let NSM_APPEND_BYTES = prove
 (`!b k n s. read (memory :> bytes(b,k+n)) s = read (memory :> bytes(b,k)) s +
                2 EXP (8*k) * read (memory :> bytes(word_add b (word k),n)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE]);;

let nsm_writer_abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS;MODIFIABLE_SIMD_REGS;
                      MODIFIABLE_GPRS;MODIFIABLE_UPPER_SIMD_REGS];;

(* Writing the empty slice performs no allocation and preserves every prefix byte. *)
let CANDIDATE_CBOR_WRITE_EMPTY = prove
 (`!pc sp vec buf out used cap prefix lr.
    aligned 16 sp /\ used<=cap /\ cap<2 EXP 63 /\
    nonoverlapping (sp,64) (out,8) /\ nonoverlapping (vec,24) (out,8) /\ nonoverlapping (sp,64) (vec,24) /\
    ALLPAIRS nonoverlapping [(sp,64);(out,8);(vec,24)] [(word pc,148);(buf,used)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_write_all_mc /\ read PC s = word pc /\ read SP s = word_add sp (word 64) /\
         read X0 s = vec /\ read X2 s = word 0 /\ read X8 s = out /\ read X30 s = lr /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\ read (memory :> bytes(buf,used)) s = prefix)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 64) /\ read (memory :> bytes64 vec) s = word cap /\
         read (memory :> bytes64(word_add vec (word 8))) s = buf /\ read (memory :> bytes64(word_add vec (word 16))) s = word used /\
         read (memory :> bytes(buf,used)) s = prefix /\ read (memory :> bytes64 out) s = word_not(word 0))
    (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,64);memory :> bytes(out,8);memory :> bytes(word_add vec (word 16),8)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `used<2 EXP 64 /\ cap<2 EXP 64` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word used:int64)=used /\ val(word cap:int64)=cap` STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word cap) (word used):int64)=cap-used` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(cap-used<=0 /\ ~(val(word_sub (word 0) (word_sub (word cap) (word used)):int64)=0))` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_SIM_TAC NSM_WRITE_ALL_EXEC (1--23) THEN CONV_TAC WORD_REDUCE_CONV);;

let CANDIDATE_CBOR_WRITE_IN_CAPACITY =
  prove
  (`!pc sp vec buf out src n used cap pre data lr.
    0<n /\ n<=64 /\ used+n<=cap /\ cap<2 EXP 63 /\ val buf+cap<2 EXP 64 /\ aligned 16 sp /\
    nonoverlapping (sp,64) (vec,24) /\ nonoverlapping (sp,64) (buf,cap) /\ nonoverlapping (sp,64) (out,8) /\
    nonoverlapping (vec,24) (buf,cap) /\ nonoverlapping (vec,24) (out,8) /\ nonoverlapping (buf,cap) (out,8) /\
    ALLPAIRS nonoverlapping [(sp,64);(vec,24);(buf,cap);(out,8)] [(src,n);(word pc,148);(word(pc+340576),188)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_write_all_mc /\ aligned_bytes_loaded s (word(pc+340576)) candidate_memcpy_mc /\
         read PC s = word pc /\ read SP s = word_add sp (word 64) /\ read X30 s = lr /\
         read X0 s = vec /\ read X1 s = src /\ read X2 s = word n /\ read X8 s = out /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\
         read (memory :> bytes(buf,used)) s = pre /\ read (memory :> bytes(src,n)) s = data)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 64) /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word(used+n) /\ read (memory :> bytes64 out) s = word_not(word 0) /\
         read (memory :> bytes(buf,used+n)) s = pre+2 EXP(8*used)*data)
    (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(sp,64);memory :> bytes(out,8);memory :> bytes(word_add vec (word 16),8);
                memory :> bytes(word_add buf (word used),n)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC [ALLPAIRS;ALL] THEN STRIP_TAC THEN REWRITE_TAC nsm_writer_abi THEN
   ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
   MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c)
     [`X19`;`X20`;`X21`;`X22`;`X23`;`X29`] THEN
   SUBGOAL_THEN `used<2 EXP 64 /\ n<2 EXP 64 /\ cap<2 EXP 64` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `val(word n:int64)=n /\ val(word used:int64)=used /\ val(word cap:int64)=cap` STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]; ALL_TAC] THEN
   SUBGOAL_THEN `val(word_sub (word cap) (word used):int64)=cap-used` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `~(cap-used<n) /\ n<=cap-used /\ ~(n=0)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `~(cap-used<=n /\ ~(val(word_sub (word n) (word_sub (word cap) (word used)):int64)=0))` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN MAP_EVERY nsm_append_step (1--18) THEN
   MP_TAC(SPECL [`n:num`;`pc+340576`;`word_add buf (word used):int64`;`src:int64`;`word(pc+72):int64`;`data:num`]
           CANDIDATE_MEMCPY_BOUNDED_COPY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC nsm_writer_abi THEN ARM_BIGSTEP_TAC NSM_WRITE_ALL_EXEC "s19" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   ARM_STEPS_TAC NSM_WRITE_ALL_EXEC (20--28) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[NSM_APPEND_BYTES;WORD_ADD;ADD_SYM] THEN CONV_TAC WORD_REDUCE_CONV);;

let CANDIDATE_CBOR_WRITE_RESERVE_CALL = prove
 (`!pc sp vec buf out src n used cap old lr.
    aligned 16 sp /\ used<=cap /\ cap<2 EXP 63 /\ cap<used+n /\ n<=64 /\
    nonoverlapping (sp,64) (vec,24) /\ nonoverlapping (sp,64) (buf,cap) /\ nonoverlapping (sp,64) (word pc,148)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_write_all_mc /\ read PC s = word pc /\ read SP s = word_add sp (word 64) /\
         read X0 s = vec /\ read X1 s = src /\ read X2 s = word n /\ read X8 s = out /\ read X30 s = lr /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\ read (memory :> bytes(buf,used)) s = old)
    (\s. read PC s = word(pc+636) /\ read X30 s = word(pc+136) /\ read SP s = sp /\
         read X0 s = vec /\ read X1 s = word used /\ read X2 s = word n /\ read X3 s = word 1 /\ read X4 s = word 1 /\
         read X19 s = vec /\ read X20 s = word n /\ read X21 s = out /\ read X23 s = src /\
         read (memory :> bytes64(word_add sp (word 8))) s = lr /\ read (memory :> bytes(buf,used)) s = old)
    (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X9;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,64)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `used<2 EXP 64 /\ n<2 EXP 64 /\ cap<2 EXP 64` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64)=n /\ val(word used:int64)=used /\ val(word cap:int64)=cap` STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word cap) (word used):int64)=cap-used` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `cap-used<=n /\ ~(val(word_sub (word n) (word_sub (word cap) (word used)):int64)=0)` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_SIM_TAC NSM_WRITE_ALL_EXEC (1--20));;

let CANDIDATE_CBOR_WRITE_AFTER_RESERVE =
  prove
  (`!pc sp vec buf out src n used cap pre data lr.
    0<n /\ n<=64 /\ used+n<=cap /\ cap<2 EXP 63 /\ val buf+cap<2 EXP 64 /\ aligned 16 sp /\
    nonoverlapping (sp,64) (vec,24) /\ nonoverlapping (sp,64) (buf,cap) /\ nonoverlapping (sp,64) (out,8) /\
    nonoverlapping (vec,24) (buf,cap) /\ nonoverlapping (vec,24) (out,8) /\ nonoverlapping (buf,cap) (out,8) /\
    ALLPAIRS nonoverlapping [(sp,64);(vec,24);(buf,cap);(out,8)] [(src,n);(word pc,148);(word(pc+340576),188)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_write_all_mc /\ aligned_bytes_loaded s (word(pc+340576)) candidate_memcpy_mc /\
         read PC s = word(pc+136) /\ read SP s = sp /\ read (memory :> bytes64(word_add sp (word 8))) s = lr /\
         read X19 s = vec /\ read X23 s = src /\ read X20 s = word n /\ read X21 s = out /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\
         read (memory :> bytes(buf,used)) s = pre /\ read (memory :> bytes(src,n)) s = data)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 64) /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word(used+n) /\ read (memory :> bytes64 out) s = word_not(word 0) /\
         read (memory :> bytes(buf,used+n)) s = pre+2 EXP(8*used)*data)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;X19;X20;X21;X22;X23;X29;X30] ,,
     MAYCHANGE [memory :> bytes(sp,64);memory :> bytes(out,8);memory :> bytes(word_add vec (word 16),8);
                memory :> bytes(word_add buf (word used),n)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC [ALLPAIRS;ALL] THEN STRIP_TAC THEN REWRITE_TAC nsm_writer_abi THEN
   REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN MAP_EVERY nsm_append_step (1--7) THEN
   MP_TAC(SPECL [`n:num`;`pc+340576`;`word_add buf (word used):int64`;`src:int64`;`word(pc+72):int64`;`data:num`]
           CANDIDATE_MEMCPY_BOUNDED_COPY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC nsm_writer_abi THEN ARM_BIGSTEP_TAC NSM_WRITE_ALL_EXEC "s8" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   ARM_STEPS_TAC NSM_WRITE_ALL_EXEC (9--17) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[NSM_APPEND_BYTES;WORD_ADD;ADD_SYM] THEN CONV_TAC WORD_REDUCE_CONV);;
