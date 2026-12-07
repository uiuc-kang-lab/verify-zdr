(* The selected OpenSSL default provider table, with low-level digest callbacks. *)
let sha384_provider_init_mc = define_word_list "sha384_provider_init_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_SHA384_PROVIDER_INIT")));;
let SHA384_PROVIDER_INIT_EXEC = ARM_MK_EXEC_RULE sha384_provider_init_mc;;
let sha384_provider_final_mc = define_word_list "sha384_provider_final_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_SHA384_PROVIDER_FINAL")));;
let SHA384_PROVIDER_FINAL_EXEC = ARM_MK_EXEC_RULE sha384_provider_final_mc;;
let sha384_provider_running_mc = define_assert_word_list "sha384_provider_running_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_SHA384_PROVIDER_RUNNING")))
  [0x52800020; 0xd65f03c0];;
let SHA384_PROVIDER_RUNNING_EXEC = ARM_MK_EXEC_RULE sha384_provider_running_mc;;

let sha384_provider_image mc exec =
  let image = prove
   (`!s pc code. aligned_bytes_loaded s pc code <=>
      4 divides val pc /\ read (memory :> bytes(pc,LENGTH code)) s = num_of_bytelist code`,
   REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
   REWRITE_TAC[through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
    [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
     SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
     DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]) in
  GENL [`s:armstate`;`a:int64`] (REWRITE_RULE[fst exec]
    (SPECL [`s:armstate`;`a:int64`;mc] image));;

let sha384_provider_running_image = sha384_provider_image `sha384_provider_running_mc:byte list` SHA384_PROVIDER_RUNNING_EXEC;;
let sha384_provider_init_image = sha384_provider_image `sha384_provider_init_mc:byte list` SHA384_PROVIDER_INIT_EXEC;;
let sha384_provider_final_image = sha384_provider_image `sha384_provider_final_mc:byte list` SHA384_PROVIDER_FINAL_EXEC;;

let SHA384_PROVIDER_REBASE_TAC state address eqs =
  let current = mk_comb(`read PC`,mk_var(state,`:armstate`)) in
  FIRST_X_ASSUM (fun th -> if lhs(concl th) <> current then failwith "PC" else
    SUBGOAL_THEN (mk_eq(rhs(concl th),address)) (fun eq -> ASSUME_TAC(TRANS th eq)) THEN
    REWRITE_TAC eqs THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV));;

(* Simulate the wrapper's direct call to the linked two-instruction
   ossl_prov_is_running and resume the original wrapper at its return PC. *)
let SHA384_PROVIDER_GATE_TAC code exec image call_step eqs =
  let state n = "s" ^ string_of_int n in
  let load n addr mc image =
    let fact = vsubst [mk_var(state n,`:armstate`),`s:armstate`;addr,`a:int64`;mc,`code:byte list`]
      `aligned_bytes_loaded (s:armstate) a code` in
    SUBGOAL_THEN fact ASSUME_TAC THENL [ASM_REWRITE_TAC[image];ALL_TAC] in
  ENSURES_INIT_TAC "s0" THEN load 0 `word pc:int64` code image THEN
  ARM_STEPS_TAC exec (1--call_step) THEN
  SHA384_PROVIDER_REBASE_TAC (state call_step) `word rp:int64` eqs THEN
  load call_step `word rp:int64` `sha384_provider_running_mc:byte list` sha384_provider_running_image THEN
  ARM_STEPS_TAC SHA384_PROVIDER_RUNNING_EXEC ((call_step+1)--(call_step+2)) THEN
  load (call_step+2) `word pc:int64` code image;;

let CLIENT_SHA384_PROVIDER_INIT_CALL = prove
 (`!pc rp sp ctx. pc = 0x4a27ac /\ rp = 0x46ea48 /\ aligned 16 sp /\
    nonoverlapping (sp,32) (word pc,52) /\ nonoverlapping (sp,32) (word rp,8)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha384_provider_init_mc /\
         aligned_bytes_loaded s (word rp) sha384_provider_running_mc /\
         read PC s = word pc /\ read SP s = word_add sp (word 32) /\ read X0 s = ctx)
    (\s. read PC s = word 0x45cf3c /\ read X0 s = ctx /\ read X30 s = word(pc+32) /\
         read SP s = sp)
    (MAYCHANGE [PC;SP;X0;X19;X29;X30] ,, MAYCHANGE [memory :> bytes(sp,32)] ,,
     MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sha384_provider_init_image;sha384_provider_running_image] THEN DISCH_THEN(fun h ->
    let eqs = [CONJUNCT1 h; CONJUNCT1(CONJUNCT2 h)] in
    STRIP_ASSUME_TAC(CONJUNCT2(CONJUNCT2 h)) THEN
    SHA384_PROVIDER_GATE_TAC `sha384_provider_init_mc:byte list`
      SHA384_PROVIDER_INIT_EXEC sha384_provider_init_image 5 eqs THEN
    ARM_STEPS_TAC SHA384_PROVIDER_INIT_EXEC (8--10) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC eqs THEN
    CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CLIENT_SHA384_PROVIDER_FINAL_CALL = prove
 (`!pc rp sp ctx out len capacity. pc = 0x4a265c /\ rp = 0x46ea48 /\
    48 <= val capacity /\ aligned 16 sp /\
    nonoverlapping (sp,48) (word pc,100) /\ nonoverlapping (sp,48) (word rp,8)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha384_provider_final_mc /\
         aligned_bytes_loaded s (word rp) sha384_provider_running_mc /\
         read PC s = word pc /\ read SP s = word_add sp (word 48) /\
         read X0 s = ctx /\ read X1 s = out /\ read X2 s = len /\ read X3 s = capacity)
    (\s. read PC s = word 0x45d274 /\ read X0 s = out /\ read X1 s = ctx /\
         read X19 s = len /\ read X30 s = word(pc+68) /\ read SP s = sp)
    (MAYCHANGE [PC;SP;X0;X1;X8;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,48)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS;sha384_provider_final_image;sha384_provider_running_image] THEN DISCH_THEN(fun h ->
    let eqs = [CONJUNCT1 h; CONJUNCT1(CONJUNCT2 h)] in
    STRIP_ASSUME_TAC(CONJUNCT2(CONJUNCT2 h)) THEN
    SUBGOAL_THEN `~(val (capacity:int64) < 48)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SHA384_PROVIDER_GATE_TAC `sha384_provider_final_mc:byte list`
      SHA384_PROVIDER_FINAL_EXEC sha384_provider_final_image 9 eqs THEN
    ARM_STEPS_TAC SHA384_PROVIDER_FINAL_EXEC (12--19) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC eqs THEN
    CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CLIENT_SHA384_PROVIDER_FINAL_SHORT = prove
 (`!pc rp sp lr capacity. pc = 0x4a265c /\ rp = 0x46ea48 /\
    val capacity < 48 /\ aligned 16 sp /\
    nonoverlapping (sp,48) (word pc,100) /\ nonoverlapping (sp,48) (word rp,8)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha384_provider_final_mc /\
         aligned_bytes_loaded s (word rp) sha384_provider_running_mc /\
         read PC s = word pc /\ read SP s = word_add sp (word 48) /\
         read X3 s = capacity /\ read X30 s = lr)
    (\s. read PC s = lr /\ read X0 s = word 0 /\ read SP s = word_add sp (word 48))
    (MAYCHANGE [PC;SP;X0;X8;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,48)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS;sha384_provider_final_image;sha384_provider_running_image] THEN DISCH_THEN(fun h ->
    let eqs = [CONJUNCT1 h; CONJUNCT1(CONJUNCT2 h)] in
    STRIP_ASSUME_TAC(CONJUNCT2(CONJUNCT2 h)) THEN
    SUBGOAL_THEN `~(48 <= val (capacity:int64))` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SHA384_PROVIDER_GATE_TAC `sha384_provider_final_mc:byte list`
      SHA384_PROVIDER_FINAL_EXEC sha384_provider_final_image 9 eqs THEN
    ARM_STEPS_TAC SHA384_PROVIDER_FINAL_EXEC (12--19) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

let CLIENT_SHA384_PROVIDER_FINAL_RETURN = prove
 (`!pc sp lr len previous ok. aligned 16 sp /\ nonoverlapping (len,8) (sp,48) /\
    nonoverlapping (len,8) (word pc,100)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha384_provider_final_mc /\ read PC s = word(pc+68) /\
         read SP s = sp /\ read X19 s = len /\ read X0 s = word(bitval ok) /\
         read (memory :> bytes64(word_add sp (word 8))) s = lr /\
         read (memory :> bytes64 len) s = previous)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\ read X0 s = word(bitval ok) /\
         read (memory :> bytes64 len) s = if ok then word 48 else previous)
    (MAYCHANGE [PC;SP;X0;X8;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [memory :> bytes(len,8)] ,,
     MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THENL
   [ARM_SIM_TAC SHA384_PROVIDER_FINAL_EXEC (1--8);
    ARM_SIM_TAC SHA384_PROVIDER_FINAL_EXEC (1--5)]);;
