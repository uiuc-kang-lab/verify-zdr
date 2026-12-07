(* These six registers and the return address bridge the private DH adapter
   and its enclosing Noise caller. Their actual save slots are above both
   32-byte key temporaries. *)
let noise_dh_adapter_values =
  map (fun (reg,offset) ->
    reg,(if reg=`X30` then `lr:int64` else mk_var("caller"^fst(dest_const reg),`:int64`)),mk_small_numeral offset)
    [`X19`,120;`X20`,112;`X21`,104;`X22`,96;`X23`,80;`X29`,64;`X30`,72];;

let noise_dh_adapter_regs = list_mk_conj(map (fun (reg,value,_) ->
  vsubst[reg,`r:(armstate,int64)component`;value,`v:int64`] `read (r:(armstate,int64)component) s = v`) noise_dh_adapter_values);;

let noise_dh_adapter_slots = list_mk_conj(map (fun (_,value,off) ->
  vsubst[off,`n:num`;value,`v:int64`] `read(memory :> bytes64(word_add sp (word n))) s=v`) noise_dh_adapter_values);;

let noise_dh_adapter_abi before after theorem =
  let guard,ens=dest_imp(concl(SPEC_ALL theorem)) in
  let h,a=strip_comb ens in
  let add p facts=let s,b=dest_abs p in mk_abs(s,mk_conj(b,vsubst[s,`s:armstate`] facts)) in
  mk_imp(guard,list_mk_comb(h,[hd a;add (el 1 a) before;add (el 2 a) after;el 3 a]));;

let CANDIDATE_DH_ADAPTER_INSTALL_SAVED =
  GEN_ALL(prove(noise_dh_adapter_abi noise_dh_adapter_regs (mk_conj(noise_dh_adapter_slots,
    `read X29 s=word_add sp (word 64)`)) CANDIDATE_DH_ADAPTER_INSTALL,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;C_ARGUMENTS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY MEMORY_SPLIT_TAC (0--4) THEN
    MAP_EVERY (fun t->MP_TAC(READ_MEMORY_MERGE_CONV 4 t) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
      [`read(memory :> bytes128(word_add private (word 1))) s0`;`read(memory :> bytes128(word_add private (word 15))) s0`] THEN
    ARM_STEPS_TAC CANDIDATE_DH_ADAPTER_EXEC (1--15) THEN MAP_EVERY MEMORY_SPLIT_TAC (1--4) THEN
    ARM_STEPS_TAC CANDIDATE_DH_ADAPTER_EXEC (16--23) THEN MAP_EVERY MEMORY_SPLIT_TAC (1--4) THEN
    ARM_STEPS_TAC CANDIDATE_DH_ADAPTER_EXEC (24--25) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(LAND_CONV(READ_MEMORY_MERGE_CONV 5)) THEN ASM_REWRITE_TAC[dalek_clamped_scalar] THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN BITBLAST_TAC));;

let CANDIDATE_DH_ADAPTER_SOME_SAVED =
  GEN_ALL(prove(noise_dh_adapter_abi noise_dh_adapter_slots noise_dh_adapter_regs CANDIDATE_DH_ADAPTER_SOME,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;noise_dh_lanes;WORD_ADD_ASSOC_CONSTS] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ARM_SIM_TAC CANDIDATE_DH_ADAPTER_EXEC (1--44)));;

let CANDIDATE_DH_ADAPTER_NONE_SAVED =
  let regs=mk_abs(`s:armstate`,noise_dh_adapter_regs) and slots=mk_abs(`s:armstate`,noise_dh_adapter_slots) in
  GEN_ALL(prove(vsubst[regs,`regs:armstate->bool`;slots,`slots:armstate->bool`]
    `aligned 16 sp /\ ~(val(word_zx status:int32) = 0) /\ nonoverlapping (sp,128) (out,1) /\
      ALLPAIRS nonoverlapping [(sp,128);(out,1)] [(word pc,476)] ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_dh_adapter_mc /\ read PC s=word(pc+164) /\
          read SP s=sp /\ read X19 s=out /\ read X20 s=status /\ slots s)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 128) /\ regs s /\
          read(memory :> bytes8 out) s=word 0 /\ read(memory :> bytes512 sp) s=word 0)
     (MAYCHANGE [PC;SP;X8;X19;X20;X21;X22;X23;X29;X30] ,,
      MAYCHANGE [memory :> bytes(sp,64);memory :> bytes(out,1)] ,, MAYCHANGE [events])`,
    BETA_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC CANDIDATE_DH_ADAPTER_EXEC (1--74) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(READ_MEMORY_SPLIT_CONV 6) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV));;
