let CLIENT_ZERO_BYTES = prove
 (`!dst n s. (!i. i<n ==> read (memory :> bytes8(word_add dst (word i))) s=word 0)
             ==> read (memory :> bytes(dst,n)) s=0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;BYTES8_ELEMENT;READ_ELEMENT;READ_BYTES] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM;VAL_WORD_0;MULT_CLAUSES]);;

let CLIENT_CLEAR_ALIGNMENT = BITBLAST_RULE
 `word_and (dst:int64) (word 0xfffffffffffffff0)=word_sub dst (word_and dst (word 15))`;;

let client_zero_store_bytes th =
  let widths=[`:int128`;`:int64`;`:int32`;`:int16`] in
    let l,r=dest_eq(concl th) in
    if not (mem (type_of r) widths) || not(can (find_term (fun t->t=`memory`)) l) then failwith "not a store";
    let eq=CONV_RULE(RAND_CONV WORD_REDUCE_CONV) th in
    let constructor,value=dest_comb(rhs(concl eq)) in
    if not(is_const constructor && fst(dest_const constructor)="word" && value=`0`) then
      failwith "not a zero store";
    CONJUNCTS(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC WORD_REDUCE_CONV)
        (REWRITE_RULE[READ_MEMORY_BYTESIZED_UNSPLIT] eq));;

let client_zero_project (asl,g) =
  MAP_EVERY ASSUME_TAC (flat(mapfilter(client_zero_store_bytes o snd) asl)) (asl,g);;

let client_clear_small n =
  let steps = if n=0 then 11 else if n=1 then 13 else if n<4 then 14
    else if n<8 then 12 else if n<32 then 11 else if n<64 then 13 else 12 in
  let statement=vsubst[mk_small_numeral n,`n:num`]
   `!pc dst lr. nonoverlapping (word pc,260) (dst,n) ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) client_clear_mc /\ read PC s=word pc /\
             read X0 s=dst /\ read X1 s=word 0 /\ read X2 s=word n /\ read X30 s=lr)
        (\s. read PC s=lr /\ read X0 s=dst /\ read (memory :> bytes(dst,n)) s=0)
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])` in
  prove(statement,REPEAT STRIP_TAC THEN REWRITE_TAC(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI::
      MODIFIABLE_GPRS::MODIFIABLE_SIMD_REGS::MODIFIABLE_UPPER_SIMD_REGS::SOME_FLAGS::(!simulation_precanon_thms)) THEN
    ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun i->ARM_SINGLE_STEP_TAC CLIENT_CLEAR_EXEC ("s"^string_of_int i) THEN client_zero_project) (1--steps) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLIENT_ZERO_BYTES THEN
    CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0]);;

let CLIENT_MEMSET_SMALL_ZERO = prove
 (`!n. n<97 ==> !pc dst lr. nonoverlapping (word pc,260) (dst,n) ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_clear_mc /\ read PC s=word pc /\
           read X0 s=dst /\ read X1 s=word 0 /\ read X2 s=word n /\ read X30 s=lr)
      (\s. read PC s=lr /\ read X0 s=dst /\ read (memory :> bytes(dst,n)) s=0)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])`,
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC(map client_clear_small (0--96)));;
