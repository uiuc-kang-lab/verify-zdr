(* Work is the bottom of the affine inversion scratch. Both ladder stacks
   and Snow's copies lie in the following 1,776 bytes. Only the 32-byte
   contribution is written above the adapter's SP. *)
let noise_dh_native_stack =
 [`word_add work (word 1040):int64`,`asp:int64`;
  `word_add work (word 1248):int64`,`sp:int64`;
  `word_add work (word 1232):int64`,`bb:int64`;
  `word_add work (word 144):int64`,`low:int64`;
  `word_add work (word 1648):int64`,`snowsp:int64`;
  `word_add work (word 1808):int64`,`out:int64`;
  `word(0xb0ea80+136):int64`,`caller_lr:int64`];;
let noise_dh_native_frame =
 `MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
   MAYCHANGE [memory :> bytes(work,1776);memory :> bytes(word_add work (word 1808),32)]`;;
let CANDIDATE_SNOW_DH_ADAPTER_ABI =
  let th=INST noise_dh_native_stack (SPEC_ALL CANDIDATE_SNOW_DH_RFC7748_ABI) in
  let guard,g=dest_imp(concl th) in let h,args=strip_comb g in
  let [step;pre;post;frame]=args in
  let saved=["caller_fp",`X29`;"caller_r19",`X19`;"caller_r20",`X20`] @
    map(fun i->"r"^string_of_int i,parse_term("X"^string_of_int i)) (21--28) in
  let hide pred=let s,b=dest_abs pred in
    let reads=map (fun (_,r)->list_mk_icomb "read" [r;s]) saved in
    mk_abs(s,list_mk_conj(filter(fun t->not(is_eq t && mem(lhs t)reads))(conjuncts b))) in
  let abi=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let defs=dalek_full_loop_frame::dalek_loop_caller_frame::abi in
  let goal=mk_imp(guard,list_mk_comb(h,[step;hide pre;hide post;noise_dh_native_frame])) in
  GEN_ALL(prove(goal,DISCH_TAC THEN REWRITE_TAC abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,r)->ENSURES_PRESERVED_TAC name r) saved THEN
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN BETA_TAC THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
     [REWRITE_TAC(defs @ [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SUBSUMED_MAYCHANGE_TAC;
      ACCEPT_TAC(MP th (ASSUME guard))]));;
