(* Every scalar temporary ends below the outer wrapper's saved registers.
   Its native projection and return code also lie outside the scratch area. *)
let edwards_fixed_projection_code = new_definition
 `edwards_fixed_projection_code s <=> aligned_bytes_loaded s (word 0xb4555c) candidate_fixed_base_mc /\ edwards_projection_code s`;;
let edwards_fixed_projection_kept = new_definition
 `edwards_fixed_projection_kept bottom fp lr r28 r19 s <=> edwards_fixed_projection_code s /\
    read(memory :> bytes64(word_add bottom (word 4832))) s=fp /\
    read(memory :> bytes64(word_add bottom (word 4840))) s=lr /\
    read(memory :> bytes64(word_add bottom (word 4848))) s=r28 /\
    read(memory :> bytes64(word_add bottom (word 4856))) s=r19`;;
let edwards_fixed_inner_frame =
 `MAYCHANGE[SP;X18;X19;X20;X21;X22;X23;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE[memory :> bytes(bottom,4672)]`;;
let edwards_stable_fixed_projection saved frame defs writes destinations =
 let code=`[(word 0xb4555c:int64,148);(word 0xb469e8,288);(word 0xb45384,404);(word 0xb457d4,400);(word 0xb45f20,664);(word 0xb45964,376)]` in
 let lens=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num`mc))[candidate_fixed_base_mc;candidate_edwards_to_montgomery_mc;
   candidate_dalek_pow22501_mc;candidate_dalek_pow2k_mc;candidate_dalek_fieldmul_mc;candidate_edwards_as_bytes_mc] in
 let d=if saved then `edwards_fixed_projection_kept bottom fp lr r28 r19` else `edwards_fixed_projection_code` in
 let guard=if saved then `edwards_fixed_stack bottom` else dalek_region_layout writes code in
 let read=dalek_framed_read frame defs writes in let ins=read `memory :> bytes(p:int64,n)` `n:num` in
 let apply t=MP_TAC t THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 let slots=if saved then let lane=read `memory :> bytes64 p` `8` in
    map(fun j->INST[edwards_select_offset `bottom:int64` j,`p:int64`]lane)destinations else [] in
 GEN_ALL(prove(mk_imp(guard,vsubst[frame,`fr:armstate->armstate->bool`;d,`D:armstate->bool`]
     `!s t:armstate. D s /\ fr s t ==> D t`),
    REWRITE_TAC([edwards_fixed_stack;edwards_fixed_projection_kept;edwards_fixed_projection_code;edwards_projection_code;DALEK_CODE_AS_MEMORY;ALL;ALLPAIRS]@lens) THEN
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY(fun pair->let p,n=dest_pair pair in apply(INST[p,`p:int64`;n,`n:num`]ins))(dest_list code) THEN
    MAP_EVERY apply slots THEN ASM_REWRITE_TAC[]));;
let EDWARDS_FIXED_WRAPPER_PROJECTION_CODE =
 let f=rand(snd(dest_imp(concl(SPEC_ALL CANDIDATE_FIXED_BASE_SCALAR_LIVE)))) in
 edwards_stable_fixed_projection false f [] `[(sp:int64,384);(seed,32)]` [];;
let EDWARDS_FIXED_SCALAR_PROJECTION_KEPT =
 edwards_stable_fixed_projection true edwards_fixed_inner_frame dalek_power_abi `[(bottom:int64,4672)]` [4832;4840;4848;4856];;
