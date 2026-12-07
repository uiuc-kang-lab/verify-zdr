(* The raw-input wrapper, 255 differential calls and final selection write
   only the two stack frames, caller scalar, and volatile byte helper frame.
   Preserve every linked image consumed by the following affine conversion. *)
let CANDIDATE_X25519_RAW_TO_AFFINE_INVERSION_STABLE =
  let _,ens = dest_imp(concl(SPEC_ALL CANDIDATE_X25519_RAW_TO_AFFINE)) in
  let _,args = strip_comb ens in let frame = el 3 args in
  let writes = `[(sp:int64,400);(low:int64,1104);(seed:int64,32);(bb:int64,16)]` in
  let template = `!s t:armstate. D s /\ action s t ==> D t` in
  let expand = REWRITE_CONV[dalek_full_loop_frame;dalek_loop_caller_frame;SOME_FLAGS] frame in
  let stable = dalek_code_frame_stable (rhs(concl expand)) writes
    (vsubst[rhs(concl expand),`action:armstate->armstate->bool`] template) in
  let claim = vsubst[frame,`action:armstate->armstate->bool`; `dalek_inversion_code`,`D:armstate->bool`] template in
  GEN_ALL(prove(mk_imp(dalek_region_layout writes dalek_inversion_regions,claim),
    REWRITE_TAC[expand] THEN MATCH_ACCEPT_TAC stable));;
