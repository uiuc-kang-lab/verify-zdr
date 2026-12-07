(* Discharge the native Edwards subroutine for arbitrary caller layouts and
   for the initialized states used by the eventual execution theorems. *)
let noise_handshake_verified_return provider theorem =
  let run=SPEC_ALL theorem in
  let guard,_=dest_imp(concl run) in
  let call,layout=partition (aconv(concl provider)) (conjuncts guard) in
  if length call<>1 then failwith "expected the fixed-base subroutine rule" else
  let outside=list_mk_conj layout in
  let facts=provider::CONJUNCTS(ASSUME outside) in
  let rec collect t=
    if is_conj t then let left,right=dest_conj t in CONJ(collect left)(collect right)
    else let th=find(fun th->aconv(concl th)t)facts in EQ_MP(ALPHA(concl th)t)th in
  GEN_ALL(DISCH outside (MP run (collect guard)));;

let noise_handshake_writer_provider = PURE_REWRITE_RULE
 [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
  MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS]
 CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE;;

let CANDIDATE_NOISE_WRITER_VERIFIED_RETURN =
  noise_handshake_verified_return noise_handshake_writer_provider
    CANDIDATE_NOISE_WRITER_COMPLETE_RETURN;;

let CANDIDATE_NOISE_READER_VERIFIED_RETURN =
  noise_handshake_verified_return CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE
    CANDIDATE_NOISE_READER_COMPLETE_RETURN;;

let CANDIDATE_NOISE_WRITER_VERIFIED_EXECUTION =
  GEN_ALL(MP (SPEC_ALL CANDIDATE_NOISE_WRITER_COMPLETE_EXECUTION)
             noise_handshake_writer_provider);;

let CANDIDATE_NOISE_READER_VERIFIED_EXECUTION =
  GEN_ALL(MP (SPEC_ALL CANDIDATE_NOISE_READER_COMPLETE_EXECUTION)
             CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE);;
