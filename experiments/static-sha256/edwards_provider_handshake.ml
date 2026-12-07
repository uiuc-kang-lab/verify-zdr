(* Discharge the handshake's actual fixed-base invocation rule. *)
let CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE =
 let standard=REWRITE_RULE[EDWARDS_STANDARD_FIXED_RFC7748] CANDIDATE_EDWARDS_PROVIDER_RETURN in
 let local=REWRITE_RULE[GSYM DALEK_RFC7748_FIXED_BASE_INTEROP] standard in
 prove(noise_writer_fixed_base_rule,REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC local);;
