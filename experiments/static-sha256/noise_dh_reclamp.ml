(* The adapter stores the RFC-clamped private key. The Montgomery wrapper
   clamps its private input again before the 255 rounds. *)
let NOISE_DH_CLAMP_IDEMPOTENT = prove
 (`!raw:int256. dalek_clamped_scalar(dalek_clamped_scalar raw)=dalek_clamped_scalar raw`,
  REWRITE_TAC[dalek_clamped_scalar] THEN CONV_TAC NUM_REDUCE_CONV THEN GEN_TAC THEN BITBLAST_TAC);;

let NOISE_DH_RFC7748_RECLAMP = prove
 (`!raw peer:int256. x25519_rfc7748_value (dalek_clamped_scalar raw) peer = x25519_rfc7748_value raw peer`,
  REWRITE_TAC[x25519_rfc7748_value;x25519_projective;NOISE_DH_CLAMP_IDEMPOTENT]);;
