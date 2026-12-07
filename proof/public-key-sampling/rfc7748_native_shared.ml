(* Two native calls with public keys generated at the standard basepoint
   obtain the same nonzero 32-byte Diffie–Hellman contribution. *)
let DALEK_HONEST_SHARED = prove
 (`!a b:int256.
    x25519_rfc7748_value a (word(x25519_rfc7748_value b (word 9))) =
    x25519_rfc7748_value b (word(x25519_rfc7748_value a (word 9))) /\
    ~(x25519_rfc7748_value a (word(x25519_rfc7748_value b (word 9)))=0)`,
  let public_bound=prove
   (`!s. 0 < rfcx25519(s,9) /\ rfcx25519(s,9) < p_25519`,
    GEN_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `0<x <=> ~(x=0)`; RFCX25519_BASE_NONZERO];
      REWRITE_TAC[rfcx25519; PUREX25519_BOUND]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[DALEK_RFC7748_FIXED_BASE_INTEROP] THEN
  ASM_SIMP_TAC[DALEK_RFC7748_CANONICAL_PEER; public_bound; RFC7748_HONEST_SHARED]);;
