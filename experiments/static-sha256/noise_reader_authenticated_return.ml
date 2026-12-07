(* The HKDF input is the original RFC 7748 contribution. The nonce-zero
   tag decision controls the public return and the final transcript hash. *)
let CANDIDATE_NOISE_READER_RFC7748_AUTHENTICATED_RETURN =
  let input=`bytelist_of_num 32 (x25519_rfc7748_value raw peer)` in
  noise_reader_after_dh (INST[`word_add ms (word 4064):int64`,`stack:int64`;`cipher:int64`,`obj:int64`;
    input,`input:byte list`;`noise_handshake_public_hash prior peer`,`ad:int256`;
    `val(oldkey:int256) + 2 EXP 256 * val(prior:int256)`,`oldstate:num`]
    (SPEC_ALL CANDIDATE_NOISE_READER_HKDF_SHA256_RETURN));;
