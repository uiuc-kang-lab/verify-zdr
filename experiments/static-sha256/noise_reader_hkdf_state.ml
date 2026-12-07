(* Continue from the native HKDF output slots through key installation,
   the public Snow cipher, and both returns of the enclosing Noise reader. *)
let CANDIDATE_NOISE_READER_HKDF_AUTHENTICATED_STATE =
  noise_reader_hkdf_auth CANDIDATE_NOISE_READER_AUTHENTICATED_STATE noise_reader_sha_images;;
