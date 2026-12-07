(* This strengthens the entry-to-return tag theorem with the observed state
   of the temporary key and the detached stream object on return. *)
let CANDIDATE_SNOW_ENCRYPT_EMPTY_WIPES =
  snow_encrypt_empty_handshake_with CANDIDATE_SNOW_ENCRYPT_POST_KEY_WIPES
    (Some `snow_encrypt_return_wipes sp s`);;
