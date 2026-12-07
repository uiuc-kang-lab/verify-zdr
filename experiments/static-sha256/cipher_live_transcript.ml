(* The transcript is already resident in the upper Noise frame on entry to
   HKDF. Preserve its actual 32 bytes across each real setter / wipe call. *)
let cipher_keep_transcript offset (statement,tac) =
  let vars,body=strip_forall statement in
  let guard,exec=dest_imp body in let h,a=strip_comb exec in
  let keep pred =
    let s,b=dest_abs pred in
    let fact=vsubst [s,`s:armstate`;mk_small_numeral offset,`off:num`]
      `read (memory :> bytes256(word_add sp (word off))) s=transcript` in
    mk_abs(s,mk_conj(b,fact)) in
  prove(list_mk_forall(`transcript:int256`::vars,
    mk_imp(guard,list_mk_comb(h,[hd a;keep(el 1 a);keep(el 2 a);el 3 a]))),tac);;

let CANDIDATE_WRITER_INSTALL_TRANSCRIPT =
  let check = cipher_keep_transcript 32 in
  let specialize proof = SPEC `transcript:int256` (proof check) in
  writer_hkdf_install_from (specialize writer_after_hkdf_proof) (specialize writer_key_handoff_proof);;

let CANDIDATE_READER_INSTALL_TRANSCRIPT =
  let check = cipher_keep_transcript 160 in
  let specialize proof = SPEC `transcript:int256` (proof check) in
  reader_hkdf_install_from (specialize reader_after_hkdf_proof) (specialize reader_key_handoff_proof);;

let CANDIDATE_WRITER_HKDF_KEY_AND_TRANSCRIPT = cipher_hkdf_native true NOISE_DH_WRITE_IMAGE
  CANDIDATE_HKDF_WRITE_TRANSCRIPT_FRAME CANDIDATE_WRITER_INSTALL_TRANSCRIPT;;

let CANDIDATE_READER_HKDF_KEY_AND_TRANSCRIPT = cipher_hkdf_native false NOISE_DH_READ_IMAGE
  CANDIDATE_HKDF_READ_TRANSCRIPT_FRAME CANDIDATE_READER_INSTALL_TRANSCRIPT;;
