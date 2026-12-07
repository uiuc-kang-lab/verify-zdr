(* All HMAC destinations and local expansion scratch live above the
   transcript. The whole HKDF write frame excludes the live caller's
   associated data at sp+32 (writer) and sp+160 (reader). *)
let CANDIDATE_HKDF_WRITE_TRANSCRIPT_FRAME =
  hkdf_write_native (hkdf_write_schedule `(word_add sp (word 128):int64,176)`);;
let CANDIDATE_HKDF_READ_TRANSCRIPT_FRAME =
  hkdf_read_native (hkdf_read_schedule `(word_add sp (word 384):int64,160)`);;
