(* The same 912-byte native stack allocation supports both writer hash calls. *)
let CLIENT_NOISE_WRITER_LAYOUT_EXAMPLE = prove
 (`let ms:int64=word 0x62000000 in
   let receiver:int64=word 0x62040000 in let obj:int64=word 0x62010000 in
   let state:int64=word 0x62020000 in let dst:int64=word 0x62030000 in
   client_initial_sha_layout ms receiver obj (word_add ms(word 592)) (word_add state(word 32)) (word_add ms(word 560)) /\
   ALLPAIRS nonoverlapping [(ms,544);(obj,105);(word_add ms(word 592),32)] [(word 0x3849a4,784)] /\
   client_writer_transcript_layout ms receiver obj state dst`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;client_writer_transcript_layout;client_sha_tag_layout;client_initial_sha_layout;
    ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[]);;
