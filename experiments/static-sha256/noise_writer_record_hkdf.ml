(* X24 is set by the instruction at writer +300 and is used again after
   Snow returns. The third HMAC call preserves it as required by AAPCS. *)
let CANDIDATE_NOISE_WRITER_EXPAND2_LIVE =
  hkdf_write_expand2_call (fun (statement,tac)->
    let vs,b=strip_forall statement in let guard,e=dest_imp b in let h,a=strip_comb e in
    let s,p=dest_abs(el 2 a) in
    let q=mk_abs(s,mk_conj(p,`read X24 s=word_add sp (word 160)`)) in
    prove(list_mk_forall(vs,mk_imp(guard,list_mk_comb(h,[hd a;el 1 a;q;el 3 a]))),tac));;

let CANDIDATE_NOISE_WRITER_HKDF_RECORD_FRAME =
  hkdf_write_native(hkdf_write_schedule ~keep_x24:true ~expand2:CANDIDATE_NOISE_WRITER_EXPAND2_LIVE
    `(word_add sp (word 128):int64,176)`);;
