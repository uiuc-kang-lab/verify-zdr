(* These five incoming registers survive detached encryption through their
   AAPCS64 save slots. The outer caller reads each before restoring its frame. *)
let snow_encrypt_saved = [`saved19:int64`;`saved20:int64`;`saved21:int64`;`saved26:int64`;`saved29:int64`];;

let snow_encrypt_spills base restore term =
  let vars,body = strip_forall term in
  let layout,judgment = dest_imp body in
  let head,args = strip_comb judgment in
  let attach pred fields =
    let s,old = dest_abs pred in
    mk_abs(s,mk_conj(old,vsubst [s,`s:armstate`] fields)) in
  let regs = `read X19 s = (saved19:int64) /\ read X20 s = (saved20:int64) /\
              read X21 s = (saved21:int64) /\ read X26 s = (saved26:int64) /\ read X29 s = (saved29:int64)` in
  let slots = vsubst [base,`base:int64`]
    `read (memory :> bytes64(word_add base (word 152))) s = (saved19:int64) /\
     read (memory :> bytes64(word_add base (word 144))) s = (saved20:int64) /\
     read (memory :> bytes64(word_add base (word 136))) s = (saved21:int64) /\
     read (memory :> bytes64(word_add base (word 96))) s = (saved26:int64) /\
     read (memory :> bytes64(word_add base (word 64))) s = (saved29:int64)` in
  match args with
  | [step;before;after;frame] ->
      let pre,post = if restore then slots,regs else regs,slots in
      list_mk_forall (vars @ snow_encrypt_saved,
        mk_imp(layout,list_mk_comb(head,[step;attach before pre;attach after post;frame])))
  | _ -> failwith "expected ARM ensures";;

let CANDIDATE_SNOW_ENCRYPT_AD_SAVED =
  aead_encrypt_noise_ad_with (snow_encrypt_spills `sp:int64` false);;

let CANDIDATE_SNOW_ENCRYPT_TAG_SAVED =
  aead_noise_encrypt_tag_with (snow_encrypt_spills `word_add stack (word 272):int64` false)
    snow_encrypt_saved CANDIDATE_SNOW_ENCRYPT_AD_SAVED;;

let CANDIDATE_SNOW_ENCRYPT_RESTORE =
  aead_encrypt_empty_return_with (snow_encrypt_spills `sp:int64` true);;

let CANDIDATE_SNOW_ENCRYPT_DETACHED_RETURN =
  aead_noise_encrypt_return_with CANDIDATE_SNOW_ENCRYPT_TAG_SAVED CANDIDATE_SNOW_ENCRYPT_RESTORE snow_encrypt_saved;;
