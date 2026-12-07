(* On the successful empty writer return, the temporary one-time Poly1305 key
   and the detached ChaCha core, cached block and cursor have been cleared. *)
let snow_encrypt_return_wipes = new_definition
 `snow_encrypt_return_wipes sp s <=>
    read (memory :> bytes256(word_add sp (word 464))) s = word 0 /\
    read (memory :> bytes512(word_add sp (word 184))) s = word 0 /\
    read (memory :> bytes512(word_add sp (word 248))) s = word 0 /\
    read (memory :> bytes8(word_add sp (word 312))) s = word 0`;;

let CANDIDATE_SNOW_ENCRYPT_POST_KEY_WIPES =
  let add_wipes goal =
    let vars,body = strip_forall goal in
    let geom,judgment = dest_imp body in
    let head,args = strip_comb judgment in
    match args with
    | [step;pre;post;frame] ->
      let s,returned = dest_abs post in
      let fields = rhs(concl (SPECL [`sp:int64`;s] snow_encrypt_return_wipes)) in
      list_mk_forall(vars,mk_imp(geom,list_mk_comb(head,[step;pre;mk_abs(s,mk_conj(returned,fields));frame])))
    | _ -> failwith "expected ARM ensures" in
  REWRITE_RULE[GSYM snow_encrypt_return_wipes] (snow_encrypt_post_key_with add_wipes);;
