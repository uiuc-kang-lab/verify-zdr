(* SP in these two transfer lemmas denotes the base of the scalar routine's
   full 160-byte frame. X29 is saved at offset 32 and X19..X28 at 48..120. *)
let sha512_scalar_abi_statement saves_registers base =
  let before,inner=dest_imp(concl(SPEC_ALL base)) in
  let _,args=strip_comb inner in
  let pre,post,frame=el 1 args,el 2 args,el 3 args in
  let add original registers =
    let s,predicate=dest_abs original in
    let item j =
      let value=mk_var("saved"^string_of_int j,`:int64`) in
      let component = if registers then mk_const("X"^string_of_int j,[]) else
        let offset=if j=29 then 32 else 48+8*(j-19) in
        vsubst [mk_small_numeral offset,`n:num`]
          `(memory :> bytes64(word_add sp (word n))):(armstate,int64)component` in
      vsubst [component,`r:(armstate,int64)component`;s,`s:armstate`;value,`x:int64`]
        `read (r:(armstate,int64)component) (s:armstate) = (x:int64)` in
    mk_abs(s,list_mk_conj (predicate::map item (19--29))) in
  let goal=mk_imp(before,list_mk_comb(`ensures arm`,[add pre saves_registers;add post (not saves_registers);frame])) in
  list_mk_forall(frees goal,goal);;

let SHA512_SCALAR_ENTRY_SAVED = prove
 (sha512_scalar_abi_statement true CLIENT_SHA512_SCALAR_ENTRY,sha512_scalar_entry_tac);;
let SHA512_SCALAR_FEED_RESTORED = prove
 (sha512_scalar_abi_statement false CLIENT_SHA512_SCALAR_FEED_RETURN,sha512_scalar_feed_tac);;
