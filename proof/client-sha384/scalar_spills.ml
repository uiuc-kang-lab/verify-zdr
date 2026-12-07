(* From round 10 the hand-written scalar code lends three message registers
   to the sigma computations. It saves each live schedule word in one of four
   slots and reloads it before the register returns to the rolling schedule. *)
let sha512_scalar_spill i =
  let loads = i>=15 in
  let offset = sha512_scalar_start i + sha512_scalar_size i in
  let length = if loads then 8 else 4 in
  let mc,exec,loaded = sha512_scalar_cut ("client_sha512_scalar_spill_"^string_of_int i) offset length in
  let x n = mk_const("X"^string_of_int(n mod 16),[]) in
  let addr delta = let off=8*((i+delta) mod 4) in
    if off=0 then `sp:int64` else vsubst [mk_small_numeral off,`off:num`] `word_add sp (word off):int64` in
  let store,restore = addr 9,addr 6 in
  let word_read a v = vsubst [a,`p:int64`;v,`v:int64`] `read (memory :> bytes64 p) s = (v:int64)` in
  let register n v = vsubst [x n,`x:(armstate,int64)component`;v,`v:int64`] `read (x:(armstate,int64)component) s = (v:int64)` in
  let prereq = vsubst [store,`p:int64`;mk_small_numeral length,`len:num`]
    `aligned 16 (sp:int64) /\ nonoverlapping (p:int64,8) (word pc,len)` in
  let pre = [vsubst [lhs(concl mc),`code:byte list`] `aligned_bytes_loaded s (word pc) code`;
             `read PC s = word pc`;`read SP s = sp`;register (i+12) `old:int64`] @
             (if loads then [word_read restore `saved:int64`] else []) in
  let post = [vsubst [mk_small_numeral length,`len:num`] `read PC s=word(pc+len)`;word_read store `old:int64`] @
             (if loads then [register (i+9) `saved:int64`] else []) in
  let regs = mk_list(`PC`::(if loads then [x(i+9)] else []),type_of `PC`) in
  let frame = vsubst [regs,`regs:((armstate,int64)component)list`;store,`p:int64`]
    `MAYCHANGE (regs:((armstate,int64)component)list) ,, MAYCHANGE [memory :> bytes(p,8)] ,, MAYCHANGE [events]` in
  let goal = mk_imp(prereq,list_mk_comb(`ensures arm`,
    [mk_abs(`s:armstate`,list_mk_conj pre);mk_abs(`s:armstate`,list_mk_conj post);frame])) in
  let move = prove(list_mk_forall(frees goal,goal),REPEAT GEN_TAC THEN STRIP_TAC THEN
    ARM_SIM_TAC exec (1--(length/4))) in
  move,loaded;;

let sha512_scalar_spills = map sha512_scalar_spill (10--30);;
let CLIENT_SHA512_SCALAR_SPILLS = end_itlist CONJ (map fst sha512_scalar_spills);;
