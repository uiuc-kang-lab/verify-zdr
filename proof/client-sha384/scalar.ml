(* OpenSSL schedules the working values cyclically in X20..X27. A scratch
   register carries b XOR c across each round to implement Majority. *)
let sha512_scalar_state = new_definition
 `sha512_scalar_state ra rb rc rd re rf rg rh
    ((a:int64,b:int64,c:int64,d:int64),(e:int64,f:int64,g:int64,h:int64)) (s:armstate) <=>
    read ra s = a /\ read rb s = b /\ read rc s = c /\ read rd s = d /\
    read re s = e /\ read rf s = f /\ read rg s = g /\ read rh s = h`;;
let sha512_scalar_cache = new_definition
 `sha512_scalar_cache ((a:int64,b:int64,c:int64,d:int64),(e:int64,f:int64,g:int64,h:int64)) =
    word_xor b c`;;

let sha512_scalar_rors = map (fun k ->
  CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[DIMINDEX_64]
   (ISPECL [`x:int64`;mk_small_numeral k] WORD_SUBWORD_JOIN_SELF))) [1;14;19;28];;

let SHA512_SCALAR_LOGIC = prove
 (`(!e f g. word_or (word_and f e) (word_and g (word_not e)) = sha512_ch_word e f g) /\
   (!a b c. word_xor (word_and (word_xor b c) (word_xor a b)) b = sha512_maj_word a b c) /\
   (!e. word_xor (word_ror e 14) (word_ror (word_xor e (word_ror e 23)) 18) = sha512_sigma1 e) /\
   (!a. word_xor (word_ror a 28) (word_ror (word_xor a (word_ror a 5)) 34) = sha512_sigma0 a) /\
   (!e. word_xor (word_xor (word_ror e 14) (word_ror e 18)) (word_ror e 41) = sha512_sigma1 e) /\
   (!a. word_xor (word_xor (word_ror a 28) (word_ror a 34)) (word_ror a 39) = sha512_sigma0 a) /\
   (!u. word_xor (word_xor (word_ror u 1) (word_ror u 8)) (word_ushr u 7) = sha512_small0 u) /\
   (!v. word_xor (word_xor (word_ror v 19) (word_ror v 61)) (word_ushr v 6) = sha512_small1 v)`,
  REWRITE_TAC[sha512_ch_word;sha512_maj_word;sha512_sigma0;sha512_sigma1;sha512_small0;sha512_small1] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let client_sha512_scalar_mc = define_word_list "client_sha512_scalar_mc"
  (term_of_bytes (load_file(Sys.getenv "ZDR_CLIENT_SHA512_DISPATCH")));;
let scalar_dispatch_size = CONV_RULE (RAND_CONV LENGTH_CONV)
  (AP_TERM `LENGTH:(byte list)->num` client_sha512_scalar_mc);;

let sha512_scalar_start i =
  if i<16 then el i [100;188;272;360;444;532;616;704;788;876;960;1052;1140;1232;1324;1416]
  else 1540+124*(i-16);;
let sha512_scalar_size i =
  if i<15 then el i [88;84;88;84;88;84;88;84;88;84;88;84;88;88;88]
  else 116;;

let sha512_scalar_prove_round i =
  let offset,length = sha512_scalar_start i,sha512_scalar_size i in
  let _,mc,exec = mk_sublist_of_mc ("sha512_scalar_round_"^string_of_int i)
    client_sha512_scalar_mc (mk_small_numeral offset,mk_small_numeral length) scalar_dispatch_size in
  let x i = mk_const("X"^string_of_int i,[]) in
  let xr = type_of `X0` in
  let state = `state:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let s = `s:armstate` in
  let value r t = vsubst [r,mk_var("reg",xr);t,`v:int64`] `read (reg:(armstate,int64)component) s = (v:int64)` in
  let get j = x(20+(8+j-(i mod 8)) mod 8) in
  let context rotation v =
    list_mk_comb(`sha512_scalar_state`,map (fun j->get((8+j-rotation) mod 8)) (0--7) @ [v;s]) in
  let m j = x((3+i+j+16) mod 16) in
  let key,carry = if i mod 2=0 then x 19,x 28 else x 28,x 19 in
  let result = mk_comb(mk_comb(mk_comb(`sha512_round_spec`,`k:int64`),`w:int64`),state) in
  let fetches_input = i<13 && i mod 2=0 in
  let stack_load = i=13 || i=14 in
  let move_pre =
    (if i<15 then [value (m 1) `raw_next:int64`] else []) @
    (if fetches_input then [`read X1 s = src`;`read (memory :> bytes64 src) s = raw2`;
       `read (memory :> bytes64(word_add src (word 8))) s = raw3`] else []) @
    (if stack_load then [`read SP s=sp`;`aligned 16 (sp:int64)`;
        vsubst [mk_small_numeral(if i=13 then 24 else 0),`off:num`]
          `read (memory :> bytes64(word_add sp (word off))) s = restored`] else []) in
  let move_post =
    (if i<15 then [value (m 1) `word_bytereverse raw_next:int64`] else []) @
    (if fetches_input then [value (m 2) `raw2:int64`;value (m 3) `raw3:int64`] else []) @
    (if fetches_input && i<12 then [`read X1 s=word_add src (word 16)`] else []) @
    (if stack_load then [value (x (if i=13 then 6 else 7)) `restored:int64`] else []) in
  let pre = [
    vsubst [lhs(concl mc),`code:byte list`] `aligned_bytes_loaded s (word pc) code`;
    `read PC s = word pc`;context 0 state;value key `k:int64`;value (m 0) `w:int64`;
    value carry (mk_comb(`sha512_scalar_cache`,state));
    `read X30 s = kp`;`read (memory :> bytes64 kp) s = next`] @
    move_pre @
    (if i<15 then [] else
       [value (m 1) `u0:int64`;value (m 2) `u1:int64`;
        value (m 10) `u9:int64`;value (m 15) `u14:int64`]) in
  let post = [
    vsubst [mk_small_numeral length,`len:num`] `read PC s = word(pc+len)`;
    context 1 result;value key (mk_comb(`sha512_scalar_cache`,result));
    value carry `next:int64`;`read X30 s = word_add kp (word 8)`] @
    move_post @ (if i<15 then [] else [value (m 1) `sha512_schedule_spec u0 u1 u9 u14`]) in
  let extra =
    if i<11 then [m 1;m 3] @ (if i mod 2=0 then [x 1;m 2] else [])
    else if i<15 then map x (el (i-11) [[6;15];[0;1;2;7];[1;6;8];[2;7;9]])
    else [m 1;m 6;m 7;m 8] in
  let changed = [`PC`;get 3;get 7;x 16;x 17;x 19;x 28;x 30] @ extra in
  let frame = vsubst [mk_list(changed,xr),`regs:((armstate,int64)component)list`]
     `MAYCHANGE (regs:((armstate,int64)component)list) ,, MAYCHANGE [events]` in
  let goal = list_mk_comb(`ensures arm`,[mk_abs(s,list_mk_conj pre);mk_abs(s,list_mk_conj post);frame]) in
  let theorem = prove(list_mk_forall(frees goal,goal),
    REWRITE_TAC[FORALL_PAIR_THM;sha512_round_spec;sha512_scalar_cache;sha512_scalar_state;
                LET_DEF;LET_END_DEF] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD_0] THEN ARM_SIM_TAC exec (1--(length / 4)) THEN
    REWRITE_TAC(sha512_scalar_rors @ [SHA512_SCALAR_LOGIC;sha512_schedule_spec;WORD_ADD_AC])) in
  theorem,ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_scalar_mc mc offset;;

let sha512_scalar_rounds = map sha512_scalar_prove_round (0--31);;
let CLIENT_SHA512_SCALAR_ROUNDS = end_itlist CONJ (map fst sha512_scalar_rounds);;
