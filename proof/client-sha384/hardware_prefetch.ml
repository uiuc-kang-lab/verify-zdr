(* Each of the last eight physical round pairs simultaneously consumes two
   words of the current schedule and byte-reverses two words of the next
   block into the reused vector register. *)
let sha512_hw_next_pair i =
  let old, _ = el i sha512_hardware_pairs in
  let old_code = mk_const("sha512_round_pair_" ^ string_of_int i,[]) in
  let offset = 1632 + 44*(i-32) in
  let mc,exec,loaded=sha512_hw_slice ("sha512_hw_next_pair_"^string_of_int i) offset 44 in
  let h,args=strip_comb (subst [lhs(concl mc),old_code] (concl(SPEC_ALL old))) in
  let st,pre=dest_abs(el 1 args) and _,post=dest_abs(el 2 args) in
  let reg=mk_const("Q"^string_of_int(16+i-32),[]) in
  let entry=subst[st,`s:armstate`]
     `read (memory :> bytes128 src) s =
        sha512_pair (word_bytereverse fetched0) (word_bytereverse fetched1)` in
  let leave=vsubst[st,`s:armstate`;reg,`r:(armstate,int128)component`]
     `read (r:(armstate,int128)component) (s:armstate)=sha512_pair fetched0 fetched1` in
  let goal=list_mk_comb(h,[hd args;mk_abs(st,mk_conj(pre,entry));
      mk_abs(st,mk_conj(post,leave));el 3 args]) in
  let proof=prove(list_mk_forall(frees goal,goal),
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[sha512_registers;sha512_round_spec;LET_DEF;LET_END_DEF] THEN
    ARM_SIM_TAC exec (1--11) THEN
    REWRITE_TAC[SHA512_HW_REV_PAIR;WORD_BYTEREVERSE_BYTEREVERSE;SHA512_ADD_PAIR;
                SHA512_PAIR_VIEWS;sha512h;sha512h2;LET_DEF;LET_END_DEF;GSYM sha512_pair] THEN
    REWRITE_TAC[SHA512_ADD_PAIR;SHA512_PAIR_VIEWS;sha512_sigma0;sha512_sigma1;sha512_ch_word;
                sha512_maj_word;WORD_ADD_AC;sha512_xor_ac;WORD_AND_SYM] THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[sha512_pair] THEN CONV_TAC WORD_BLAST) in
  proof,loaded;;

let sha512_hw_next_pairs=map sha512_hw_next_pair (32--39);;

let sha512_checked_next_rounds count =
  let num = mk_small_numeral in
  let at fn n = mk_comb(fn,num n) in
  let w n = at `sha512_message_word msg` n in
  let k n = at `k:num->int64` n in
  let state n = at `sha512_pair_work k msg initial` n in
  let pair a b = mk_comb(mk_comb(`sha512_pair`,a),b) in
  let address ptr off = if off=0 then ptr else vsubst [ptr,`p:int64`;num off,`n:num`]
    `word_add p (word n):int64` in
  let pc n = mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),num n) in
  let mutable_input i = address `src:int64` (16 * max 0 (i-32)) in
  let offset i = 96 + min i 32 * 48 + max 0 (i-32) * 44 in
  let normalize th = CONV_RULE NUM_REDUCE_CONV
    (REWRITE_RULE[GSYM ADD_ASSOC;WORD_ADD_ASSOC_CONSTS;WORD_ADD_0] th) in
  let initial_words = map (fun i -> vsubst
    [mk_const("Q" ^ string_of_int(16+i),[]),`q:(armstate,int128)component`;
     pair (w(2*i)) (w(2*i+1)),`v:int128`] `read (q:(armstate,int128)component) (s:armstate) = (v:int128)`) (0--7) in
  let next = `incoming:num->int64` in
  let nextword j=at next j in
  let incoming i = pair (mk_comb(`word_bytereverse:int64->int64`,nextword(2*i)))
    (mk_comb(`word_bytereverse:int64->int64`,nextword(2*i+1))) in
  let pre = list_mk_conj
   ([`aligned_bytes_loaded s (word pc) client_sha512_hardware_mc`;
     `read PC s = word(pc+96)`;`read X1 s = src`;`read X3 s = word_add kp (word 16)`;
     `sha512_registers Q0 Q1 Q2 Q3 initial s`;
     `read Q24 s = sha512_pair (k 0) (k 1)`;
     `!j. j < 40 ==> read (memory :> bytes128(word_add kp (word(16*j)))) s =
                   sha512_pair (k(2*j)) (k(2*j+1))`] @ initial_words @
    (map(fun i->vsubst [address `src:int64` (16*i),`p:int64`;incoming i,`data:int128`]
      `read (memory :> bytes128 p) s=data`) (0--7))) in
  let rec lanes i (a,b,c,d,e) =
    if i=0 then a,b,c,d else lanes (i-1) (d,a,e,c,b) in
  let a,b,c,d = lanes count (0,1,2,3,4) in
  let qr i = mk_const("Q" ^ string_of_int i,[]) in
  let done_regs = list_mk_comb(`sha512_registers:(armstate,int128)component->
      (armstate,int128)component->(armstate,int128)component->(armstate,int128)component->
      (int64#int64#int64#int64)#(int64#int64#int64#int64)->armstate->bool`,
      [qr a;qr b;qr c;qr d;state count;`s:armstate`]) in
  let post = list_mk_conj ([vsubst [pc(offset count),`n:num`] `read PC s = word n`;
      vsubst [mutable_input count,`x:int64`] `read X1 s = x`;
      vsubst [address `kp:int64` (if count=40 then 0 else 16*(count+1)),`x:int64`] `read X3 s = x`;
      done_regs] @ (map(fun i->vsubst [qr(16+i),`r:(armstate,int128)component`;
         pair (nextword(2*i)) (nextword(2*i+1)),`data:int128`] `read (r:(armstate,int128)component) (s:armstate)=data`)
         (0--(count-33)))) in
  let s = `s:armstate` in
  let goal = vsubst [mk_abs(s,pre),`P:armstate->bool`;mk_abs(s,post),`Q:armstate->bool`]
    `ensures arm P Q
       (MAYCHANGE [PC;X1;X3] ,,
        MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25] ,,
        MAYCHANGE [events])` in
  let all_consts = FIRST_X_ASSUM(fun th ->
    let j,_ = dest_forall(concl th) in if j <> `j:num` then failwith "constant table" else
    MAP_EVERY (fun i -> ASSUME_TAC(normalize(SPEC(num i) th))) (1--39)) in
  let do_pair i =
    let transfer,loaded=if i<32 then el i sha512_hardware_pairs
                        else el (i-32) sha512_hw_next_pairs in
    let j=2*i in
    let args = [pc(offset i);address `kp:int64` (16*(i+1))] @
      (if i=39 then [] else [pair (k(j+2)) (k(j+3))]) @
      (if i<32 then [] else [mutable_input i]) @
      [state i;k j;k(j+1);w j;w(j+1)] @
      (if i<32 then map (fun delta -> w(j+delta)) [2;3;8;9;10;11;14;15] else []) in
    let round = normalize (INST [num i,`t:num`] (CONJUNCT2 sha512_pair_work)) in
    let expand_word n = SYM(CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES]))
        (INST [num n,`t:num`] sha512_message_word)) in
    let rewrites = SYM round :: (if i<32 then map expand_word [j+16;j+17] else []) in
    let native = if i<32 then SPECL args transfer else
      let vars=fst(strip_forall(concl(fst(el i sha512_hardware_pairs)))) in
      let bindings=zip args vars @ [nextword(j-64),`fetched0:int64`;nextword(j-63),`fetched1:int64`] in
      INST bindings (SPEC_ALL transfer) in
    let step=PURE_REWRITE_RULE rewrites (normalize native) in
    MP_TAC step THEN ARM_BIGSTEP_TAC (sha512_hardware_size,[||]) ("s" ^ string_of_int(i+1)) THEN
    W(fun (_,g)->if name_of(fst(strip_comb g))="eventually" then ALL_TAC else ASM_SIMP_TAC[loaded;CONJUNCT1 sha512_pair_work] THEN W(fun (_,h)->failwith ("round pair "^string_of_int i^": "^string_of_term h))) in
  GEN_ALL (prove(goal,
    ENSURES_INIT_TAC "s0" THEN all_consts THEN MAP_EVERY do_pair (0--(count-1)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y = x:int64`]));;

let SHA512_HW_PIPELINED_ROUNDS=sha512_checked_next_rounds 40;;
