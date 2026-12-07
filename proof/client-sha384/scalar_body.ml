let sha512_scalar_work = new_recursive_definition num_RECURSION
 `(sha512_scalar_work (k:num->int64) msg initial 0 = initial) /\
  (sha512_scalar_work k msg initial (SUC n) =
      sha512_round_spec (k n) (sha512_message_word msg n) (sha512_scalar_work k msg initial n))`;;

let SHA512_SCALAR_PAIR_WORK = prove
 (`!n k msg initial. sha512_scalar_work k msg initial (2*n) = sha512_pair_work k msg initial n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES;sha512_scalar_work;sha512_pair_work];
    ASM_REWRITE_TAC[ARITH_RULE `2*SUC n=SUC(SUC(2*n))`;sha512_scalar_work;sha512_pair_work] THEN
    REWRITE_TAC[ARITH_RULE `SUC(2*n)=2*n+1`]] );;

(* Hold the input and constant table as whole memory regions across the scratch-slot
   writes. Each native load projects a 64-bit word from its unchanged region. *)
let sha512_word_at = new_definition `sha512_word_at v off=word(v DIV 2 EXP(8*off)):int64`;;
let SHA512_READ_WORD_SLICE = prove
 (`!a off n s. off+8<=n ==>
   read (memory :> bytes64(word_add a (word off))) s =
   sha512_word_at (read (memory :> bytes(a,n)) s) off`,
  REWRITE_TAC[sha512_word_at] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[BYTES64_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;VAL_WORD;DIMINDEX_64;ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[READ_BYTES_DIV;
    GSYM(ARITH_RULE `2 EXP (8*8)=18446744073709551616`);READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `a+8<=n ==> MIN (n-a) 8=8`]);;
let SHA512_SCALAR_REGISTER_READS = prove
 (`!state s. sha512_scalar_state ra rb rc rd re rf rg rh state s <=>
   read ra s = FST(FST state) /\ read rb s = FST(SND(FST state)) /\
   read rc s = FST(SND(SND(FST state))) /\ read rd s = SND(SND(SND(FST state))) /\
   read re s = FST(SND state) /\ read rf s = FST(SND(SND state)) /\
   read rg s = FST(SND(SND(SND state))) /\ read rh s = SND(SND(SND(SND state)))`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_scalar_state;FST;SND]);;

let sha512_scalar_sequence count =
  let num = mk_small_numeral in
  let fn name n = mk_comb(name,num n) in
  let k n = fn `k:num->int64` n and msg n = fn `msg:num->int64` n in
  let w n = if n<16 then msg n else fn `sha512_message_word msg` n in
  let work n = fn `sha512_scalar_work k msg initial` n in
  let address p n = if n=0 then p else vsubst [p,`p:int64`;num n,`n:num`] `word_add p (word n):int64` in
  let at n = mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),num n) in
  let register phase j = mk_const("X"^string_of_int(20+(8+j-(phase mod 8)) mod 8),[]) in
  let raw n = mk_comb(`word_bytereverse:int64->int64`,msg n) in
  let initial_words = map (fun i -> CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES]))
        (INST[num i,`t:num`]sha512_message_word)) (0--15) in
  let normalize th = CONV_RULE NUM_REDUCE_CONV
    (REWRITE_RULE[GSYM ADD_ASSOC;WORD_ADD_ASSOC_CONSTS;WORD_ADD_0] th) in
  let prefetched t = if t=79 then `word 0:int64` else k(t+1) in
  let phase t = if t<16 then t else 16 + t mod 16 in
  let exit_offset = if count=80 then 3520 else sha512_scalar_start(phase count) in
  let need = `aligned 16 (sp:int64) /\ nonoverlapping (sp,32) (word pc,3640) /\
       nonoverlapping (sp,32) (src,128) /\ nonoverlapping (sp,32) (kp,648) /\
       ~(k 32 = word 0:int64) /\ ~(k 48 = word 0:int64) /\ ~(k 64 = word 0:int64)` in
  let pre = `\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_mc /\ read PC s=word(pc+100) /\
       read X1 s=word_add src (word 16) /\ read X30 s=word_add kp (word 8) /\ read SP s=sp /\
       sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 initial s /\
       read X19 s=k 0 /\ read X28 s=sha512_scalar_cache initial /\ read X3 s=msg 0 /\
       read X4 s=word_bytereverse(msg 1) /\
       (!j. j<16 ==> read (memory :> bytes64(word_add src (word(8*j)))) s = word_bytereverse(msg j)) /\
       (!j. j<80 ==> read (memory :> bytes64(word_add kp (word(8*j)))) s = k j) /\
       read (memory :> bytes64(word_add kp (word 640))) s = word 0` in
  let state = list_mk_comb(`sha512_scalar_state`,map (register count) (0--7) @ [work count;`s:armstate`]) in
  let post = mk_abs(`s:armstate`,list_mk_conj [
    vsubst [at exit_offset,`p:num`] `read PC s=word p`;
    vsubst [address `kp:int64` (8*(count+1)),`p:int64`] `read X30 s=p`;state]) in
  let frame = `MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;
       X16;X17;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
       MAYCHANGE [memory :> bytes(sp,32)] ,, MAYCHANGE [events]` in
  let goal = mk_imp(need,list_mk_comb(`ensures arm`,[pre;post;frame])) in
  let specialize th vals = INST (mapfilter (fun (name,v)->v,find (fun a->fst(dest_var a)=name) (frees(concl th))) vals) th in
  let use th vals = normalize(specialize (SPEC_ALL th) vals) in
  let precondition label rules = W(fun (_,goal) ->
    if name_of(fst(strip_comb goal))="eventually" then ALL_TAC else
    ASM_SIMP_TAC rules THEN W(fun (_,remaining) ->
      failwith ("Unresolved scalar " ^ label ^ ": " ^ string_of_term remaining))) in
  let step th label = MP_TAC th THEN ARM_BIGSTEP_TAC (scalar_dispatch_size,[||]) label in
  let slice p size off st =
    REWRITE_RULE[WORD_ADD_0] (CONV_RULE NUM_REDUCE_CONV
      (SPECL [p;num off;num size;st] SHA512_READ_WORD_SLICE)) in
  let src=`src:int64` and kp=`kp:int64` and s0=`s0:armstate` in
  let kt=`read (memory :> bytes(kp,648)) s0 = table`
  and inp=`read (memory :> bytes(src,128)) s0 = input` in
  let freeze p total eq old =
    let _,b=dest_forall(concl old) in let n=dest_small_numeral(rand(fst(dest_imp b))) in
    MAP_EVERY(fun i->
       let read=REWRITE_RULE[ASSUME eq](slice p total (8*i) s0) in
       ASSUME_TAC(TRANS (SYM read) (REWRITE_RULE[WORD_ADD_0](normalize(SPEC(num i) old))))) (0--(n-1)) in
  let snapshot =
    ABBREV_TAC `table=read (memory :> bytes(kp,648)) s0` THEN
    ABBREV_TAC `input=read (memory :> bytes(src,128)) s0` THEN
    FIRST_ASSUM (fun th ->
      if not (is_forall(concl th)) || not (vfree_in kp (concl th)) then failwith "table" else freeze kp 648 kt th) THEN
    FIRST_ASSUM (fun th ->
      if not (is_forall(concl th)) || not (vfree_in src (concl th)) then failwith "input" else freeze src 128 inp th) THEN
    ASSUME_TAC(TRANS (SYM(REWRITE_RULE[ASSUME kt](slice kp 648 640 s0)))
       (ASSUME `read (memory :> bytes64(word_add kp (word 640))) s0=word 0`)) in
  let views t = map (fun (p,n,off)->GEN `s:armstate` (slice p n off `s:armstate`))
    ((kp,648,8*(t+1))::(if t<13 && t mod 2=0 then
         [src,128,8*(t+2);src,128,8*(t+3)] else [])) in
  let spill i t =
    let move,loaded=el(i-10) sha512_scalar_spills in
    let old = w(t-7) in
    let args=["pc",at(sha512_scalar_start i+sha512_scalar_size i);"sp",`sp:int64`;"old",old] @
        (if i<15 then [] else ["saved",w(t-10)]) in
    RULE_ASSUM_TAC(REWRITE_RULE[SHA512_SCALAR_REGISTER_READS]) THEN
    MP_TAC(use move args) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
    ARM_BIGSTEP_TAC (scalar_dispatch_size,[||]) ("p"^string_of_int t) THEN
    precondition ("spill "^string_of_int t) [loaded] in
  let branch t =
    let branch = use CLIENT_SHA512_SCALAR_LOOP ["pc",at 3516;"k",prefetched t] in
    let th = REWRITE_RULE[WORD_RULE `word_sub (word(pc+3516)) (word 1984) = word(pc+1532):int64`;
                          ARITH_RULE `(pc+3516)+4=pc+3520`] branch in
    RULE_ASSUM_TAC(REWRITE_RULE[SHA512_SCALAR_REGISTER_READS]) THEN
    MP_TAC th THEN ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC (scalar_dispatch_size,[||]) ("b"^string_of_int t) THEN
    precondition ("branch "^string_of_int t) [SCALAR_LOOP_LOADED] in
  let round t =
    let i=phase t and schedule=t>=15 in
    let transfer,loaded=el i sha512_scalar_rounds in
    let args=["pc",at(sha512_scalar_start i);"state",work t;"k",k t;"w",w t;
      "kp",address `kp:int64` (8*(t+1));"next",prefetched t] @
      (if t<15 then ["raw_next",raw(t+1)] else []) @
      (if t<13 && t mod 2=0 then ["src",address `src:int64` (8*(t+2));"raw2",raw(t+2);"raw3",raw(t+3)] else []) @
      (if t=13 || t=14 then ["sp",`sp:int64`;"restored",w(t-10)] else []) @
      (if schedule then ["u0",w(t-15);"u1",w(t-14);"u9",w(t-6);"u14",w(t-1)] else []) in
    let rec_step = REWRITE_RULE initial_words (normalize(INST[num t,`n:num`] (CONJUNCT2 sha512_scalar_work))) in
    let sched = if schedule then
      [SYM(REWRITE_RULE initial_words (CONV_RULE (RAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES]))
          (INST[num(t+1),`t:num`]sha512_message_word)))] else [] in
    let result=PURE_REWRITE_RULE(SYM rec_step::sched)(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE](use transfer args)) in
    RULE_ASSUM_TAC(REWRITE_RULE[SHA512_SCALAR_REGISTER_READS]) THEN
    step result ("r"^string_of_int t) THEN precondition ("round "^string_of_int t) (views t @[loaded;CONJUNCT1 sha512_scalar_work;SHA512_SCALAR_REGISTER_READS]) THEN
    (if i=31 then branch t THEN (if t=79 then ALL_TAC else spill 15 t)
     else if i>=10 then spill i t else ALL_TAC) in
  prove(list_mk_forall(frees goal,goal),REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    snapshot THEN MAP_EVERY round (0--(count-1)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SHA512_SCALAR_REGISTER_READS]);;

let CLIENT_SHA512_SCALAR_80_ROUNDS = sha512_scalar_sequence 80;;
