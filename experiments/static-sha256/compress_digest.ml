(* Build a table of proved word identities at the 64 round boundaries.
   Entries are accelerators for symbolic execution. Every lookup returns a
   kernel equality whose left side is the expression actually encountered. *)
let sha256_xor_ac = WORD_BITWISE_RULE
 `word_xor x y = word_xor y x /\
  word_xor (word_xor x y) z = word_xor x (word_xor y z) /\
  word_xor x (word_xor y z) = word_xor y (word_xor x z)`;;
let sha256_ch_code = prove
 (`!x y z. sha256_ch x y z = word_or (word_and y x) (word_and z (word_not x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sha256_ch] THEN CONV_TAC WORD_BITWISE_RULE);;
let sha256_maj_code = prove
 (`!x y z. sha256_maj x y z = word_xor (word_and (word_xor z y) x) (word_and z y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sha256_maj] THEN CONV_TAC WORD_BITWISE_RULE);;
let sha256_word32 = prove
 (`!x:int32. word_zx (word_zx x:int64):int32 = x`,
  SIMP_TAC[WORD_ZX_ZX;DIMINDEX_32;DIMINDEX_64;ARITH]);;
let sha256_rors = map (fun i -> let n = mk_small_numeral i in
  let th = ISPECL [`x:int32`;n] WORD_SUBWORD_JOIN_SELF in
  GEN `x:int32` (REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[DIMINDEX_32] th)))) [2;6;7;17];;
let sha256_ac = PURE_REWRITE_CONV [WORD_ADD_AC;sha256_xor_ac;WORD_AND_SYM;WORD_OR_SYM];;
let sha256_cuts () =
  let cuts = Hashtbl.create 640 in
  let lookup tm = try Hashtbl.find cuts tm with Not_found -> failwith "cut" in
  let insert th =
    let th' = CONV_RULE (RAND_CONV sha256_ac) th in
    Hashtbl.replace cuts (rand(concl th')) (SYM th') in
  (* Use only associativity, commutativity and the proved rotation and width identities
     between cutpoints. The certificate consists of ordinary HOL theorems. *)
  let normalize = CACHE_CONV (DEPTH_CONV (FIRST_CONV
    [lookup;REWR_CONV sha256_word32;CHANGED_CONV (PURE_REWRITE_CONV sha256_rors);
     CHANGED_CONV sha256_ac])) in
  let msg = `msg:num->int32` in
  let w n = list_mk_comb(`sha256_w`,[msg;mk_small_numeral n]) in
  let constants = REWRITE_RULE[MAP] sha256_K in
  let state = ref (CONJUNCT1 sha256_work) in
  for i = 0 to 63 do
    let n = mk_small_numeral i in
    let wi = CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES])) (INST [n,`t:num`] sha256_w) in
    insert wi;
    if i >= 16 then (insert (ISPEC (w (i-2)) (GEN_ALL sha256_small1));
                     insert (ISPEC (w (i-15)) (GEN_ALL sha256_small0)));
    let left,right = dest_pair(rand(concl !state)) in
    let [a;b;c;_] = striplist dest_pair left and [e;f;g;_] = striplist dest_pair right in
    insert (ISPECL [a;b;c] sha256_maj_code);
    insert (ISPECL [e;f;g] sha256_ch_code);
    insert (ISPEC a (GEN_ALL sha256_big0)); insert (ISPEC e (GEN_ALL sha256_big1));
    let st = INST [n,`t:num`] (CONJUNCT2 sha256_work) in
    let st = CONV_RULE (LAND_CONV (RAND_CONV NUM_SUC_CONV)) st in
    let st = CONV_RULE (RAND_CONV (RAND_CONV (REWR_CONV !state) THENC PURE_REWRITE_CONV [constants] THENC
        DEPTH_CONV EL_CONV THENC PURE_REWRITE_CONV [sha256_step;LET_DEF;LET_END_DEF] THENC
        DEPTH_CONV (CHANGED_CONV GEN_BETA_CONV))) st in
    (* Each step shifts six old words. Name the two new words by projections
       of the mathematical round state to keep subsequent terms small. *)
    let project p = CONV_RULE (LAND_CONV BETA_CONV THENC
                               RAND_CONV (BETA_CONV THENC PURE_REWRITE_CONV [FST;SND]))
        (AP_TERM p st) in
    let anew = project `\s:((int32#int32#int32#int32)#(int32#int32#int32#int32)). FST(FST s)`
    and enew = project `\s:((int32#int32#int32#int32)#(int32#int32#int32#int32)). FST(SND s)` in
    insert anew; insert enew;
    state := CONV_RULE (RAND_CONV (PURE_ONCE_REWRITE_CONV [SYM anew;SYM enew])) st
  done;
  normalize,!state;;

let sha256_regs = new_definition
 `sha256_regs ((a,b,c,d),(e,f,g,h)) s <=>
    read X13 s = word_zx (a:int32) /\ read X15 s = word_zx (b:int32) /\
    read X14 s = word_zx (c:int32) /\ read X17 s = word_zx (d:int32) /\
    read X12 s = word_zx (e:int32) /\ read X10 s = word_zx (f:int32) /\
    read X9 s = word_zx (g:int32) /\ read X16 s = word_zx (h:int32)`;;
let sha256_reads = new_definition
 `sha256_reads block (msg:num->int32) s <=>
    !i. i < 16 ==> read (memory :> bytes32(word_add block (word(4*i)))) s = msg i`;;
let SHA256_READS_WORDS = CONV_RULE (BINDER_CONV (BINDER_CONV (BINDER_CONV
  (RAND_CONV (EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0]))))) sha256_reads;;
let CANDIDATE_SHA256_BLOCK_ROUND =
  let normalize,last = sha256_cuts() in
  let rule th =
    match concl th with
    | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),_) ->
        CONV_RULE (RAND_CONV normalize) th
    | _ -> th in
  let one i =
    ARM_SINGLE_STEP_TAC CANDIDATE_COMPRESS_EXEC ("s" ^ string_of_int i) THEN
    RULE_ASSUM_TAC rule in
  prove(vsubst [mk_abs(`sp:int64`,candidate_round_frame),`fr:int64->armstate->armstate->bool`]
    `!pc sp block stop iv msg. aligned 16 sp /\
      nonoverlapping (word pc,7880) (sp,176) /\ nonoverlapping (block,64) (sp,176)
      ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) candidate_compress_mc /\
             read PC s = word(pc+60) /\ read SP s = sp /\ read X1 s = block /\
             read (memory :> bytes64(word_add sp (word 8))) s = stop /\
             sha256_regs (sha256_work iv msg 0) s /\ sha256_reads block msg s)
        (\s. read PC s = word(pc+7824) /\ read X1 s = word_add block (word 64) /\
             (read ZF s <=> word_add block (word 64) = stop) /\
             sha256_regs (sha256_compress_block iv msg) s)
        (fr sp)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC (SHA256_READS_WORDS::(CONJUNCT1 sha256_work)::sha256_regs::
                 SOME_FLAGS::(!simulation_precanon_thms)) THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY one (1--1941) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ] THEN
    REWRITE_TAC[sha256_compress_block] THEN
    GEN_REWRITE_TAC (ONCE_DEPTH_CONV) [last] THEN
    REWRITE_TAC[sha256_feed;sha256_regs] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC (DEPTH_CONV (CHANGED_CONV sha256_ac)) THEN REWRITE_TAC[]);;

(* The chaining-state object is an array of eight little-endian uint32_t. *)
let sha256_state_at = new_definition
 `sha256_state_at obj ((a,b,c,d),(e,f,g,h)) s <=>
    read (memory :> bytes32 obj) s = (a:int32) /\
    read (memory :> bytes32(word_add obj (word 4))) s = b /\
    read (memory :> bytes32(word_add obj (word 8))) s = c /\
    read (memory :> bytes32(word_add obj (word 12))) s = d /\
    read (memory :> bytes32(word_add obj (word 16))) s = e /\
    read (memory :> bytes32(word_add obj (word 20))) s = f /\
    read (memory :> bytes32(word_add obj (word 24))) s = g /\
    read (memory :> bytes32(word_add obj (word 28))) s = h`;;
let sha256_tuple_shape =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM (ISPEC tm PAIR) in
      let l,r = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand l),expand r))
    else REFL tm in
  expand `v:(int32#int32#int32#int32)#(int32#int32#int32#int32)`;;
let sha256_fields pred def =
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV [def]))
    (AP_THM (AP_TERM pred sha256_tuple_shape) `s:armstate`);;
let SHA256_REG_FIELDS = sha256_fields `sha256_regs` sha256_regs;;
let SHA256_MEM_FIELDS = sha256_fields `sha256_state_at obj` sha256_state_at;;
let CANDIDATE_SHA256_COMPRESS_ONE_BLOCK = prove
 (`!pc sp obj data lr iv msg.
    aligned 16 sp /\ nonoverlapping (word pc,7880) (sp,176) /\
    nonoverlapping (word pc,7880) (obj,32) /\ nonoverlapping (obj,32) (sp,176) /\
    nonoverlapping (data,64) (sp,176)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_compress_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 176) /\
           C_ARGUMENTS [obj;data;word 1] s /\ read X30 s = lr /\
           sha256_state_at obj (sha256_work iv msg 0) s /\ sha256_reads data msg s)
      (\s. read PC s = lr /\ sha256_state_at obj (sha256_compress_block iv msg) s)
      (MAYCHANGE [X18] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,32); memory :> bytes(sp,176)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC(C_ARGUMENTS::(CONJUNCT1 sha256_work)::SHA256_MEM_FIELDS::FST::SND::
      SHA256_READS_WORDS::candidate_compress_abi) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c)
     [`X19`;`X20`;`X21`;`X22`;`X23`;`X24`;`X25`;`X26`;`X27`;`X28`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_COMPRESS_EXEC (1--15) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`data:int64`;`word_add data (word 64):int64`;
                `iv:num->int32`;`msg:num->int32`] CANDIDATE_SHA256_BLOCK_ROUND) THEN
  ASM_REWRITE_TAC[CONJUNCT1 sha256_work;SHA256_REG_FIELDS;FST;SND;SHA256_READS_WORDS;SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC CANDIDATE_COMPRESS_EXEC "s16" THEN
  ARM_STEPS_TAC CANDIDATE_COMPRESS_EXEC (17--30) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[sha256_word32]);;
