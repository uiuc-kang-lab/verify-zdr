(* Enter the cached path only when the existing block or remaining counter
   space covers the requested length. The cursor is the saved byte at +128. *)
let CANDIDATE_CHACHA20_STREAM_CACHE_ENTRY = prove
 (`!pc sp core dst len c ctr lr.
   aligned 16 sp /\ 0 < val(c:byte) /\ val c < 64 /\
   (val(len:int64) <= val(word_sub (word 64) (word_zx c):int64) \/
    val(word_ushr (word_add (word_sub len (word_sub (word 64) (word_zx c))) (word 63)) 6)
      <= val(word_zx(word_not ctr:int32):int64)) /\
   nonoverlapping (sp,96) (core,129) /\ nonoverlapping (sp,96) (word pc,908)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) stream_tail_apply_mc /\ read PC s = word pc /\
         read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=len /\ read X30 s=lr /\
         read (memory :> bytes32(word_add core (word 48))) s=ctr /\ read (memory :> bytes8(word_add core (word 128))) s=c)
    (\s. read PC s=word(pc+80) /\ read SP s=sp /\ read X19 s=core /\ read X20 s=dst /\
         read X21 s=len /\ read X8 s=word_zx c /\ read (memory :> bytes64(word_add sp (word 40))) s=lr)
    (MAYCHANGE [PC;SP;X8;X9;X10;X19;X20;X21;X29] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,96)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(word_zx(c:byte):int32 = word 0)` ASSUME_TAC THENL
    [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0] THEN ASM_SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASSUME_TAC (prove(`word_zx(word_zx(c:byte):int32):int64 = word_zx c`,CONV_TAC WORD_BLAST)) THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC (1--13) THEN
  SUBGOAL_THEN `read PC s13 = word(pc+52)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD_ZX_GEN;DIMINDEX_64;DIMINDEX_32;MOD_LT;
      ARITH_RULE `n<64 ==> n<2 EXP 64`;ARITH_RULE `n<64 ==> n<2 EXP 32`;ARITH_RULE `0<n ==> ~(n=0)`];ALL_TAC] THEN
  ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC (14--17) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[prove(`!x y:int64. ~(val y <= val x /\ ~(val(word_sub x y)=0)) <=> val x <= val y`,
    REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_EQ_0;GSYM VAL_EQ] THEN ARITH_TAC);
    prove(`!x:int32. word_zx(word_zx x:int64):int32=x`,GEN_TAC THEN CONV_TAC WORD_BLAST)]) THEN
  ASM_CASES_TAC `val (len:int64) <= val(word_sub (word 64) (word_zx (c:byte)):int64)` THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `read PC s17=word(pc+68)` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `val(word_ushr (word_add (word_sub len (word_sub (word 64) (word_zx (c:byte)))) (word 63):int64) 6)
        <= val(word_zx(word_not ctr:int32):int64)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC (18--20) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let CHACHA20_CACHE_COUNTER_SPACE = prove
 (`!n c ctr. val(c:byte)<64 /\ n<2 EXP 63 /\
      (n-(64-val c)+63) DIV 64 <= 2 EXP 32-1-val(ctr:int32)
    ==> val(word n:int64) <= val(word_sub (word 64) (word_zx c):int64) \/
      val(word_ushr (word_add (word_sub (word n) (word_sub (word 64) (word_zx c))) (word 63):int64) 6)
        <= val(word_zx(word_not ctr):int64)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word 64) (word_zx (c:byte)):int64 = word(64-val c)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[word_zx;WORD_SUB;ARITH_RULE `c<64 ==> c<=64`];ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64)=n /\ val(word(64-val(c:byte)):int64)=64-val c` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `n <= 64-val(c:byte)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_sub (word n) (word(64-val(c:byte))):int64 = word(n-(64-val c))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB;ARITH_RULE `~(n<=r) ==> r<=n`];ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_USHR;GSYM WORD_ADD;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<2 EXP 63 ==> n-r+63<2 EXP 64`;VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH;VAL_WORD_NOT] THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 EXP 6=64`;ARITH_RULE `4294967295 = 2 EXP 32-1`]);;

let CANDIDATE_CHACHA20_STREAM_CACHE_ENTRY_BOUNDED =
  let n=`n:num` in
  let original=SPECL [`pc:num`;`sp:int64`;`core:int64`;`dst:int64`;`word n:int64`;`c:byte`;`ctr:int32`;`lr:int64`]
    CANDIDATE_CHACHA20_STREAM_CACHE_ENTRY in
  let _,post=dest_imp(concl original) in
  let guard=`aligned 16 (sp:int64) /\ 0<val(c:byte) /\ val c<64 /\ n<2 EXP 63 /\
      (n-(64-val c)+63) DIV 64 <= 2 EXP 32-1-val(ctr:int32) /\
      nonoverlapping (sp,96) (core:int64,129) /\ nonoverlapping (sp,96) (word pc,908)` in
  GEN_ALL(prove(mk_imp(guard,post),STRIP_TAC THEN MATCH_MP_TAC original THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CHACHA20_CACHE_COUNTER_SPACE THEN ASM_REWRITE_TAC[]));;

(* Both cache branches use scalar, four-byte or paired vector loads according
   to the public length. Verify each finite route symbolically over the data. *)
let chacha20_cache_step_to destination =
  let rec step index (assumptions,goal as current) =
    let pc = mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,`PC`),rand goal) in
    let pc_value = find (fun th -> is_eq(concl th) && lhs(concl th) = pc) (map snd assumptions) in
    if rhs(concl pc_value) = destination then ALL_TAC current
    else if index > 180 then failwith "ChaCha cached prefix did not reach the requested instruction"
    else (ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC [index] THEN step (index+1)) current in
  step 1;;

let chacha20_cache_xor_result =
  MAP_EVERY MEMORY_SPLIT_TAC [0;1;2;3;4] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_SUBWORD_XOR] THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;;

let chacha20_cache_fixed spec index count =
  let variables,body = strip_forall spec in
  list_mk_forall(filter ((<>) index) variables,vsubst[mk_small_numeral count,index] body);;

let chacha20_cache_word n = mk_comb(`word:num->int64`,mk_small_numeral n);;
let chacha20_cache_add = mk_binop `word_add:int64->int64->int64`;;
let chacha20_cache_offset p n = if n=0 then p else chacha20_cache_add p (chacha20_cache_word n);;

(* Consume the last k bytes of the saved ChaCha block. X21 may describe a
   longer buffer, so only the first k destination bytes belong to this frame. *)
let chacha20_cached_cross_spec =
 `!pc core dst len k plain key.
    k <= val (len:int64) /\ nonoverlapping (dst,k) (word pc,908) /\
    nonoverlapping (dst,k) (core,129)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) stream_tail_apply_mc /\ read PC s = word(pc+80) /\
          read X19 s = core /\ read X20 s = dst /\ read X21 s = len /\ read X8 s = word(64-k) /\
          chacha20_stream_bytes dst k plain s /\ chacha20_stream_bytes (word_add core (word(128-k))) k key s)
     (\s. read PC s = word(pc+392) /\ read X19 s = core /\ read X20 s = word_add dst (word k) /\
          read X21 s = word_sub len (word k) /\ chacha20_stream_bytes dst k (\j. word_xor (plain j) (key j)) s)
     (MAYCHANGE [PC;X8;X9;X10;X11;X12;X13;X14;X15;X20;X21] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(dst,k)])`;;

let chacha20_cached_cross_case k =
  let at = chacha20_cache_offset and word64 = chacha20_cache_word in
  let goal = chacha20_cache_fixed chacha20_cached_cross_spec `k:num` k in
  let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[WORD_ADD_0;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] th) in
  let merge size off core =
    let addr = if core then at `core:int64` (128-k+off) else at `dst:int64` off in
    let ty = if size=4 then `read (memory :> bytes128 a) s0` else `read (memory :> bytes64 a) s0` in
    MP_TAC (normalize (READ_MEMORY_MERGE_CONV size (vsubst[addr,`a:int64`] ty))) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC in
  let chunks=List.init (k/32*2) (fun j->4,16*j) @ List.init (k mod 32/8) (fun j->3,32*(k/32)+8*j) in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_stream_bytes;SOME_FLAGS] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun i -> let d=word64 i in
      MAP_EVERY (fun base -> ASSUME_TAC(WORD_RULE(mk_eq(mk_binop `word_add:int64->int64->int64` d base,at base i))))
        [`core:int64`;`dst:int64`]) (setify [0;32*(k/32);8*(k/8)])
    THEN MAP_EVERY (fun (width,offset) -> merge width offset true THEN merge width offset false) chunks THEN
    chacha20_cache_step_to `word(pc+392):int64` THEN chacha20_cache_xor_result);;


let CANDIDATE_CHACHA20_CACHED_TO_BULK =
  let index=`k:num` in
  let vars,body=strip_forall chacha20_cached_cross_spec in
  let claim=list_mk_forall(filter ((<>) index) vars,body) in
  let target=mk_forall(index,mk_imp(`k<64`,mk_imp(`0<k`,claim))) in
  let cases = map (CONV_RULE NUM_REDUCE_CONV o chacha20_cached_cross_case) (1--63) in
  prove(target,CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST(map MATCH_ACCEPT_TAC cases));;

(* A short operation never exhausts the current block. Its cursor is kept in
   X8 until the shared cursor update at +876. *)
let chacha20_cached_fit_spec =
 `!pc core dst cache cursor n plain key.
    cache = word_add (word_add core cursor) (word 64) /\ n < val (word_sub (word 64) cursor:int64) /\
    nonoverlapping (dst,n) (word pc,908) /\
    nonoverlapping (dst,n) (cache,n)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) stream_tail_apply_mc /\ read PC s = word(pc+80) /\
          read X19 s = core /\ read X20 s = dst /\ read X21 s = word n /\ read X8 s = cursor /\
          chacha20_stream_bytes dst n plain s /\ chacha20_stream_bytes cache n key s)
     (\s. read PC s = word(pc+876) /\ read X19 s = core /\ read X20 s = dst /\
          read X21 s = word n /\ read X8 s = cursor /\ chacha20_stream_bytes dst n (\j. word_xor (plain j) (key j)) s)
     (MAYCHANGE [PC;X9;X10;X11;X12;X13] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(dst,n)])`;;

let chacha20_cached_fit_case n =
  let at = chacha20_cache_offset and word64 = chacha20_cache_word in
  let add = chacha20_cache_add and num = mk_small_numeral in
  let goal = chacha20_cache_fixed chacha20_cached_fit_spec `n:num` n in
  let core=`core:int64` and cursor=`cursor:int64` in
  let keybase=add core cursor in
  let offsets=prove(`!a i j. word_add (word_add (a:int64) (word i)) (word j) = word_add a (word(i+j))`,
     REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD;WORD_ADD_ASSOC]) in
  let addr_eq t u=if t=u then ALL_TAC else ASSUME_TAC(WORD_RULE(mk_eq(t,u))) in
  let cache_eq i =
    let off=at `cache:int64` i in
    let actual=at keybase (64+i) in
    SUBGOAL_THEN (mk_eq(actual,off)) ASSUME_TAC THENL
      [ONCE_REWRITE_TAC[ASSUME `cache = word_add (word_add core cursor) (word 64):int64`] THEN CONV_TAC WORD_RULE;ALL_TAC] in
  (* Canonicalize the native additions around each vector and scalar tail. *)
  let reorganize i = let d=word64 i and target=at keybase i in
    addr_eq (add d core) (at core i) THEN addr_eq (add d cursor) (at cursor i) THEN
    addr_eq (add (at core i) cursor) target THEN addr_eq (add (at cursor i) core) target THEN
    addr_eq (add (add d core) cursor) target THEN addr_eq (add (add d cursor) core) target THEN
    addr_eq (add cursor (at core i)) target THEN addr_eq (add core (at cursor i)) target in
  let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[WORD_ADD_0;offsets] th) in
  let merge size off core =
    let addr = if core then at `cache:int64` off else at `dst:int64` off in
    let ty = if size=3 then `read (memory :> bytes64 a) s0` else `read (memory :> bytes32 a) s0` in
    MP_TAC (normalize (READ_MEMORY_MERGE_CONV size (vsubst[addr,`a:int64`] ty))) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC in
  let chunks=List.init (n/16*2) (fun j->3,8*j) @ List.init (n mod 16/4) (fun j->2,16*(n/16)+4*j) in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_stream_bytes;SOME_FLAGS] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
    REWRITE_TAC[offsets] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cache_address") STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN (vsubst[num n,`n:num`] `~(val(word_sub (word 64) cursor:int64) <= n)`) ASSUME_TAC THENL
      [ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY cache_eq (setify [0;n/16*16;n/4*4]) THEN
    REMOVE_THEN "cache_address" (K ALL_TAC) THEN
    MAP_EVERY reorganize (setify [0;64;n/16*16;n/4*4;64+n/4*4;64+n/16*16])
    THEN MAP_EVERY (fun (width,offset) -> merge width offset true THEN merge width offset false) chunks THEN
    chacha20_cache_step_to `word(pc+876):int64` THEN chacha20_cache_xor_result);;

let CANDIDATE_CHACHA20_CACHED_TO_CURSOR =
  let index=`n:num` in
  let vars,body=strip_forall chacha20_cached_fit_spec in
  let claim=list_mk_forall(filter ((<>) index) vars,body) in
  let target=mk_forall(index,mk_imp(`n<64`,claim)) in
  let cases = map (CONV_RULE NUM_REDUCE_CONV o chacha20_cached_fit_case) (0--63) in
  prove(target,CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST(map MATCH_ACCEPT_TAC cases));;
