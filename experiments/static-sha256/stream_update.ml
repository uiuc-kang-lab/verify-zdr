(* Recover the first full block and the remaining input from the little-endian
   number for the old buffer followed by the new chunk. *)
let SHA256_REFILL_RADIX = prove
 (`!old input p k. old < 2 EXP (8*p) /\ p+k=64 ==>
    (old+2 EXP (8*p)*input) MOD 2 EXP 512 = old+2 EXP (8*p)*(input MOD 2 EXP (8*k)) /\
    (old+2 EXP (8*p)*input) DIV 2 EXP 512 = input DIV 2 EXP (8*k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP 512 = 2 EXP (8*p) * 2 EXP (8*k)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_MULT_MOD;GSYM DIV_DIV;MOD_MULT_ADD;DIV_MULT_ADD;DIV_LT;MOD_LT;
               EXP_EQ_0;ADD_CLAUSES;ARITH_EQ;ADD_SYM]);;

let SHA256_REFILL_UPDATE = prove
 (`!iv old input p k m. old < 2 EXP (8*p) /\ p+k=64 ==>
    sha256_chain iv (old+2 EXP (8*p)*input) (1+m DIV 64) =
      sha256_chain (sha256_words (sha256_chain iv (old+2 EXP (8*p)*(input MOD 2 EXP (8*k))) 1))
        ((input DIV 2 EXP (8*k)) MOD 2 EXP (8*(64*(m DIV 64)))) (m DIV 64) /\
    (old+2 EXP (8*p)*input) DIV 2 EXP (512*(1+m DIV 64)) =
      (input DIV 2 EXP (8*k)) DIV 2 EXP (8*(64*(m DIV 64)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`old:num`;`input:num`;`p:num`;`k:num`] SHA256_REFILL_RADIX) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`iv:num->int32`;`old+2 EXP (8*p)*input`;`1`;`1`] SHA256_CHAIN_LOW_BYTES) THEN
  ASM_REWRITE_TAC[LE_REFL;MULT_CLAUSES] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [SHA256_CHAIN_SPLIT] THEN
    ASM_SIMP_TAC[MULT_CLAUSES;ARITH_RULE `8*(64*q)=512*q`;SHA256_CHAIN_LOW_BYTES;LE_REFL];
    ONCE_REWRITE_TAC[ARITH_RULE `512*(1+q)=512+512*q`] THEN
    REWRITE_TAC[EXP_ADD;GSYM DIV_DIV;ARITH_RULE `8*(64*q)=512*q`] THEN ASM_REWRITE_TAC[]]);;

(* Split the combined pending bytes and chunk at their last complete block.
   The streaming-reference theorem relates that split to the whole history. *)
let SHA256_UPDATE_REFERENCE = prove
 (`!iv prefix pending chunk k. LENGTH prefix = 64*k /\ LENGTH pending < 64 ==>
    let active = APPEND pending chunk in let msg = APPEND (APPEND prefix pending) chunk in
    sha256_chain iv (num_of_bytelist msg) (LENGTH msg DIV 64) =
      sha256_chain (sha256_words (sha256_chain iv (num_of_bytelist prefix) k))
       (num_of_bytelist active) (LENGTH active DIV 64) /\
    LENGTH msg DIV 64 = k + LENGTH active DIV 64 /\
    LENGTH msg MOD 64 = LENGTH active MOD 64 /\
    num_of_bytelist msg DIV 2 EXP (512*(LENGTH msg DIV 64)) =
       num_of_bytelist active DIV 2 EXP (512*(LENGTH active DIV 64))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `active:byte list = APPEND pending chunk` THEN
  ABBREV_TAC `q = LENGTH(active:byte list) DIV 64` THEN
  ABBREV_TAC `whole = SUB_LIST(0,64*q) (active:byte list)` THEN
  ABBREV_TAC `tail = SUB_LIST(64*q,LENGTH active - 64*q) (active:byte list)` THEN
  SUBGOAL_THEN `64*q <= LENGTH(active:byte list) /\ LENGTH active - 64*q < 64` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MP_TAC(SPECL [`LENGTH(active:byte list)`;`64`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `active = APPEND whole tail:byte list /\ LENGTH(whole:byte list) = 64*q /\ LENGTH(tail:byte list) < 64`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["whole";"tail"] THEN ASM_REWRITE_TAC[SUB_LIST_TOPSPLIT;LENGTH_SUB_LIST;SUB_0;ARITH_RULE `MIN x x=x`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(APPEND (APPEND prefix pending) chunk:byte list) DIV 64 = k+q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN EXPAND_TAC "active" THEN
    ASM_SIMP_TAC[LENGTH_APPEND;GSYM ADD_ASSOC;DIV_MULT_ADD;ARITH];ALL_TAC] THEN
  MP_TAC(SPECL [`iv:num->int32`;`prefix:byte list`;`pending:byte list`;`chunk:byte list`;
                `whole:byte list`;`tail:byte list`;`k:num`;`q:num`] SHA256_STREAM_UPDATE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL [`whole:byte list`;`tail:byte list`;`q:num`] SHA256_STREAM_PARTS) THEN
  MP_TAC(SPECL [`sha256_words (sha256_chain iv (num_of_bytelist prefix) k)`;`whole:byte list`;`tail:byte list`;`q:num`]
               SHA256_STREAM_PREFIX) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* Every entry case implements the same update on the concatenation of the
   pending prefix and the input snapshot. The counter is a native uint64. *)
let CANDIDATE_SHA256_INPUT_PENDING = prove
 (`!pc sp cs obj src p n old input iv counter lr.
    aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    p < 64 /\ n < 2 EXP 63 /\ old < 2 EXP (8*p) /\ val obj+105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (cs,176) /\
    nonoverlapping (obj,105) (cs,176) /\
    ALLPAIRS nonoverlapping [(sp,48);(cs,176);(obj,105)]
       [(src,n);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
          aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
          read SP s = word_add sp (word 48) /\ read X30 s = lr /\ C_ARGUMENTS [obj;src;word n] s /\
          sha256_state_at obj (sha256_chain iv input 0) s /\
          read (memory :> bytes64(word_add obj (word 32))) s = counter /\
          read (memory :> bytes8(word_add obj (word 104))) s = word p /\
          read (memory :> bytes(word_add obj (word 40),p)) s = old /\ read (memory :> bytes(src,n)) s = input)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
          sha256_state_at obj (sha256_chain iv (old+2 EXP (8*p)*input) ((p+n) DIV 64)) s /\
          read (memory :> bytes64(word_add obj (word 32))) s = word_add counter (word((p+n) DIV 64)) /\
          read (memory :> bytes8(word_add obj (word 104))) s = word((p+n) MOD 64) /\
          read (memory :> bytes(word_add obj (word 40),(p+n) MOD 64)) s =
            (old+2 EXP (8*p)*input) DIV 2 EXP (512*((p+n) DIV 64)))
     (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48);memory :> bytes(cs,176)])`,
  let use th rewrites =
    MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL];ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let _,args = strip_comb(concl th) in
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (el 3 args) THEN
      CONJ_TAC THENL [REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC;ALL_TAC] THEN
      MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [el 1 args;el 2 args] THEN
      REPEAT CONJ_TAC THENL [ALL_TAC;ALL_TAC;ACCEPT_TAC th]) THEN
    BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    W(fun (asl,_) ->
      let facts = map snd (filter (fun (_,th) -> not (exists (fun v -> type_of v = `:armstate`) (frees(concl th)))) asl) in
      RULE_ASSUM_TAC(SIMP_RULE (rewrites @ facts)) THEN ASM_SIMP_TAC (rewrites @ facts)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  ASM_CASES_TAC `p+n < 64` THENL
   [SUBGOAL_THEN `(p+n) DIV 64 = 0 /\ (p+n) MOD 64 = p+n` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[DIV_LT;MOD_LT];ALL_TAC] THEN
    use (SPECL [`pc:num`;`sp:int64`;`obj:int64`;`src:int64`;`n:num`;`p:num`;`old:num`;`input:num`;
                `sha256_chain iv input 0`;`counter:int64`;`lr:int64`] CANDIDATE_SHA256_INPUT_APPEND_SHORT)
        [CONJUNCT1 sha256_chain;MULT_CLAUSES;EXP;DIV_1;WORD_ADD_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `p=0` THENL
   [SUBGOAL_THEN `old=0` ASSUME_TAC THENL [UNDISCH_TAC `old<2 EXP (8*p)` THEN ASM_REWRITE_TAC[MULT_CLAUSES;EXP] THEN ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
    use (SPECL [`pc:num`;`sp:int64`;`cs:int64`;`obj:int64`;`src:int64`;`word n:int64`;`iv:num->int32`;
                `counter:int64`;`input:num`;`lr:int64`] CANDIDATE_SHA256_INPUT_EMPTY_CORRECT)
        [MULT_CLAUSES;EXP;ADD_CLAUSES;ARITH_RULE `8*(64*q)=512*q`;SHA256_CHAIN_LOW_BYTES;LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `k=64-p` THEN ABBREV_TAC `m=n-k` THEN
  SUBGOAL_THEN `0<p /\ p+k=64 /\ k+m=n /\ p+n=64+m` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m";"k"] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `(p+n) DIV 64 = 1+m DIV 64 /\ (p+n) MOD 64 = m MOD 64` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPECL [`1`;`m:num`;`64`] (CONJUNCT1 DIV_MULT_ADD));
                    CONV_RULE NUM_REDUCE_CONV (SPECL [`1`;`64`;`m:num`] (CONJUNCT1 MOD_MULT_ADD))];ALL_TAC] THEN
  MP_TAC(SPECL [`iv:num->int32`;`old:num`;`input:num`;`p:num`;`k:num`;`m:num`] SHA256_REFILL_UPDATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  use (SPECL [`pc:num`;`sp:int64`;`cs:int64`;`obj:int64`;`src:int64`;`p:num`;`k:num`;`m:num`;
              `old:num`;`input:num`;`iv:num->int32`;`counter:int64`;`lr:int64`] CANDIDATE_SHA256_INPUT_REFILL_CORRECT)
      [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]);;

let CANDIDATE_SHA256_INPUT_UPDATE = prove
 (`!pc sp cs obj src iv prefix pending chunk k lr.
    aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    LENGTH prefix = 64*k /\ LENGTH pending < 64 /\ LENGTH chunk < 2 EXP 63 /\ val obj+105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (cs,176) /\
    nonoverlapping (obj,105) (cs,176) /\
    ALLPAIRS nonoverlapping [(sp,48);(cs,176);(obj,105)]
       [(src,LENGTH chunk);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
          aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
          read SP s = word_add sp (word 48) /\ read X30 s = lr /\ C_ARGUMENTS [obj;src;word(LENGTH chunk)] s /\
          sha256_state_at obj (sha256_chain iv (num_of_bytelist prefix) k) s /\
          read (memory :> bytes64(word_add obj (word 32))) s = word k /\
          read (memory :> bytes8(word_add obj (word 104))) s = word(LENGTH pending) /\
          read (memory :> bytes(word_add obj (word 40),LENGTH pending)) s = num_of_bytelist pending /\ read (memory :> bytes(src,LENGTH chunk)) s = num_of_bytelist chunk)
     (\s. let msg = APPEND (APPEND prefix pending) chunk in
          read PC s = lr /\ read SP s = word_add sp (word 48) /\
          sha256_state_at obj (sha256_chain iv (num_of_bytelist msg) (LENGTH msg DIV 64)) s /\
          read (memory :> bytes64(word_add obj (word 32))) s = word(LENGTH msg DIV 64) /\
          read (memory :> bytes8(word_add obj (word 104))) s = word(LENGTH msg MOD 64) /\
          read (memory :> bytes(word_add obj (word 40),LENGTH msg MOD 64)) s =
            num_of_bytelist msg DIV 2 EXP (512*(LENGTH msg DIV 64)))
     (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48);memory :> bytes(cs,176)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL [`iv:num->int32`;`prefix:byte list`;`pending:byte list`;`chunk:byte list`;`k:num`] SHA256_UPDATE_REFERENCE) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`cs:int64`;`obj:int64`;`src:int64`;`LENGTH(pending:byte list)`;`LENGTH(chunk:byte list)`;
                `num_of_bytelist pending`;`num_of_bytelist chunk`;`sha256_words (sha256_chain iv (num_of_bytelist prefix) k)`;
                `word k:int64`;`lr:int64`] CANDIDATE_SHA256_INPUT_PENDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM SHA256_BYTE_RADIX;NUM_OF_BYTELIST_BOUND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SHA256_CHAIN_INITIAL_WORDS;LENGTH_APPEND;SHA256_BYTELIST_APPEND;SHA256_BYTE_RADIX;WORD_ADD]);;
