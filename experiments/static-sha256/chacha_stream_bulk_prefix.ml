let chacha20_stream_fixed_words =
  let eq=concl CHACHA20_MEMORY_WORD_FIELDS in
  let fn,args=strip_comb(lhs eq) in
  let fields=conjuncts(rhs eq) in
  let fn'=mk_var("chacha20_stream_fixed_words",type_of fn) in
  new_definition (list_mk_forall(args,mk_eq(list_mk_comb(fn',args),
      list_mk_conj(map (fun i->el i fields) ((0--11)@(13--15))))));;

let CHACHA20_STREAM_FIXED_COUNTER = prove
 (`!core v s. chacha20_words_at core v s <=>
    chacha20_stream_fixed_words core v s /\ read (memory :> bytes32(word_add core (word 48))) s=chacha20_counter v`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_words_at;chacha20_stream_fixed_words;chacha20_counter] THEN
  REPEAT GEN_TAC THEN CONV_TAC TAUT);;

let CHACHA20_STREAM_FIXED_ADVANCE = prove
 (`!core v i s. chacha20_stream_fixed_words core (chacha20_advance i v) s <=> chacha20_stream_fixed_words core v s`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_stream_fixed_words;chacha20_advance]);;

let chacha20_stream_fixed_context = new_definition
 `chacha20_stream_fixed_context core v s <=> aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\ chacha20_stream_fixed_words core v s`;;

let CANDIDATE_CHACHA20_STREAM_FIXED_STABLE =
  let frame=chacha20_run_frame chacha20_stream_bulk_call in
  let writes=`[(word_sub sp (word 176):int64,176);(dst:int64,64*q);(word_add core (word 48):int64,4)]` in
  let eq=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes32(p:int64)` `4` in
  let code=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes(p:int64,span)` `span:num` in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_fixed_context core v s /\ action s t ==> chacha20_stream_fixed_context core v t` in
  GEN_ALL(prove(mk_imp(`chacha20_stream_geometry pc sp core dst amount /\ 64*q<=amount`,goal),
    REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;chacha20_stream_fixed_context;chacha20_stream_fixed_words;SNOW_STREAM_BLOCK_IMAGE] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot code `word 0xb44118:int64` `576` THEN
    MAP_EVERY (fun i->let a=if i=0 then `core:int64` else mk_binop `word_add:int64->int64->int64` `core:int64` (mk_comb(`word:num->int64`,mk_small_numeral(4*i))) in
      chacha20_stream_read_slot eq a `4`) ((0--11)@(13--15)) THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_CHACHA20_STREAM_BULK_STATE = chacha20_apply_stable
 CANDIDATE_CHACHA20_STREAM_BULK_CONTEXT CANDIDATE_CHACHA20_STREAM_FIXED_STABLE;;

let chacha20_stream_block_code = new_definition
 `chacha20_stream_block_code s <=> aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc`;;

let CANDIDATE_CHACHA20_STREAM_BLOCK_CODE_STABLE =
  let frame=chacha20_run_frame CANDIDATE_CHACHA20_STREAM_FRESH_BULK in
  let same=dalek_framed_read frame [SOME_FLAGS] `[(sp:int64,96)]` `memory :> bytes(p:int64,span)` `span:num` in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_block_code s /\ action s t ==> chacha20_stream_block_code t` in
  GEN_ALL(prove(mk_imp(`nonoverlapping (sp:int64,96) (word 0xb44118,576)`,goal),
    REWRITE_TAC[chacha20_stream_block_code;SNOW_STREAM_BLOCK_IMAGE] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN chacha20_stream_read_slot same `word 0xb44118:int64` `576` THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_CHACHA20_STREAM_TO_BULK_STATE = chacha20_apply_stable
  CANDIDATE_CHACHA20_STREAM_TO_BULK CANDIDATE_CHACHA20_STREAM_BLOCK_CODE_STABLE;;

let CANDIDATE_CHACHA20_STREAM_BULK_PREFIX =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let len=`64*q+r` in let ctr=mk_comb(`chacha20_counter`,v) in
  let prefix=INST[len,`n:num`;len,`amount:num`;ctr,`ctr:int32`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_TO_BULK_STATE)
  and bulk=INST[len,`amount:num`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_BULK_STATE) in
  let guard=`pc=0xb44cd4 /\ 0<q /\ r<64 /\ 64*q+r<2 EXP 63 /\
       ((64*q+r)+63) DIV 64<=2 EXP 32-1-val(chacha20_counter v) /\ chacha20_stream_geometry pc sp core dst (64*q+r)` in
  let assumptions=ASSUME guard in
  let arith=prove(mk_imp(guard,`(64*q+r) DIV 64=q /\ (64*q+r) MOD 64=r`),
     DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;DIV_LT;MOD_LT;ARITH_RULE `~(64=0)`;ADD_CLAUSES]) in
  let rules=CONJUNCTS(MP arith assumptions)@[chacha20_stream_geometry;chacha20_bulk_geometry;chacha20_stream_source;chacha20_stream_context;
    chacha20_stream_fixed_context;chacha20_stream_block_code;ALLPAIRS;ALL;
    WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64 = sp`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64 = word_add sp (word 24)`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 8):int64 = word_add sp (word 16)`] in
  let framed (goal,tac)=TAC_PROOF((["",assumptions],goal),tac) in
  let ready th=let cond=fst(dest_imp(concl th)) in
    MP th (framed(cond,FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC rules THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT STRIP_TAC THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      FIRST[ASM_ARITH_TAC THEN NO_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready prefix and right=ready bulk in
  let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
    [BETA_TAC THEN REWRITE_TAC rules THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     REPEAT STRIP_TAC THEN FIRST[ASM_MESON_TAC[CHACHA20_STREAM_FIXED_COUNTER];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
     ACCEPT_TAC right]) in
  let run=MATCH_MP ENSURES_TRANS (CONJ left at) in
  let h,args=strip_comb(concl run) in
  let entry=`\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word pc /\
     aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\ aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
     read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word(64*q+r) /\
     read X30 s=lr /\ read (memory :> bytes8(word_add core (word 128))) s=word 0 /\
     chacha20_words_at core v s /\ (!j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j) (msg j) s)` in
  let post=`\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+420) /\
     aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\ read SP s=sp /\ read X19 s=core /\
     read X20 s=dst /\ read X21 s=word(64*q+r) /\ read X22 s=word r /\ read (memory :> bytes64(word_add sp (word 40))) s=lr /\
     chacha20_words_at core (chacha20_advance q v) s /\
     (!j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j) (chacha20_xor (msg j) (chacha20_block (chacha20_advance j v))) s)` in
  GEN_ALL(DISCH guard(framed(list_mk_comb(h,[hd args;entry;post;el 3 args]),
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [el 1 args;el 2 args] THEN
    REPEAT CONJ_TAC THENL
     [BETA_TAC THEN REWRITE_TAC rules THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[CHACHA20_STREAM_WORDS_COUNTER];
      BETA_TAC THEN REWRITE_TAC rules THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CHACHA20_STREAM_FIXED_COUNTER;CHACHA20_STREAM_FIXED_ADVANCE;CHACHA20_COUNTER_ADVANCE];
      ACCEPT_TAC run])));;
