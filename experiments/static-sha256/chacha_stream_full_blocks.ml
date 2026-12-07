(* The native in-place RustCrypto wrapper with an empty cache and a positive
   integral number of 64-byte blocks. The Rust budget check protects the
   32-bit counter. The postcondition gives every output word and resets the cursor. *)
let chacha20_stream_geometry = new_definition
 `chacha20_stream_geometry pc (sp:int64) core dst amount <=>
    aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,96);(word_sub sp (word 176),176)]
      [(core,129);(dst,amount);(word pc,908);(word 0xb44358,872);(word 0xb44118,576)] /\
    ALLPAIRS nonoverlapping [(core,129);(dst,amount)]
      [(word pc,908);(word 0xb44358,872);(word 0xb44118,576)] /\ nonoverlapping (core,129) (dst,amount)`;;

let chacha20_stream_source = new_definition
 `chacha20_stream_source pc core dst q v msg s <=>
    aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\
    aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
    chacha20_words_at core v s /\
    (!j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j) (msg j) s)`;;

let chacha20_stream_context = new_definition
 `chacha20_stream_context pc sp core dst amount lr s <=>
    aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read SP s=sp /\ read X19 s=core /\
    read X20 s=dst /\ read X21 s=word amount /\ read X22 s=word(amount MOD 64) /\
    read (memory :> bytes64(word_add sp (word 40))) s=lr`;;

let chacha20_apply_stable run stable =
  let run=SPEC_ALL run and stable=SPEC_ALL stable in
  let g=mk_conj(fst(dest_imp(concl run)),fst(dest_imp(concl stable))) in
  let a,b=CONJ_PAIR(ASSUME g) in
  GEN_ALL(DISCH g (BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ(MP stable b)(MP run a)))));;

let chacha20_stream_gpr_stable frame r =
  let rd s=list_mk_icomb "read" [r;s] in
  prove(mk_imp(list_mk_comb(frame,[`s:armstate`;`t:armstate`]),mk_eq(rd `t:armstate`,rd `s:armstate`)),
    REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC);;

let CHACHA20_STREAM_WRAPPER_IMAGE =
  AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;;

let CHACHA20_STREAM_BULK_IMAGE =
  AEAD_FINAL_CODE_IMAGE `candidate_chacha_apply_mc:byte list` CANDIDATE_CHACHA_BULK_OUTPUT_EXEC;;

let chacha20_stream_read_slot readth addr n =
  MP_TAC(INST[addr,`p:int64`;n,`span:num`] readth) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC];;

let CANDIDATE_CHACHA20_STREAM_SOURCE_STABLE =
  let frame=chacha20_run_frame CANDIDATE_CHACHA20_STREAM_FRESH_BULK in
  let writes=`[(sp:int64,96)]` in
  let same=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes(p:int64,span)` `span:num` in
  let keep=SPEC_ALL(chacha20_bulk_stable_words frame [SOME_FLAGS] writes) in
  let thgoal=vsubst[frame,`action:armstate->armstate->bool`]
    `!s t. chacha20_stream_source pc core dst q v msg s /\ action s t ==>
           chacha20_stream_source pc core dst q v msg t` in
  GEN_ALL(prove(mk_imp(`chacha20_stream_geometry pc sp core dst amount /\ 64*q<=amount`,thgoal),
    REWRITE_TAC[chacha20_stream_geometry;chacha20_stream_source;ALL;ALLPAIRS;CHACHA20_STREAM_WRAPPER_IMAGE;CHACHA20_STREAM_BULK_IMAGE] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot same `word pc:int64` `908` THEN
    chacha20_stream_read_slot same `word 0xb44358:int64` `872` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(INST[`core:int64`,`base:int64`] keep) THEN ANTS_TAC THENL
       [REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN MP_TAC(INST[`chacha20_bulk_address dst j`,`base:int64`] keep) THEN
      ANTS_TAC THENL [REWRITE_TAC[ALL;ALLPAIRS;chacha20_bulk_address] THEN NONOVERLAPPING_TAC;
       DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]]));;

let CANDIDATE_CHACHA20_STREAM_TO_BULK = chacha20_apply_stable
  CANDIDATE_CHACHA20_STREAM_FRESH_BULK CANDIDATE_CHACHA20_STREAM_SOURCE_STABLE;;

let chacha20_stream_bulk_call =
  INST[`0xb44358`,`pc:num`;`word_sub sp (word 176):int64`,`sp:int64`;
       `word_add sp (word 8):int64`,`desc:int64`;`dst:int64`,`src:int64`;`q:num`,`n:num`;
       `word(pc+420):int64`,`link:int64`] (SPEC_ALL CANDIDATE_CHACHA20_BULK_SUBROUTINE);;

let CANDIDATE_CHACHA20_STREAM_CONTEXT_STABLE =
  let frame=chacha20_run_frame chacha20_stream_bulk_call in
  let writes=`[(word_sub sp (word 176):int64,176);(dst:int64,64*q);(word_add core (word 48):int64,4)]` in
  let same=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes(p:int64,span)` `span:num` in
  let slot=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes64(p:int64)` `8` in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
    `!s t. chacha20_stream_context pc sp core dst amount lr s /\ action s t ==>
           chacha20_stream_context pc sp core dst amount lr t` in
  GEN_ALL(prove(mk_imp(`chacha20_stream_geometry pc sp core dst amount /\ 64*q<=amount`,goal),
    REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;chacha20_stream_context;CHACHA20_STREAM_WRAPPER_IMAGE] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot same `word pc:int64` `908` THEN
    chacha20_stream_read_slot slot `word_add sp (word 40):int64` `8` THEN
    MAP_EVERY (fun r -> MP_TAC(chacha20_stream_gpr_stable frame r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
      [`SP`;`X19`;`X20`;`X21`;`X22`] THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_CHACHA20_STREAM_BULK_CONTEXT = chacha20_apply_stable
  chacha20_stream_bulk_call CANDIDATE_CHACHA20_STREAM_CONTEXT_STABLE;;

let chacha20_stream_output = new_definition
 `chacha20_stream_output core dst q v msg s <=>
    read (memory :> bytes32(word_add core (word 48))) s=word_add (chacha20_counter v) (word q) /\
    (!j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j)
        (chacha20_xor (msg j) (chacha20_block (chacha20_advance j v))) s)`;;

let CANDIDATE_CHACHA20_STREAM_OUTPUT_STABLE =
  let frame=chacha20_run_frame CANDIDATE_CHACHA20_STREAM_ALIGNED_EXIT in
  let writes=`[(word_add core (word 128):int64,1)]` in
  let ctr=dalek_framed_read frame [] writes `memory :> bytes32(p:int64)` `4` in
  let keep=SPEC_ALL(chacha20_bulk_stable_words frame [] writes) in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_output core dst q v msg s /\ action s t ==>
           chacha20_stream_output core dst q v msg t` in
  GEN_ALL(prove(mk_imp(`nonoverlapping (core:int64,129) (dst,64*q)`,goal),
    REWRITE_TAC[chacha20_stream_output] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot ctr `word_add core (word 48):int64` `4` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN MP_TAC(INST[`chacha20_bulk_address dst j`,`base:int64`] keep) THEN
    ANTS_TAC THENL [REWRITE_TAC[ALLPAIRS;ALL;chacha20_bulk_address] THEN NONOVERLAPPING_TAC;
                    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]));;

let CANDIDATE_CHACHA20_STREAM_EXIT_OUTPUT = chacha20_apply_stable
  CANDIDATE_CHACHA20_STREAM_ALIGNED_EXIT CANDIDATE_CHACHA20_STREAM_OUTPUT_STABLE;;

let CHACHA20_STREAM_WORDS_COUNTER = prove
 (`!v core s. chacha20_words_at core v s ==>
       read (memory :> bytes32(word_add core (word 48))) s=chacha20_counter v`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_words_at;chacha20_counter] THEN MESON_TAC[]);;

let CANDIDATE_CHACHA20_STREAM_FULL_BLOCKS =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let len=`64*q` and n=`q:num` in let ctr=mk_comb(`chacha20_counter`,v) in
  let prefix=INST[len,`n:num`;len,`amount:num`;ctr,`ctr:int32`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_TO_BULK)
  and bulk=INST[len,`amount:num`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_BULK_CONTEXT)
  and exit=SPEC_ALL CANDIDATE_CHACHA20_STREAM_EXIT_OUTPUT in
  let guard=`pc=0xb44cd4 /\ 0<q /\ 64*q<2 EXP 63 /\
      q<=2 EXP 32-1-val(chacha20_counter v) /\ chacha20_stream_geometry pc sp core dst (64*q)` in
  let rules=[chacha20_stream_geometry;chacha20_bulk_geometry;chacha20_stream_source;chacha20_stream_context;
    chacha20_stream_output;ALLPAIRS;ALL;WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64 = sp`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64 = word_add sp (word 24)`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 8):int64 = word_add sp (word 16)`;
    prove(`((64*q+63) DIV 64=q) /\ ((64*q) DIV 64=q) /\ ((64*q) MOD 64=0)`, SIMP_TAC[DIV_MULT_ADD;DIV_MULT;MOD_MULT; ARITH_RULE `~(64=0)`;ARITH_RULE `63 DIV 64=0`;ADD_CLAUSES])] in
  let ready th=let cond=fst(dest_imp(concl th)) in
    let g=prove(mk_imp(guard,cond),REWRITE_TAC rules THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT STRIP_TAC THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      FIRST[ASM_ARITH_TAC THEN NO_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]) in
    MP th (MP g (ASSUME guard)) in
  let framed (goal,tac)=TAC_PROOF((["",ASSUME guard],goal),tac) in
  let connect left right =
    let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
    let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),
      MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
       [BETA_TAC THEN REWRITE_TAC rules THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ACCEPT_TAC right]) in
    MATCH_MP ENSURES_TRANS (CONJ left at) in
  let run=connect (connect (ready prefix) (ready bulk)) (ready exit) in
  let h,args=strip_comb(concl run) in
  let entry=`\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\
     aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\ read PC s=word pc /\
     read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word(64*q) /\
     read X30 s=lr /\ read (memory :> bytes8(word_add core (word 128))) s=word 0 /\
     chacha20_words_at core v s /\ (!j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j) (msg j) s)` in
  GEN_ALL(DISCH guard(framed(list_mk_comb(h,[hd args;entry;el 2 args;el 3 args]),
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 args) THEN CONJ_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[chacha20_stream_source] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[CHACHA20_STREAM_WORDS_COUNTER];ACCEPT_TAC run])));;
