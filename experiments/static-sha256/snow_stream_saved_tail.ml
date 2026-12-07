(* Track the caller bank through every native residual length 1 through 63. *)
let CANDIDATE_SNOW_STREAM_SHORT_GENERATE = prove
 (`!pc sp core dst len v lr saved19 saved22.
    pc=0xb44cd4 /\ 0<len /\ len<64 /\ val(chacha20_counter v)<2 EXP 32-1 /\
    chacha20_stream_geometry pc sp core dst len ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word pc /\
          aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
          aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
          read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word len /\
          read X19 s=saved19 /\ read X22 s=saved22 /\ read X30 s=lr /\ read (memory :> bytes8(word_add core (word 128))) s=word 0 /\ chacha20_words_at core v s)
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+440) /\ read SP s=sp /\
          read X19 s=core /\ read X20 s=dst /\ read X21 s=word len /\ read X22 s=word len /\ read X23 s=word 0 /\
          read (memory :> bytes64(word_add sp (word 40))) s=lr /\
          read (memory :> bytes64(word_add sp (word 88))) s=saved19 /\ read (memory :> bytes64(word_add sp (word 64))) s=saved22 /\
          chacha20_words_at (word_add core (word 64)) (chacha20_block v) s /\
          read (memory :> bytes32(word_add core (word 48))) s=word_add (chacha20_counter v) (word 1))
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X29;X30] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(word_sub sp (word 176),176);
                 memory :> bytes(word_sub sp (word 16),16);memory :> bytes(word_add core (word 48),4);memory :> bytes(word_add core (word 64),64)] ,, MAYCHANGE [events])`,
  let rules=[SOME_FLAGS;CHACHA20_STREAM_BULK_IMAGE;SNOW_STREAM_BLOCK_IMAGE;
             CHACHA20_MEMORY_WORD_FIELDS;chacha20_stream_geometry;ALLPAIRS;ALL;CHACHA20_STREAM_COUNTER_FIELD] in
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`))) in
  REPEAT GEN_TAC THEN REWRITE_TAC rules THEN DISCH_THEN(fun g->let fixed=CONJUNCT1 g in STRIP_ASSUME_TAC(CONJUNCT2 g) THEN
  SUBGOAL_THEN `(len+63) DIV 64=1 /\ len DIV 64=0 /\ len MOD 64=len /\ len<2 EXP 63 /\ val(word len:int64)=len`
    STRIP_ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN ASM_SIMP_TAC[DIV_LT;MOD_LT;ARITH_RULE `len<64 ==> len<2 EXP 64`] THEN
      CONJ_TAC THENL [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `len-1` THEN ASM_ARITH_TAC;ASM_ARITH_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `word_and (word len:int64) (word 0x7fffffffffffffc0)=word 0` ASSUME_TAC THENL
   [SUBGOAL_THEN `word len:int64=word_and (word len) (word 63)` (fun t->GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [t]) THENL
      [ASM_SIMP_TAC[CHACHA20_STREAM_MASK63]; REWRITE_TAC[GSYM WORD_AND_ASSOC] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[WORD_AND_0]];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read (memory :> bytes32(word_add core (word 48))) s0=chacha20_counter v` ASSUME_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[CHACHA20_MEMORY_WORD_FIELDS] CHACHA20_STREAM_WORDS_COUNTER) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`core:int64`;`dst:int64`;`len:num`;mk_comb(`chacha20_counter`,v);`lr:int64`;`saved19:int64`;`saved22:int64`] CANDIDATE_SNOW_TRANSPORT_STREAM_SAVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[fixed;CHACHA20_STREAM_COUNTER_FIELD] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC rules THEN ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s1" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`0xb44358`;`word_sub sp (word 176):int64`;`word_add sp (word 8):int64`;`word(pc+420):int64`] CANDIDATE_CHACHA20_BULK_EMPTY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  REWRITE_TAC(rules@[WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64=sp`;
                     WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64=word_add sp (word 24)`]) THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s2" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`core:int64`;`dst:int64`;`word len:int64`;`word len:int64`;v] CANDIDATE_CHACHA20_STREAM_GENERATE_TAIL) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST[ACCEPT_TAC fixed;ASM_REWRITE_TAC[] THEN NO_TAC;ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC THEN NO_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
  REWRITE_TAC rules THEN ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s3" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_SNOW_STREAM_SHORT_SOURCE = chacha20_apply_stable CANDIDATE_SNOW_STREAM_SHORT_GENERATE
 (chacha20_stream_bytes_stable CANDIDATE_SNOW_STREAM_SHORT_GENERATE [SOME_FLAGS]
   `[(sp:int64,96);(word_sub sp (word 176),176);(word_sub sp (word 16),16);
     (word_add core (word 48),4);(word_add core (word 64),64)]` `dst:int64` `len:num`);;

let CANDIDATE_SNOW_STREAM_RETIRE_BYTES = chacha20_apply_stable CANDIDATE_SNOW_TRANSPORT_STREAM_RESTORE
 (chacha20_stream_bytes_stable CANDIDATE_SNOW_TRANSPORT_STREAM_RESTORE [] `[(word_add core (word 128):int64,1)]` `dst:int64` `len:num`);;
let CANDIDATE_SNOW_STREAM_RETIRE_COUNTER =
  let run=CANDIDATE_SNOW_STREAM_RETIRE_BYTES in let frame=chacha20_run_frame run in
  let ctr=dalek_framed_read frame [] `[(word_add core (word 128):int64,1)]` `memory :> bytes32(p:int64)` `4` in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_counter_at core ctr s /\ action s t ==> chacha20_stream_counter_at core ctr t` in
  let stable=GEN_ALL(prove(mk_imp(`nonoverlapping (word_add core (word 128):int64,1) (word_add core (word 48),4)`,goal),
     REWRITE_TAC[chacha20_stream_counter_at] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
     chacha20_stream_read_slot ctr `word_add core (word 48):int64` `4` THEN ASM_REWRITE_TAC[])) in
  chacha20_apply_stable run stable;;

let snow_stream_final_xor tail =
  let n=`len:num` in let nth=UNDISCH(UNDISCH(SPEC n tail)) in
  let concrete=REWRITE_RULE[TRANS stream_tail_apply_mc (SYM aead_stream_apply_mc)]
    (SPECL [`pc:num`;`core:int64`;`dst:int64`;`prefix:int64`;`amount:int64`;`plain:num->byte`;`key:num->byte`] nth) in
  let conditions=mk_conj(list_mk_conj(hyp concrete),fst(dest_imp(concl concrete))) in
  let bounds,layout=CONJ_PAIR(ASSUME conditions) in
  let concrete=DISCH conditions (itlist PROVE_HYP (CONJUNCTS bounds) (MP concrete layout)) in
  let mid=SPEC_ALL(snow_stream_keep_slots (chacha20_apply_stable concrete (chacha20_stream_tail_context_stable concrete)) `[(dst:int64,len:num)]`)
  and late=INST[n,`cursor:num`;`\j:num. word_xor (plain j) (key j):byte`,`text:num->byte`] (SPEC_ALL CANDIDATE_SNOW_STREAM_RETIRE_COUNTER) in
  let bound=rand(lhand(snd(dest_forall(concl tail)))) in
  let guard=subst[bound,`limit:num`] `aligned 16 sp /\ 0<len /\ len<limit /\ word_and (amount:int64) (word 63)=word len /\
    nonoverlapping (sp,96) (core,129) /\ nonoverlapping (word pc,908) (core,129) /\
    ALLPAIRS nonoverlapping [(dst:int64,len)] [(word pc,908);(core,129);(sp,96)]` in
  let framed (goal,tac)=TAC_PROOF((["",ASSUME guard],goal),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN
    FIRST[ASM_REWRITE_TAC[] THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready mid and right=ready late in
  let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),
     MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
      [BETA_TAC THEN REWRITE_TAC[chacha20_stream_tail_context;chacha20_stream_counter_at] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
       ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard (REWRITE_RULE[chacha20_stream_tail_context;chacha20_stream_counter_at]
                         (MATCH_MP ENSURES_TRANS (CONJ left at))));;

let CANDIDATE_SNOW_STREAM_FINAL_XOR=snow_stream_final_xor CANDIDATE_CHACHA20_STREAM_TAIL;;
let snow_stream_short_return bound finalxor =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`))) in
  let cache=mk_comb(`chacha20_block`,v) in let key=mk_comb(`chacha20_stream_block_byte`,cache) in
  let left=INST[`plain:num->byte`,`text:num->byte`] (SPEC_ALL CANDIDATE_SNOW_STREAM_SHORT_SOURCE)
  and right=INST[`word len:int64`,`amount:int64`;`word 0:int64`,`prefix:int64`;key,`key:num->byte`;
      `word_add (chacha20_counter v) (word 1)`,`ctr:int32`]
    (SPEC_ALL finalxor) in
  let guard=subst[bound,`limit:num`] `pc=0xb44cd4 /\ 0<len /\ len<limit /\ val(chacha20_counter v)<2 EXP 32-1 /\
                                      chacha20_stream_geometry pc sp core dst len` in
  let framed(g,tac)=TAC_PROOF((["",ASSUME guard],g),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN SUBGOAL_THEN `len<64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_SIMP_TAC[CHACHA20_STREAM_MASK63;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `len<64 ==> len<2 EXP 64`] THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready left and right=REWRITE_RULE[WORD_SUB_0](ready right) in
  let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
    [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CHACHA20_STREAM_BLOCK_PREFIX_BYTES THEN
     ASM_REWRITE_TAC[] THEN UNDISCH_TAC guard THEN ARITH_TAC;ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS (CONJ left at)));;

let CANDIDATE_SNOW_STREAM_SHORT=snow_stream_short_return (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_SNOW_STREAM_FINAL_XOR;;
let snow_stream_finish_block bound finalxor =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`))) in
  let key=mk_comb(`chacha20_stream_block_byte`,mk_comb(`chacha20_block`,v)) in
  let mask=`word_and (amount:int64) (word 0x7fffffffffffffc0)` in
  let early=INST[`base:int64`,`dst:int64`;`dst:int64`,`tail:int64`;`len:num`,`n:num`;
       `plain:num->byte`,`text:num->byte`;`amount:int64`,`len:int64`;`word len:int64`,`rest:int64`] (SPEC_ALL(snow_stream_keep_slots CANDIDATE_CHACHA20_STREAM_GENERATION_CONTEXT `[(word_sub sp (word 16):int64,16);(word_add core (word 48):int64,4);(word_add core (word 64),64)]`))
  and late=INST[key,`key:num->byte`;mask,`prefix:int64`;`word_add (chacha20_counter v) (word 1)`,`ctr:int32`] (SPEC_ALL finalxor) in
  let guard=subst[bound,`limit:num`] `pc=0xb44cd4 /\ 0<len /\ len<limit /\ word_and (amount:int64) (word 63)=word len /\
    dst=word_add base (word_and amount (word 0x7fffffffffffffc0)) /\ chacha20_stream_geometry pc sp core dst len` in
  let framed (goal,tac)=TAC_PROOF((["",ASSUME guard],goal),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS] THEN
     DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
     SUBGOAL_THEN `val(word len:int64)=len` ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
     REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready early and right=ready late in let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
     [SUBGOAL_THEN `word_sub dst (word_and amount (word 0x7fffffffffffffc0)):int64=base` ASSUME_TAC THENL
       [UNDISCH_TAC guard THEN STRIP_TAC THEN ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int64=x`];ALL_TAC] THEN
      BETA_TAC THEN REWRITE_TAC[chacha20_stream_generation_context] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CHACHA20_STREAM_BLOCK_PREFIX_BYTES THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC guard THEN ARITH_TAC;
      ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard(REWRITE_RULE[chacha20_stream_generation_context] (MATCH_MP ENSURES_TRANS (CONJ left at))));;

let CANDIDATE_SNOW_STREAM_FINAL_BLOCK=snow_stream_finish_block (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_SNOW_STREAM_FINAL_XOR;;
