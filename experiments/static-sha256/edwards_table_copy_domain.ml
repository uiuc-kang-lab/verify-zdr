let edwards_copy_words = new_definition
 `edwards_copy_words p n f s <=>
   !k. k<n ==> read(memory :> bytes64(word_add p (word(8*k)))) s=(f:num->int64) k`;;
let edwards_copy_static = new_definition
 `edwards_copy_static pc src dst lr f s <=>
   aligned_bytes_loaded s (word pc) candidate_edwards_long_memcpy_mc /\ read X0 s=dst /\
   read X4 s=word_add src (word 1280) /\ read X5 s=word_add dst (word 1280) /\
   read X30 s=lr /\ edwards_copy_words src 160 f s`;;
let edwards_copy_keep = new_definition
 `edwards_copy_keep pc src dst lr f i s <=>
   edwards_copy_static pc src dst lr f s /\ edwards_copy_words dst (8*i+2) f s`;;
let edwards_copy_local_frame =
 `MAYCHANGE[PC;X1;X2;X3;X6;X7;X8;X9;X10;X11;X12;X13] ,, MAYCHANGE SOME_FLAGS ,,
   MAYCHANGE[memory :> bytes(word_add dst (word(64*i+16)),64)] ,, MAYCHANGE[events]`;;
let edwards_copy_all_frame =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE[memory :> bytes(dst,1280)]`;;
let edwards_copy_read_reg frame regs r =
 prove(vsubst[frame,`frame:armstate->armstate->bool`;r,`c:(armstate,int64)component`]
  `frame (s:armstate) t ==> read (c:(armstate,int64)component) t=read c s`,
  REWRITE_TAC(regs @ [MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC]) THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC);;
let EDWARDS_COPY_WORD_DOMAIN =
 let frame=edwards_copy_local_frame in let writes=`[(word_add dst (word(64*i+16)):int64,64)]` in
 let cell=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes64 p` `8`
 and image=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes(p:int64,396)` `396` in
 let size=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_edwards_long_memcpy_mc) in
 let keepword p=REWRITE_TAC[edwards_copy_words] THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN(vsubst[p,`q:int64`]
   `read(memory :> bytes64(word_add q (word(8*k)))) (t:armstate) =
     read(memory :> bytes64(word_add q (word(8*k)))) s`) SUBST1_TAC THENL
    [MATCH_MP_TAC(INST[vsubst[p,`q:int64`] `word_add q (word(8*k)):int64`,`p:int64`]cell) THEN
     ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;
     ASM_MESON_TAC[edwards_copy_words]] in
 GEN_ALL(prove(vsubst[frame,`frame:armstate->armstate->bool`]
  `i<18 /\ nonoverlapping(dst,1280)(word pc,396) /\ nonoverlapping(dst,1280)(src,1280) ==>
   !s t. edwards_copy_keep pc src dst lr f i s /\ frame s t ==> edwards_copy_keep pc src dst lr f i t`,
 STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[edwards_copy_keep;edwards_copy_static;DALEK_CODE_AS_MEMORY;size] THEN STRIP_TAC THEN
 MP_TAC(INST[`word pc:int64`,`p:int64`]image) THEN ANTS_TAC THENL
  [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_TAC] THEN
 MAP_EVERY(fun r->MP_TAC(edwards_copy_read_reg frame [SOME_FLAGS] r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
 [`X0`;`X4`;`X5`;`X30`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [keepword `src:int64`;keepword `dst:int64`]));;
