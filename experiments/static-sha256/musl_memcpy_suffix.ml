(* Compare all reads to one immutable snapshot of the original machine memory.
   The tail stores can overlap one another.  The first r - 64 bytes survive
   the final 64-byte store.  Every continuing iteration consumes 64 bytes. *)
let MUSL_RAW64 = prove
 (`!p (m:int64->byte). read(bytes(p,8))m=val(read(bytes64 p)m)`,
  REWRITE_TAC[BYTES64_WBYTES;VAL_READ_WBYTES;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let musl_reference_word = new_definition
 `musl_reference_word (m:int64->byte) p = read(bytes64 p)m`;;
let musl_reference = new_definition
 `musl_reference (m:int64->byte) p n = read(bytes(p,n))m`;;
let musl_ref64 m p=list_mk_comb(`musl_reference_word`,[m;p]);;
let musl_words p = map(fun i->musl_ref64 `m:int64->byte` (musl_offset p(8*i)))(0--7);;

let MUSL_RAW_SLICE = prove
 (`!p q n j k m s. j+k<=n /\ read(memory :> bytes(p,n))(s:armstate)=musl_reference m q n
    ==> read(memory :> bytes(word_add p (word j),k))s=musl_reference m (word_add q (word j)) k`,
  REWRITE_TAC[musl_reference] THEN REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `\x. (x DIV 2 EXP(8*j)) MOD 2 EXP(8*k)`)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_DIV;READ_BYTES_MOD] THEN ASM_SIMP_TAC[ARITH_RULE `j+k<=n ==> MIN (n-j) k=k`]);;

let MUSL_RAW_WORD = prove
 (`!p q n j m s. j+8<=n /\ read(memory :> bytes(p,n))(s:armstate)=musl_reference m q n
    ==> read(memory :> bytes64(word_add p (word j)))s=musl_reference_word m (word_add q (word j))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP (ISPECL[`p:int64`;`q:int64`;`n:num`;`j:num`;`8`;`m:int64->byte`;`s:armstate`]MUSL_RAW_SLICE)) THEN
  REWRITE_TAC[musl_reference;musl_reference_word;READ_COMPONENT_COMPOSE;MUSL_RAW64;VAL_EQ]);;

let MUSL_RAW_APPEND=prove
 (`!p q k n m s.
      read(memory :> bytes(p,k))(s:armstate)=musl_reference m q k /\
      read(memory :> bytes(word_add p (word k),n))s=musl_reference m (word_add q (word k)) n
      ==> read(memory :> bytes(p,k+n))s=musl_reference m q (k+n)`,
 REWRITE_TAC[musl_reference;READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE] THEN SIMP_TAC[]);;

let MUSL_RAW_BLOCK =
 let pred=musl_eight `p:int64` (musl_words `q:int64`) in

 let rule n=GEN_REWRITE_RULE (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
   [NUM_ADD_CONV (mk_binop `(+)` `8`(mk_small_numeral(n-8)))] (ISPECL[`a:int64`;`8`;mk_small_numeral(n-8);`m:int64->byte`] READ_BYTES_COMBINE) in
 let rs=map (GEN_ALL o rule) [64;56;48;40;32;24;16] in
 GEN_ALL(prove(mk_imp(pred,`read(memory :> bytes(p,64))(s:armstate)=musl_reference m q 64`),
  REWRITE_TAC[musl_reference;musl_reference_word;READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN REWRITE_TAC(rs@[MUSL_RAW64;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[]));;

let MUSL_COPY_LAST64 =
 let goal=vsubst[mk_abs(`s:armstate`,musl_regs musl_last(musl_words `q:int64`)),`regs:armstate->bool`]
   `nonoverlapping (p,64)(word pc,396)
    ==> ensures arm (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=word(pc+376) /\
          read X5 s=word_add p (word 64) /\ read X30 s=lr /\ regs s)
       (\s. read PC s=lr /\ read(memory :> bytes(p,64))s=musl_reference m q 64)
       (MAYCHANGE[PC] ,, MAYCHANGE[events] ,, MAYCHANGE[memory :> bytes(p,64)])` in
 GEN_ALL(prove(goal,BETA_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC MUSL_COPY_EXEC (1--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MUSL_RAW_BLOCK THEN ASM_REWRITE_TAC[]));;

let musl_tail_src = `word_add (src:int64)(word(r-64))` and musl_tail_dst = `word_add (dst:int64)(word(r-64))`;;
let musl_bank_sub a b src dst =
 [src,`src1:int64`;dst,`dst1:int64`] @ zip a (musl_vals "a") @ zip b (musl_vals "b");;
let musl_end = prove
 (`!p:int64. !r. 64<=r ==> word_add (word_add p (word(r-64))) (word 64)=word_add p (word r)`,
  SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;SUB_ADD]);;
let musl_source_words src n off s =
 let calc n=mk_small_numeral n in
 let push k = let i=mk_binop `(+)` off (calc k) in
    MP_TAC(ISPECL[src;src;n;i;`m:int64->byte`;s] MUSL_RAW_WORD) THEN ANTS_TAC THENL
    [CONJ_TAC THENL[ASM_ARITH_TAC;ASM_REWRITE_TAC[]];ALL_TAC] THEN
    REWRITE_TAC[WORD_ADD;WORD_ADD_ASSOC;WORD_ADD_0] THEN DISCH_TAC in
 MAP_EVERY push [0;8;16;24;32;40;48;56];;
let MUSL_COPY_TAIL =
 let bank=musl_regs musl_pending(musl_words `src:int64`) in
 let goal=vsubst[mk_abs(`s:armstate`,bank),`pending:armstate->bool`]
 `64<=r /\ r<=128 /\ nonoverlapping(dst,r)(word pc,396) /\ nonoverlapping(dst,r)(src,r)
 ==> ensures arm (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=word(pc+344) /\
      read X3 s=word_sub dst (word 16) /\ read X4 s=word_add src (word r) /\ read X5 s=word_add dst (word r) /\
      read X30 s=lr /\ pending s /\ read(memory :> bytes(src,r))s=musl_reference m src r)
     (\s. read PC s=lr /\ read(memory :> bytes(dst,r))s=musl_reference m src r)
     (MAYCHANGE[PC;X1;X3;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15] ,, MAYCHANGE[events] ,, MAYCHANGE[memory :> bytes(dst,r)])` in
 let front=INST(musl_bank_sub (musl_words `src:int64`)(musl_words musl_tail_src) musl_tail_src `dst:int64`)(SPEC_ALL MUSL_COPY_TAIL64) in
 let last=INST[musl_tail_dst,`p:int64`;musl_tail_src,`q:int64`](SPEC_ALL MUSL_COPY_LAST64) in
 let apply state th=MP_TAC th THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ARM_BIGSTEP_TAC MUSL_COPY_EXEC state THEN TRY(ASM_SIMP_TAC[musl_end] THEN NO_TAC)] in
 GEN_ALL(prove(goal,BETA_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   musl_source_words `src:int64` `r:num` `r-64` `s0:armstate` THEN apply "s1" front THEN
   MP_TAC(ISPECL[`dst:int64`;`src:int64`;`64`;`0`;`r-64`;`m:int64->byte`;`s1:armstate`]MUSL_RAW_SLICE) THEN
   REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES] THEN ANTS_TAC THENL
      [CONJ_TAC THENL[ASM_ARITH_TAC;MATCH_MP_TAC MUSL_RAW_BLOCK THEN ASM_REWRITE_TAC[]];DISCH_TAC] THEN
   apply "s2" last THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(ISPECL[`dst:int64`;`src:int64`;`r-64`;`64`;`m:int64->byte`;`s2:armstate`] MUSL_RAW_APPEND) THEN ASM_SIMP_TAC[SUB_ADD]));;

let MUSL_COPY_LATCH = prove
 (`!pc r. 128<r /\ r<=65535 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=word(pc+336) /\
        read X2 s=word_sub(word r)(word 128))
   (\s. read PC s=(if r-64<=128 then word(pc+344) else word(pc+304)) /\
        read X2 s=word_sub(word(r-64))(word 128))
   (MAYCHANGE[PC;X2] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE[events])`,
 REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
 SUBGOAL_THEN `word_sub (word r:int64)(word 128)=word(r-128) /\
   word_sub (word(r-128):int64)(word 64)=word_sub(word(r-64))(word 128)` STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[WORD_SUB;ARITH_RULE `128<r ==> 128<=r /\ 64<=r`] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
 SUBGOAL_THEN `val(word(r-128):int64)=r-128` ASSUME_TAC THENL
  [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
 ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC MUSL_COPY_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
 SUBGOAL_THEN `(val(word_sub(word(r-64):int64)(word 128))=0) <=> r-64=128` SUBST1_TAC THENL
 [REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `r<=65535 ==> r-64<2 EXP 64`] THEN CONV_TAC NUM_REDUCE_CONV;
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let MUSL_COPY_SUFFIX =
 let bank=musl_regs musl_pending(musl_words `src:int64`) in
 let r=`r:num` and pc=`pc:num` and dst=`dst:int64` and src=`src:int64` and lr=`lr:int64` and m=`m:int64->byte` in
 let goal=list_mk_forall([r;pc;dst;src;lr;m],vsubst[mk_abs(`s:armstate`,bank),`pending:armstate->bool`]
 `64<=r /\ r<=65535 /\ nonoverlapping(dst,r)(word pc,396) /\ nonoverlapping(dst,r)(src,r)
 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=(if r<=128 then word(pc+344) else word(pc+304)) /\
     read X3 s=word_sub dst (word 16) /\ read X1 s=word_add src (word 48) /\
     read X2 s=word_sub(word r)(word 128) /\ read X4 s=word_add src (word r) /\ read X5 s=word_add dst (word r) /\
     read X30 s=lr /\ pending s /\ read(memory :> bytes(src,r))s=musl_reference m src r)
   (\s. read PC s=lr /\ read(memory :> bytes(dst,r))s=musl_reference m src r)
   (MAYCHANGE[PC;X1;X2;X3;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE[events] ,,
    MAYCHANGE[memory :> bytes(dst,r)])`) in
 let ns=musl_offset src 64 and nd=musl_offset dst 64 in
 let body=INST(musl_bank_sub(musl_words src)(musl_words ns) ns dst)(SPEC_ALL MUSL_COPY_BODY64) in
 let sub=SPECL[pc;r]MUSL_COPY_LATCH in
 let endaddr=prove(`!p:int64. !r. 64<=r ==> word_add (word_add p (word 64)) (word(r-64))=word_add p (word r)`,
  SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `64<=r ==> 64+(r-64)=r`]) in
 let rules=[SOME_FLAGS;WORD_RULE `word_sub(word_add(p:int64)(word 64))(word 16)=word_add p (word 48)`] in
 let step t th=MP_TAC(REWRITE_RULE rules th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ASM_ARITH_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ARM_BIGSTEP_TAC MUSL_COPY_EXEC t THEN TRY(ASM_SIMP_TAC[endaddr] THEN NO_TAC)] in
 prove(goal,MATCH_MP_TAC num_WF THEN X_GEN_TAC r THEN DISCH_THEN(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN
   REWRITE_TAC rules THEN STRIP_TAC THEN ASM_CASES_TAC `r<=128` THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THENL
   [step "s1" (SPEC_ALL MUSL_COPY_TAIL) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    musl_source_words src r `64` `s0:armstate` THEN step "s1" body THEN
    MP_TAC(ISPECL[src;src;r;`64`;`r-64`;m;`s1:armstate`] MUSL_RAW_SLICE) THEN ANTS_TAC THENL
     [CONJ_TAC THENL[ASM_ARITH_TAC;ASM_REWRITE_TAC[]];DISCH_TAC] THEN
    MP_TAC(ISPECL[dst;src;m;`s1:armstate`] (GENL[dst;src;m;`s:armstate`]
     (INST[dst,`p:int64`;src,`q:int64`](SPEC_ALL MUSL_RAW_BLOCK)))) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    step "s2" sub THEN
    USE_THEN "IH" (fun ih->step "s3" (SPECL[pc;nd;ns;lr;m] (MP(SPEC `r-64` ih)
       (TAC_PROOF((["bound",ASSUME `64<=r`],`r-64<r`),ASM_ARITH_TAC))))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL[dst;src;`64`;`r-64`;m;`s3:armstate`]MUSL_RAW_APPEND) THEN
    ASM_SIMP_TAC[ARITH_RULE `64<=r ==> 64+(r-64)=r`]]);;
