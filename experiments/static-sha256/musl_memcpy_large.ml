(* The entry copies the first 16 bytes before selecting the aligned pipeline.
   For destination nibble a, h = 16 - a bytes precede the proved suffix. *)
let MUSL_ALIGN_MASK=prove
 (`!p:int64. word_and p (word 0xfffffffffffffff0)=word_sub p (word_and p (word 15))`,GEN_TAC THEN CONV_TAC WORD_BLAST);;

let MUSL_RAW_FIRST16=prove
 (`!p q m s. read(memory :> bytes64 p)(s:armstate)=musl_reference_word m q /\
    read(memory :> bytes64(word_add p (word 8)))s=musl_reference_word m (word_add q (word 8))
    ==> read(memory :> bytes(p,16))s=musl_reference m q 16`,
 REPEAT GEN_TAC THEN REWRITE_TAC[musl_reference;musl_reference_word;READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
 GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV)[ARITH_RULE `16=8+8`] THEN REWRITE_TAC[READ_BYTES_COMBINE;MUSL_RAW64] THEN ASM_REWRITE_TAC[]);;

let musl_start_case a =
 let n=mk_small_numeral in let h=16-a and src=`src:int64` and dst=`dst:int64` in
 let pred=musl_regs musl_pending(musl_words(musl_offset src h)) in
 let goal=vsubst[n a,`a:num`;n h,`h:num`;mk_abs(`s:armstate`,pred),`pending:armstate->bool`]
  `128<r+h /\ r+h<=65535 /\ val(word_and dst (word 15):int64)=a /\
     nonoverlapping(dst,r+h)(word pc,396) /\ nonoverlapping(dst,r+h)(src,r+h)
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=word pc /\
            read X0 s=dst /\ read X1 s=src /\ read X2 s=word(r+h) /\
            read(memory :> bytes(src,r+h))s=musl_reference m src (r+h))
       (\s. read PC s=(if r<=128 then word(pc+344) else word(pc+304)) /\
            read X1 s=word_add (word_add src (word h)) (word 48) /\ read X3 s=word_sub (word_add dst (word h))(word 16) /\
            read X2 s=word_sub(word r)(word 128) /\ read X4 s=word_add (word_add src (word h))(word r) /\
            read X5 s=word_add (word_add dst (word h))(word r) /\ pending s /\
            read(memory :> bytes(dst,16))s=musl_reference m src 16)
       (MAYCHANGE [PC;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE[events] ,,
        MAYCHANGE[memory :> bytes(dst,16)])` in
 let total=mk_binop `(+)` `r:num` (n h) in
 let rel k=WORD_RULE(mk_eq(mk_binop `word_add:int64->int64->int64` (mk_binop `word_sub:int64->int64->int64` `p:int64` (mk_comb(`word:num->int64`,n a)))
         (mk_comb(`word:num->int64`,n k)),musl_offset `p:int64` (k-a))) in
 let mask=mk_eq(`word_and dst (word 15):int64`,mk_comb(`word:num->int64`,n a)) in
 let normalized=[ASSUME mask;MUSL_ALIGN_MASK;WORD_ADD_0;WORD_SUB_0;WORD_ADD_ASSOC_CONSTS] @ map rel [16;24;32;40;48;56;64;72] in
 let normalize=REWRITE_RULE normalized in
 let clean name (asl,w)=let rules=map snd asl in
   let newread th=let l,r=dest_eq(concl th) in
     if aconv(rand l)(mk_var(name,`:armstate`)) && can(find_term(fun t->is_const t && fst(dest_const t)="memory"))r
     then CONV_RULE(RAND_CONV(REWRITE_CONV rules))th else failwith "unchanged" in
   MAP_EVERY ASSUME_TAC(mapfilter newread rules)(asl,w) in
 let step i=let name="s"^string_of_int i in
   ARM_VERBOSE_STEP_TAC MUSL_COPY_EXEC name THEN RULE_ASSUM_TAC(normalize o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o normalize)
   THEN clean name THEN DISCARD_OLDSTATE_TAC name in
 let lower j=MP_TAC(ISPECL[src;src;total;n j;`m:int64->byte`;`s0:armstate`]MUSL_RAW_WORD) THEN
    ANTS_TAC THENL[CONJ_TAC THENL[ASM_ARITH_TAC;ASM_REWRITE_TAC[]];REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC] in
 let value t=SUBGOAL_THEN (mk_eq(mk_comb(`val:int64->num`,mk_comb(`word:num->int64`,t)),t)) ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] in
 let adjust=WORD_RULE(mk_eq(mk_binop `word_add:int64->int64->int64` (mk_comb(`word:num->int64`,total)) (mk_comb(`word:num->int64`,n a)),
                `word(r+16):int64`)) in
 GEN_ALL(prove(goal,BETA_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
   SUBGOAL_THEN mask ASSUME_TAC THENL[ASM_REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
   value total THEN value `r+16` THEN value `r:num` THEN
   ENSURES_INIT_TAC "s0" THEN MAP_EVERY lower (setify([0;8]@map(fun i->h+8*i)(0--7))) THEN
   MAP_EVERY step (1--3) THEN
   SUBGOAL_THEN (vsubst[total,`n:num`]`128<=n /\ ~(val(word_sub(word n:int64)(word 128))=0)`)
     (fun take->step 4 THEN RULE_ASSUM_TAC(REWRITE_RULE[take])) THENL
   [REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0;GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN MAP_EVERY (fun i->step i THEN RULE_ASSUM_TAC(REWRITE_RULE[adjust])) (5--16) THEN
   SUBGOAL_THEN `(~(144<=r+16 /\ ~(val(word_sub(word(r+16):int64)(word 144))=0))) <=> r<=128`
     ASSUME_TAC THENL
    [REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0;GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_ARITH_TAC;ALL_TAC] THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC normalized THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REPEAT CONJ_TAC THEN
   TRY(MATCH_MP_TAC MUSL_RAW_FIRST16 THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   CONV_TAC WORD_RULE));;

let musl_full_case a =
 let h=mk_small_numeral(16-a) and src=`src:int64` and dst=`dst:int64` and m=`m:int64->byte` and r=`r:num` and pc=`pc:num` and lr=`lr:int64` in
 let total=mk_binop `(+)` r h in
 let goal=vsubst[h,`h:num`;mk_small_numeral a,`a:num`]
  `128<r+h /\ r+h<=65535 /\ val(word_and dst(word 15):int64)=a /\ nonoverlapping(dst,r+h)(word pc,396) /\ nonoverlapping(dst,r+h)(src,r+h)
   ==> ensures arm (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=word pc /\
      read X0 s=dst /\ read X1 s=src /\ read X2 s=word(r+h) /\ read X30 s=lr /\ read(memory :> bytes(src,r+h))s=musl_reference m src (r+h))
      (\s. read PC s=lr /\ read X0 s=dst /\ read(memory :> bytes(dst,r+h))s=musl_reference m src (r+h))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE[memory :> bytes(dst,r+h)])` in
 let rules=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_SIMD_REGS;MODIFIABLE_GPRS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
 let prefix=SPEC_ALL(musl_start_case a) and suffix=SPECL[r;pc;musl_offset dst(16-a);musl_offset src(16-a);lr;m] MUSL_COPY_SUFFIX in
 let step name th=MP_TAC(REWRITE_RULE rules th) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ASM_ARITH_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ARM_BIGSTEP_TAC MUSL_COPY_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
 GEN_ALL(prove(goal,REWRITE_TAC rules THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN step "s1" prefix THEN
  MP_TAC(ISPECL[src;src;total;h;r;m;`s1:armstate`]MUSL_RAW_SLICE) THEN ANTS_TAC THENL[CONJ_TAC THENL[ASM_ARITH_TAC;ASM_REWRITE_TAC[]];DISCH_TAC] THEN
  MP_TAC(ISPECL[dst;src;`16`;`0`;h;m;`s1:armstate`]MUSL_RAW_SLICE) THEN REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES] THEN ANTS_TAC THENL[CONJ_TAC THENL[ARITH_TAC;ASM_REWRITE_TAC[]];DISCH_TAC] THEN
  step "s2" suffix THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[dst;src;h;r;m;`s2:armstate`]MUSL_RAW_APPEND) THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD_SYM]));;

let MUSL_COPY_LARGE_REFERENCE =
 let a=`a:num` and n=`n:num` and dst=`dst:int64` in
 let goal=`!pc dst src n lr m. 128<n /\ n<=65535 /\ val(word_and dst (word 15):int64)=a /\
      nonoverlapping(dst,n)(word pc,396) /\ nonoverlapping(dst,n)(src,n)
   ==> ensures arm (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=word pc /\
     read X0 s=dst /\ read X1 s=src /\ read X2 s=word n /\ read X30 s=lr /\ read(memory :> bytes(src,n))s=musl_reference m src n)
     (\s. read PC s=lr /\ read X0 s=dst /\ read(memory :> bytes(dst,n))s=musl_reference m src n)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE[memory :> bytes(dst,n)])` in
 let one i=let k=mk_small_numeral(16-i) in let r=mk_binop `(-):num->num->num` n k in
   let run=INST[r,`r:num`](SPEC_ALL(musl_full_case i)) in
   prove(vsubst[mk_small_numeral i,a]goal,REPEAT GEN_TAC THEN STRIP_TAC THEN
     SUBGOAL_THEN(mk_eq(mk_binop `(+)` r k,n)) ASSUME_TAC THENL[ASM_ARITH_TAC;ALL_TAC] THEN
     MP_TAC run THEN ASM_REWRITE_TAC[]) in
 let rows=map one (0--15) in
 let all=prove(mk_forall(a,mk_imp(`a<16`,goal)),CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC rows) in
 let mask=`val(word_and dst(word 15):int64)` in
 let _,body=strip_forall(concl(SPEC_ALL(hd rows))) in
 let guards,e=dest_imp body in
 let guard=list_mk_conj(filter(fun t->not(can(find_term(fun x->aconv x mask))t))(conjuncts guards)) in
 let bound=prove(`val(word_and dst(word 15):int64)<16`,
  MP_TAC(ISPECL[dst;`word 15:int64`] (CONJUNCT2 VAL_WORD_AND_LE)) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ARITH_TAC) in
 GEN_ALL(prove(mk_imp(guard,e),STRIP_TAC THEN MP_TAC(SPECL[`pc:num`;dst;`src:int64`;n;`lr:int64`;`m:int64->byte`](MP(SPEC mask all)bound)) THEN ASM_REWRITE_TAC[]));;

let MUSL_COPY_LARGE =
 let run=SPEC_ALL MUSL_COPY_LARGE_REFERENCE in let g,e=dest_imp(concl run) in
 let data=`data:num` and snap=`musl_reference m src n` in
 GEN_ALL(prove(mk_imp(g,subst[data,snap]e),DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
   MP_TAC(SPEC `s0:armstate`(REWRITE_RULE[ensures](INST[`read memory(s0:armstate)`,`m:int64->byte`](MP run (ASSUME g))))) THEN
   ASM_REWRITE_TAC[musl_reference;GSYM READ_COMPONENT_COMPOSE]));;
