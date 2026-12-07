let SHA512_SCALAR_ITERATION = prove
 (`!pc ctx src sp limit a b c d e f g h msg.
    aligned 16 sp /\ nonoverlapping (sp,160) (word pc,3640) /\
    nonoverlapping (sp,160) (ctx,64) /\ nonoverlapping (sp,160) (src,128) /\
    nonoverlapping (sp,160) (word 0x2ff200,648) /\ nonoverlapping (ctx,64) (word pc,3640)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_mc /\ read PC s=word(pc+80) /\
          read X1 s=src /\ read SP s=sp /\ read X29 s=word_add sp (word 32) /\ read X30 s=word 0x2ff200 /\
          read (memory :> bytes64(word_add sp (word 128))) s=ctx /\
          read (memory :> bytes64(word_add sp (word 136))) s=limit /\
          sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 ((a,b,c,d),(e,f,g,h)) s /\
          sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) s /\ sha512_input_at src msg s /\
          sha512_fips_constants_at s /\ read (memory :> bytes64(word 0x2ff480)) s=word 0)
     (\s. read PC s=word(pc+3604) /\ read X0 s=ctx /\ read X1 s=word_add src (word 128) /\ read X2 s=limit /\
          read X30 s=word 0x2ff200 /\ (read ZF s <=> word_add src (word 128)=limit) /\
          sha512_state_at ctx (sha512_fips_block ((a,b,c,d),(e,f,g,h)) msg) s /\
          sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 (sha512_fips_block ((a,b,c,d),(e,f,g,h)) msg) s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X19;
                 X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
      MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,32);memory :> bytes(word_add sp (word 144),8);memory :> bytes(ctx,64)] ,,
      MAYCHANGE [events])`,
  let initial=`((a:int64,b:int64,c:int64,d:int64),(e:int64,f:int64,g:int64,h:int64))` in
  let num=mk_small_numeral in
  let kp=`word 0x2ff200:int64` in
  let norm th=REWRITE_RULE[WORD_ADD_0](CONV_RULE NUM_REDUCE_CONV
      (REWRITE_RULE[GSYM ADD_ASSOC;WORD_ADD_ASSOC_CONSTS;GSYM WORD_ADD] th)) in
  let enter=norm(SPECL[`pc+80`;`src:int64`;`word_add sp (word 32):int64`;kp;
                  `msg 0:int64`;`msg 1:int64`;`sha512_fips_k 0`;initial] SHA512_SCALAR_RELOAD) in
  let run=norm(INST[kp,`kp:int64`;`sha512_fips_k:num->int64`,`k:num->int64`;
               initial,`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)`] (SPEC_ALL CLIENT_SHA512_SCALAR_80_ROUNDS)) in
  let fips=CONV_RULE NUM_REDUCE_CONV(SPECL[num 40;`sha512_fips_k:num->int64`;`msg:num->int64`;initial] SHA512_SCALAR_PAIR_WORK) in
  let feed=norm(REWRITE_RULE[SOME_FLAGS](SPECL[`pc+3520`;`ctx:int64`;`sp:int64`;`word_add src (word 16):int64`;
                  `limit:int64`;kp;initial;rand(concl fips)] SHA512_SCALAR_FEED_STEP)) in
  let fact th=ASSUME_TAC(norm th) in
  let words def tm bound=
    let pairs=REWRITE_RULE[def](ASSUME tm) in
    MAP_EVERY(fun i->let pair=norm(SPEC(num i) pairs) in
     MAP_EVERY fact(CONJUNCTS(REWRITE_RULE[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);SHA512_PAIR_VIEWS] pair))) (0--(bound-1)) in
  let protect i =
    let goal=vsubst[num(8*i),`off:num`] `!base sp:int64. nonoverlapping (sp,160) (base,648) ==>
         nonoverlapping (word_add base (word off),8) (word_add sp (word 144),8)` in
    let sub=prove(goal,REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC) in
    ASSUME_TAC(CONV_RULE WORD_REDUCE_CONV(MATCH_MP(SPECL[kp;`sp:int64`]sub)
      (ASSUME `nonoverlapping (sp:int64,160) (word 0x2ff200,648)`))) in
  let exec=scalar_dispatch_size,[||] in
  let check label simp=W(fun(_,g)->if name_of(fst(strip_comb g))="eventually" then ALL_TAC
       else simp THEN W(fun(_,g)->failwith(label^": "^string_of_term g))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  words sha512_input_at `sha512_input_at src msg s0` 8 THEN
  words sha512_fips_constants_at `sha512_fips_constants_at s0` 40 THEN
  MAP_EVERY protect (0--80) THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[SHA512_SCALAR_MEMORY;sha512_scalar_memory]
     (ASSUME `sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) s0`))) THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[sha512_scalar_state]
     (ASSUME `sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 ((a,b,c,d),(e,f,g,h)) s0`))) THEN
  MP_TAC enter THEN ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s1" THEN check "scalar reload" (ASM_SIMP_TAC[SCALAR_RELOAD_LOADED;sha512_scalar_state]) THEN
  MP_TAC(REWRITE_RULE[fips] run) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;REWRITE_TAC[SHA512_SCALAR_LOOP_CONSTANTS]];ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s2" THEN check "scalar rounds" (REPEAT CONJ_TAC THEN
    TRY(CONV_TAC EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[sha512_scalar_state;WORD_ADD_0]) THEN
  MP_TAC feed THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s3" THEN check "scalar feed" (ASM_SIMP_TAC[SCALAR_FEED_STEP_LOADED;SHA512_SCALAR_MEMORY;sha512_scalar_memory]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[sha512_fips_block] THEN W(fun(_,g)->failwith("scalar exit: "^string_of_term g)));;

let SHA512_SCALAR_ITERATION_STATE =
  let vars,b=strip_forall(concl SHA512_SCALAR_ITERATION) in
  let state=`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let init=`((a:int64,b:int64,c:int64,d:int64),(e:int64,f:int64,g:int64,h:int64))` in
  let goal=list_mk_forall(fst(chop_list 5 vars)@[state;last vars],subst[state,init] b) in
  prove(goal,REWRITE_TAC[FORALL_PAIR_THM] THEN MATCH_ACCEPT_TAC SHA512_SCALAR_ITERATION);;

let SHA512_SCALAR_INDEXED_BODY = prove
 (`!pc src n ctx sp lr blocks initial i.
    i<n /\ n<2 EXP 57 /\ aligned 16 sp /\ nonoverlapping (sp,160) (word pc,3640) /\
    nonoverlapping (sp,160) (ctx,64) /\ nonoverlapping (sp,160) (src,128*n) /\
    nonoverlapping (sp,160) (word 0x2ff200,648) /\ nonoverlapping (ctx,64) (word pc,3640)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_mc /\ read PC s=word(pc+80) /\
          sha512_scalar_loop_state n src ctx sp lr blocks initial i s /\
          sha512_input_at (word_add src (word(128*i))) (blocks i) s /\
          sha512_fips_constants_at s /\ read (memory :> bytes64(word 0x2ff480)) s=word 0)
     (\s. read PC s=word(pc+3604) /\ sha512_scalar_loop_state n src ctx sp lr blocks initial (i+1) s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X19;
                 X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
      MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,32);memory :> bytes(word_add sp (word 144),8);memory :> bytes(ctx,64)] ,,
      MAYCHANGE [events])`,
  let addr=`word_add src (word(128*i)):int64` in let limit=`word_add src (word(128*n)):int64` in
  let bounds=`sha512_stream_state blocks initial i` in
  let step=SPECL[`pc:num`;`ctx:int64`;addr;`sp:int64`;limit;bounds;`(blocks:num->num->int64)i`] SHA512_SCALAR_ITERATION_STATE in
  let ptr=prove(`!s:int64. !i. word_add (word_add s (word(128*i))) (word 128)=word_add s (word(128*(i+1)))`,
                REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;LEFT_ADD_DISTRIB;MULT_CLAUSES]) in
  let exec=scalar_dispatch_size,[||] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `128*i+128<=128*n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `i+1<=n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  let done_word=MATCH_MP(SPECL[`src:int64`;`i+1`;`n:num`] SHA512_BULK_ADDRESS_EQ)
                        (CONJ(ASSUME `i+1<=n`)(ASSUME `n<2 EXP 57`)) in
  REWRITE_TAC[sha512_scalar_loop_state;REWRITE_RULE[ADD1](CONJUNCT2 sha512_stream_state);SOME_FLAGS] THEN
  MAP_EVERY(fun off->let goal=vsubst[mk_small_numeral off,`off:num`] `nonoverlapping (word_add sp (word off),8) (ctx:int64,64)` in
     SUBGOAL_THEN goal ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC]) [40;128;136] THEN
  ENSURES_INIT_TAC "s0" THEN MP_TAC(REWRITE_RULE[SOME_FLAGS;ptr;done_word] step) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s1" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `0<i+1`;ptr;done_word] THEN
  W(fun(_,g)->failwith("scalar iteration loop state: "^string_of_term g)));;

let SHA512_STATE_PAIR_READS = prove
 (`!ctx st s. sha512_state_at ctx st s <=>
    read (memory :> bytes128 ctx) s=FST(sha512_saved_vectors st) /\
    read (memory :> bytes128(word_add ctx (word 16))) s=FST(SND(sha512_saved_vectors st)) /\
    read (memory :> bytes128(word_add ctx (word 32))) s=FST(SND(SND(sha512_saved_vectors st))) /\
    read (memory :> bytes128(word_add ctx (word 48))) s=SND(SND(SND(sha512_saved_vectors st)))`,
 REWRITE_TAC[FORALL_PAIR_THM;sha512_state_at;sha512_saved_vectors;FST;SND]);;

let SHA512_SCALAR_BLOCK_LOOP = prove
 (`!pc ctx src sp lr n input initial refstate.
    0<n /\ n<2 EXP 57 /\ aligned 16 sp /\ nonoverlapping (sp,160) (word pc,3640) /\
    nonoverlapping (sp,160) (ctx,64) /\ nonoverlapping (sp,160) (src,128*n) /\
    nonoverlapping (sp,160) (word 0x2ff200,648) /\ nonoverlapping (ctx,64) (word pc,3640) /\
    nonoverlapping (ctx,64) (src,128*n) /\ nonoverlapping (ctx,64) (word 0x2ff200,648) /\
    sha512_fips_constants_at refstate
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_mc /\ read PC s=word(pc+80) /\
          sha512_scalar_loop_state n src ctx sp lr (\j. sha512_packed_msg(sha512_bulk_word input j)) initial 0 s /\
          read (memory :> bytes(src,128*n)) s=input /\
          read (memory :> bytes(word 0x2ff200,640)) s=read (memory :> bytes(word 0x2ff200,640)) refstate /\
          read (memory :> bytes64(word 0x2ff480)) s=word 0)
     (\s. read PC s=word(pc+3608) /\
          sha512_scalar_loop_state n src ctx sp lr (\j. sha512_packed_msg(sha512_bulk_word input j)) initial n s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X19;
                 X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
      MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,32);memory :> bytes(word_add sp (word 144),8);memory :> bytes(ctx,64)] ,,
      MAYCHANGE [events])`,
  let state=`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let blocks=`\j. sha512_packed_msg(sha512_bulk_word input j)` in
  let step=CONV_RULE(DEPTH_CONV BETA_CONV)(SPECL[`pc:num`;`src:int64`;`n:num`;`ctx:int64`;`sp:int64`;`lr:int64`;
                      blocks;state;`i:num`] (REWRITE_RULE[SOME_FLAGS] SHA512_SCALAR_INDEXED_BODY)) in
  let exec=scalar_dispatch_size,[||] in
  let expose=[sha512_scalar_loop_state;SHA512_STATE_PAIR_READS;SHA512_SCALAR_REGISTER_READS] in
  let back done_flag=CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[GSYM ADD_ASSOC](SPECL[`pc+3604`;done_flag] SHA512_SCALAR_BACK)) in
  let guarded label tac=fun((_,g)as goal)->try tac goal with Failure e->failwith(label^": "^e^" in "^string_of_term g) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n=0)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MAP_EVERY(fun first->MAP_EVERY(fun last->
     let tm=list_mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,[first;last]) in
     SUBGOAL_THEN tm ASSUME_TAC THENL [guarded "protected region" (REWRITE_TAC[WORD_RULE `word 0x2ff480=word_add (word 0x2ff200) (word 640):int64`] THEN NONOVERLAPPING_TAC);ALL_TAC])
    [`sp:int64,32`;`word_add sp (word 144):int64,8`;`ctx:int64,64`])
    [`src:int64,128*n`;`word 0x2ff200:int64,640`;`word 0x2ff480:int64,8`] THEN
  ABBREV_TAC `table=read (memory :> bytes(word 0x2ff200,640)) refstate` THEN
  ENSURES_WHILE_UP_TAC `n:num` `pc+80` `pc+3604`
   `\i s. sha512_scalar_loop_state n src ctx sp lr (\j. sha512_packed_msg(sha512_bulk_word input j)) initial i s /\
          read (memory :> bytes(src,128*n)) s=input /\
          read (memory :> bytes(word 0x2ff200,640)) s=table /\
          read (memory :> bytes64(word 0x2ff480)) s=word 0` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    (let mapped=MATCH_MP(SPECL[`refstate:armstate`;`s0:armstate`] SHA512_FIPS_TABLE_UNCHANGED)
      (CONJ(ASSUME `sha512_fips_constants_at refstate`)(TRANS (ASSUME `read (memory :> bytes(word 0x2ff200,640)) s0=table`)(SYM(ASSUME `read (memory :> bytes(word 0x2ff200,640)) refstate=table`)))) in
    let data=MATCH_MP(SPECL[`src:int64`;`n:num`;`input:num`;`i:num`;`s0:armstate`] SHA512_BULK_READ_INPUT)
      (CONJ(ASSUME `i<n`)(ASSUME `read (memory :> bytes(src,128*n)) s0=input`)) in
    ASSUME_TAC mapped THEN ASSUME_TAC data THEN MP_TAC step THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN guarded "iteration guard" (FIRST_ASSUM ACCEPT_TAC);ALL_TAC] THEN
    ARM_BIGSTEP_TAC exec "s1" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN W(fun(_,g)->failwith("scalar body persistence: "^string_of_term g)));
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN guarded "branch expose" (ASM_SIMP_TAC expose) THEN guarded "branch state" (ENSURES_INIT_TAC "s0") THEN
    MP_TAC(back `F`) THEN guarded "back transfer" (ARM_BIGSTEP_TAC exec "s1") THEN TRY(ASM_SIMP_TAC[SCALAR_BACK_LOADED] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    guarded "branch expose" (ASM_SIMP_TAC expose) THEN guarded "branch state" (ENSURES_INIT_TAC "s0") THEN
    MP_TAC(back `T`) THEN guarded "exit transfer" (ARM_BIGSTEP_TAC exec "s1") THEN TRY(ASM_SIMP_TAC[SCALAR_BACK_LOADED] THEN NO_TAC) THEN
    guarded "exit state" ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let CLIENT_SHA512_SCALAR_BLOCKS = prove
 (`!pc ctx src sp lr n initial input.
    pc=0x45d480 /\ 0<n /\ n<2 EXP 57 /\ aligned 16 sp /\
    nonoverlapping (sp,160) (word pc,3640) /\ nonoverlapping (sp,160) (ctx,64) /\
    nonoverlapping (sp,160) (src,128*n) /\ nonoverlapping (sp,160) (word 0x2ff200,648) /\
    nonoverlapping (ctx,64) (word pc,3640) /\ nonoverlapping (ctx,64) (src,128*n) /\
    nonoverlapping (ctx,64) (word 0x2ff200,648)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_mc /\ read PC s=word(pc+16) /\
          read X0 s=ctx /\ read X1 s=src /\ read X2 s=word n /\ read X30 s=lr /\ read SP s=word_add sp (word 160) /\
          sha512_state_at ctx initial s /\ sha512_fips_constants_at s /\
          read (memory :> bytes64(word 0x2ff480)) s=word 0 /\ read (memory :> bytes(src,128*n)) s=input)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 160) /\ sha512_state_at ctx
          (sha512_stream_state (\i. sha512_packed_msg(sha512_bulk_word input i)) initial n) s)
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X30] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,160);memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  let st=`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let byname theorem args =
    let th=SPEC_ALL theorem in
    INST(map(fun(name,tm)->tm,find(fun v->fst(dest_var v)=name)(frees(concl th)))args)th in
  let norm th=CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[GSYM ADD_ASSOC;WORD_ADD_ASSOC_CONSTS]th) in
  let enter=norm(byname SHA512_SCALAR_OPEN_SAVED ["pc",`pc+16`;"count",`word n:int64`;"initial",st]) in
  let loop=REWRITE_RULE[SOME_FLAGS] (SPECL[`pc:num`;`ctx:int64`;`src:int64`;`sp:int64`;`lr:int64`;`n:num`;
          `input:num`;st;`s1:armstate`] SHA512_SCALAR_BLOCK_LOOP) in
  let close=norm(byname SHA512_SCALAR_CLOSE_RESTORED ["pc",`pc+3608`]) in
  let exec=scalar_dispatch_size,[||] in
  let nonoverlap=REWRITE_TAC[WORD_RULE `word 0x2ff480=word_add (word 0x2ff200) (word 640):int64`] THEN NONOVERLAPPING_TAC in
  let guard n tac=fun((_,g)as goal)->try tac goal with Failure e->failwith(n^": "^e^" in "^string_of_term g) in
  let checked label tac = W(fun(_,g)->if name_of(fst(strip_comb g))="eventually" then ALL_TAC
     else tac THEN W(fun(_,g)->failwith(label^": "^string_of_term g))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun guards->
  let pc=CONJUNCT1 guards in STRIP_ASSUME_TAC(CONJUNCT2 guards) THEN
  MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j)(mk_const("X"^string_of_int j,[]))) (19--29) THEN
  MAP_EVERY(fun a->let g=list_mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,
      [a;`word_add sp (word 32):int64,112`]) in SUBGOAL_THEN g ASSUME_TAC THENL[guard "opening slot" nonoverlap;ALL_TAC])
     [`src:int64,128*n`;`word 0x2ff200:int64,640`;`word 0x2ff480:int64,8`] THEN
  MAP_EVERY(fun j->let off=if j=29 then 32 else 48+8*(j-19) in
     let g=vsubst[mk_small_numeral off,`off:num`] `nonoverlapping (word_add sp (word off),8) (ctx:int64,64)` in
     SUBGOAL_THEN g ASSUME_TAC THENL[nonoverlap;ALL_TAC]) (19--29) THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `table=read (memory :> bytes(word 0x2ff200,640)) s0` THEN
  SUBGOAL_THEN `!t. read (memory :> bytes(word 0x2ff200,640)) t=table ==> sha512_fips_constants_at t`
   (LABEL_TAC "mapped_table") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(SPECL[`s0:armstate`;`t:armstate`] SHA512_FIPS_TABLE_UNCHANGED) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[SHA512_STATE_PAIR_READS](ASSUME `sha512_state_at ctx initial s0`))) THEN
  MP_TAC enter THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[pc] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;nonoverlap];ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s1" THEN checked "scalar prologue" (ASM_SIMP_TAC[SCALAR_OPEN_LOADED]) THEN
  USE_THEN "mapped_table"(fun th->MP_TAC(SPEC `s1:armstate` th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN W(fun(_,g)->failwith("opening constant image: "^string_of_term g));DISCH_TAC]) THEN
  MP_TAC loop THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN guard "scalar loop guard" (FIRST_ASSUM ACCEPT_TAC);ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s2" THEN checked "scalar loop entry" (ASM_SIMP_TAC[sha512_scalar_loop_state;sha512_stream_state;
      MULT_CLAUSES;WORD_ADD_0;LT_REFL;SHA512_SCALAR_STREAM_LIMIT;SHA512_STATE_PAIR_READS]) THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[sha512_scalar_loop_state;SHA512_STATE_PAIR_READS]
    (ASSUME `sha512_scalar_loop_state n src ctx sp lr (\i. sha512_packed_msg(sha512_bulk_word input i)) initial n s2`))) THEN
  MP_TAC close THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s3" THEN checked "scalar restore" (ASM_SIMP_TAC[SCALAR_CLOSE_LOADED]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SHA512_STATE_PAIR_READS] THEN W(fun(_,g)->failwith("scalar public return: "^string_of_term g))));;
