let sha512_hw_loop_state = new_definition
 `sha512_hw_loop_state n src blocks initial i s <=>
      read X2 s=word(n-i) /\
      read X1 s=word_add src (word(128 * MIN (i+1) n)) /\
      read X3 s=word 0x2ff200 /\
      sha512_registers Q0 Q1 Q2 Q3 (sha512_stream_state blocks initial i) s /\
      sha512_input_regs (blocks(MIN i (n-1))) s`;;

let SHA512_PREFETCH_INDEX = prove
 (`!i n. i<n ==>
    0<n /\ MIN i (n-1)=i /\ MIN (i+1) n=i+1 /\
    (if n-(i+1)=0 then i else i+1)=MIN (i+1) (n-1) /\
    MIN ((i+1)+1) n = MIN (i+1) (n-1)+1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* One full hardware loop iteration, including the eight paired loads for
   the next iterations. On the final iteration the pipeline rereads the
   current block, so the entry never needs a readable block past the end. *)
let SHA512_LIVE_READS = prove
 (`!st s. sha512_registers Q0 Q1 Q2 Q3 st s <=>
   read Q0 s = FST(sha512_saved_vectors st) /\ read Q1 s = FST(SND(sha512_saved_vectors st)) /\
   read Q2 s = FST(SND(SND(sha512_saved_vectors st))) /\ read Q3 s = SND(SND(SND(sha512_saved_vectors st)))`,
 REWRITE_TAC[FORALL_PAIR_THM;sha512_registers;sha512_saved_vectors;FST;SND]);;

let SHA512_HW_PIPELINED_BODY = prove
 (`!pc src remaining initial msg incoming lookahead.
    lookahead=(if remaining=word 0 then src else word_add src (word 128)) ==>
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_sha512_hardware_mc /\ read PC s=word(pc+64) /\
         read X1 s=word_add src (word 128) /\ read X2 s=word_add remaining (word 1) /\
         read X3 s=word 0x2ff200 /\ sha512_registers Q0 Q1 Q2 Q3 initial s /\
         sha512_input_regs msg s /\ sha512_input_at lookahead incoming s /\ sha512_fips_constants_at s)
    (\s. read PC s=word(pc+2000) /\ read X1 s=word_add lookahead (word 128) /\
         read X2 s=remaining /\ read X3 s=word 0x2ff200 /\
         sha512_registers Q0 Q1 Q2 Q3 (sha512_fips_block initial msg) s /\ sha512_input_regs incoming s)
    (MAYCHANGE [PC;X1;X2;X3;X4] ,,
     MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25;Q26;Q27;Q28;Q29] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  let ist = `initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let kp = `word 0x2ff200:int64` in
  let k = `sha512_fips_k:num->int64` in
  let stem = SPECL [`pc+64`;kp;`src:int64`;`remaining:int64`;ist;
    `sha512_pair (sha512_fips_k 0) (sha512_fips_k 1)`] (REWRITE_RULE[SOME_FLAGS] SHA512_HW_LOOP_SETUP) in
  let round = INST [kp,`kp:int64`;k,`k:num->int64`;`lookahead:int64`,`src:int64`]
    (SPEC_ALL SHA512_HW_PIPELINED_ROUNDS) in
  let feed = SPECL [`pc+1984`;ist;`sha512_pair_work sha512_fips_k msg initial 40`] SHA512_HW_FEED_STEP in
  let exec = sha512_hardware_size,[||] in
  let words = map (fun i->CONV_RULE(RAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES]))
      (INST [mk_small_numeral i,`t:num`] sha512_message_word)) (0--15) in
  let concrete form bound =
    let th=ASSUME form in
    MAP_EVERY(fun i->ASSUME_TAC(REWRITE_RULE[WORD_ADD_0](CONV_RULE NUM_REDUCE_CONV
      (SPEC(mk_small_numeral i) th))))(0--(bound-1)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS;sha512_input_regs;sha512_input_at;sha512_fips_constants_at] THEN
  DISCH_THEN(fun look -> ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[SHA512_LIVE_READS] (ASSUME `sha512_registers Q0 Q1 Q2 Q3 initial s0`))) THEN
  concrete `!j. j<8 ==> read (memory :> bytes128(word_add lookahead (word(16*j)))) s0 =
            sha512_pair (word_bytereverse(incoming(2*j))) (word_bytereverse(incoming(2*j+1)))` 8 THEN
  concrete `!j. j<40 ==> read (memory :> bytes128(word(0x2ff200+16*j))) s0 =
            sha512_pair (sha512_fips_k(2*j)) (sha512_fips_k(2*j+1))` 1 THEN
  MP_TAC stem THEN ARM_BIGSTEP_TAC exec "s1" THENL
   [ASM_SIMP_TAC[SHA512_HW_SETUP_LOADED];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SHA512_SAVED_READS;SYM look;GSYM ADD_ASSOC;ARITH]) THEN
  MP_TAC round THEN ARM_BIGSTEP_TAC exec "s2" THENL
   [ASM_REWRITE_TAC(SHA512_LIVE_READS::GSYM WORD_ADD::words) THEN W(fun (_,g)->failwith("round entry: "^string_of_term g));ALL_TAC] THEN
  MP_TAC feed THEN ARM_BIGSTEP_TAC exec "s3" THENL
   [ASM_SIMP_TAC[SHA512_HW_FEED_STEP_LOADED;SHA512_SAVED_READS];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[sha512_fips_block;GSYM ADD_ASSOC;ARITH]));;

let SHA512_HW_INDEX_ARITH = prove
 (`!src:int64. !i n. i<n /\ n<2 EXP 57 ==>
    word_add (word(n-(i+1))) (word 1):int64 = word(n-i) /\
    ((word(n-(i+1)):int64=word 0) <=> n-(i+1)=0) /\
    word_add (word_add src (word(128*i))) (word 128)=word_add src (word(128*(i+1))) /\
    word_add (word_add src (word(128*MIN(i+1)(n-1)))) (word 128)=
       word_add src (word(128*MIN((i+1)+1)n)) /\
    word_add src (word(128*MIN(i+1)(n-1))) =
       (if word(n-(i+1)):int64=word 0 then word_add src (word(128*i))
        else word_add (word_add src (word(128*i))) (word 128))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`i:num`;`n:num`] SHA512_PREFETCH_INDEX) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(word(n-(i+1)):int64=word 0) <=> n-(i+1)=0` ASSUME_TAC THENL
    [MATCH_MP_TAC WORD_EQ_0 THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RIGHT_ADD_DISTRIB;LEFT_ADD_DISTRIB;MULT_CLAUSES;
     ARITH_RULE `i<n ==> n-(i+1)+1=n-i`] THEN
  ASM_CASES_TAC `n-(i+1)=0` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC);;

let SHA512_HW_INDEXED_BODY = prove
 (`!pc src n i blocks initial. i<n /\ n<2 EXP 57 ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_sha512_hardware_mc /\ read PC s=word(pc+64) /\
          sha512_hw_loop_state n src blocks initial i s /\ sha512_fips_constants_at s /\
          sha512_input_at (word_add src (word(128*MIN(i+1)(n-1)))) (blocks(MIN(i+1)(n-1))) s)
     (\s. read PC s=word(pc+2000) /\ sha512_hw_loop_state n src blocks initial (i+1) s)
     (MAYCHANGE [PC;X1;X2;X3;X4] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25;Q26;Q27;Q28;Q29] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  let state=`sha512_stream_state blocks initial i` in
  let site=`word_add src (word(128*i)):int64` in
  let next=`word_add src (word(128*MIN(i+1)(n-1))):int64` in
  let step=SPECL[`pc:num`;site;`word(n-(i+1)):int64`;state;`(blocks:num->num->int64) i`;
                 `(blocks:num->num->int64)(MIN(i+1)(n-1))`;next] SHA512_HW_PIPELINED_BODY in
  REPEAT GEN_TAC THEN DISCH_THEN(fun bounds ->
    let indices=CONJUNCTS(MATCH_MP(SPECL[`i:num`;`n:num`] SHA512_PREFETCH_INDEX)(CONJUNCT1 bounds)) in
    let geometry=CONJUNCTS(MATCH_MP(SPECL[`src:int64`;`i:num`;`n:num`] SHA512_HW_INDEX_ARITH) bounds) in
    let native=REWRITE_RULE[SOME_FLAGS](MATCH_MP step (last geometry)) in
    let rew=indices @ butlast geometry @ [REWRITE_RULE[ADD1](CONJUNCT2 sha512_stream_state)] in
    REWRITE_TAC(sha512_hw_loop_state::SOME_FLAGS::rew) THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC native THEN ARM_BIGSTEP_TAC (sha512_hardware_size,[||]) "s1" THENL
     [ASM_REWRITE_TAC rew THEN W(fun (_,g)->failwith("indexed entry: "^string_of_term g));ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC rew THEN W(fun(_,g)->failwith("indexed exit: "^string_of_term g))));;

(* The loop does not write memory. Carrying a single immutable snapshot
   preserves every table and block, including when input aliases constants. *)
let SHA512_HW_PIPELINED_LOOP = prove
 (`!pc src n blocks initial ram.
    0<n /\ n<2 EXP 57 /\
    (!x. read memory x=ram ==> sha512_fips_constants_at x /\
         !j. j<n ==> sha512_input_at (word_add src (word(128*j))) (blocks j) x)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_sha512_hardware_mc /\ read PC s=word(pc+64) /\
          sha512_hw_loop_state n src blocks initial 0 s /\ read memory s=ram)
     (\s. read PC s=word(pc+2004) /\ sha512_hw_loop_state n src blocks initial n s /\ read memory s=ram)
     (MAYCHANGE [PC;X1;X2;X3;X4] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25;Q26;Q27;Q28;Q29] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  let ist=`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let blocks=`blocks:num->num->int64` in
  let step=SPECL[`pc:num`;`src:int64`;`n:num`;`i:num`;blocks;ist] SHA512_HW_INDEXED_BODY in
  let exec=sha512_hardware_size,[||] in
  let back index=CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[GSYM ADD_ASSOC]
    (SPECL[`pc+2000`;mk_comb(`word:num->int64`,mk_comb(mk_comb(`(-):num->num->num`,`n:num`),index))] SHA512_HW_BRANCH)) in
  let expose=[sha512_hw_loop_state;SHA512_LIVE_READS;sha512_input_regs] in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "input"))) THEN
  SUBGOAL_THEN `~(n=0)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP_TAC `n:num` `pc+64` `pc+2000`
   `\i s. sha512_hw_loop_state n src blocks initial i s /\ read memory s=ram` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    USE_THEN "input"(fun th->
      let data=MATCH_MP(SPEC `s0:armstate` th)(ASSUME `read memory s0=ram`) in
      let i=SPEC `MIN(i+1)(n-1)` (CONJUNCT2 data) in
      let bound=MATCH_MP(ARITH_RULE `0<n ==> MIN(i+1)(n-1)<n`)(ASSUME `0<n`) in
      ASSUME_TAC(CONJUNCT1 data) THEN ASSUME_TAC(MATCH_MP i bound)) THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS] (MATCH_MP step (CONJ (ASSUME `i<n`) (ASSUME `n<2 EXP 57`)))) THEN
    ARM_BIGSTEP_TAC exec "s1" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN W(fun(_,g)->failwith("loop body exit: "^string_of_term g));
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC expose THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `~(word(n-i):int64=word 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[WORD_EQ_0;DIMINDEX_64;ARITH_RULE `n<2 EXP 57 ==> n-i<2 EXP 64`;
                   ARITH_RULE `i<n ==> ~(n-i=0)`];ALL_TAC] THEN
    MP_TAC(back `i:num`) THEN ARM_BIGSTEP_TAC exec "s1" THEN TRY(ASM_SIMP_TAC[SHA512_HW_BACK_LOADED] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    REWRITE_TAC expose THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[SUB_REFL](back `n:num`)) THEN ARM_BIGSTEP_TAC exec "s1" THEN TRY(ASM_SIMP_TAC[SHA512_HW_BACK_LOADED;SUB_REFL] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_REFL]]);;

(* Entry, loop and return of the linked hardware implementation, with one
   standard FIPS compression in the fold for every requested block. *)
let CLIENT_SHA512_HW_BLOCKS = prove
 (`!pc ctx src sp lr n initial input.
    pc=0x45e2c0 /\ 0<n /\ n<2 EXP 57 /\ aligned 16 sp /\
    nonoverlapping (sp,16) (ctx,64) /\ nonoverlapping (sp,16) (word pc,2016) /\
    nonoverlapping (sp,16) (src,128*n) /\ nonoverlapping (sp,16) (word 0x2ff200,640) /\
    nonoverlapping (ctx,64) (word pc,2016)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha512_hardware_mc /\ read PC s = word pc /\
           read X0 s=ctx /\ read X1 s=src /\ read X2 s=word n /\ read X30 s=lr /\
           read SP s=word_add sp (word 16) /\ sha512_state_at ctx initial s /\
           read (memory :> bytes(src,128*n)) s=input /\ sha512_fips_constants_at s)
      (\s. read PC s=lr /\ read SP s=word_add sp (word 16) /\ sha512_state_at ctx
          (sha512_stream_state (\i. sha512_packed_msg(sha512_bulk_word input i)) initial n) s)
      (MAYCHANGE [PC;SP;X1;X2;X3;X4] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25;Q26;Q27;Q28;Q29] ,,
       MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,16);memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  let st=`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let blocks=`\i. sha512_packed_msg(sha512_bulk_word input i)` in
  let enter=SPECL[`pc:num`;`ctx:int64`;`src:int64`;`sp:int64`;st;`sha512_packed_msg(sha512_bulk_word input 0)`;`saved29:int64`] SHA512_HW_OPEN in
  let loop=CONV_RULE(DEPTH_CONV BETA_CONV)(SPECL[`pc:num`;`src:int64`;`n:num`;blocks;st;`read memory s1`]
        (REWRITE_RULE[SOME_FLAGS] SHA512_HW_PIPELINED_LOOP)) in
  let close=SPECL[`pc+2004`;`sp:int64`;`ctx:int64`;`lr:int64`;list_mk_comb(`sha512_stream_state`,[blocks;st;`n:num`]);`saved29:int64`] SHA512_HW_CLOSE in
  let exec=sha512_hardware_size,[||] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun guards->
  let pc=CONJUNCT1 guards in
  STRIP_ASSUME_TAC(CONJUNCT2 guards) THEN
  SUBGOAL_THEN `128<=128*n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (src,128*n) (sp:int64,16)` ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word 0x2ff200:int64,640) (sp,16)` ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  ENSURES_PRESERVED_TAC "saved29" `X29` THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL[`src:int64`;`n:num`;`input:num`;`0`;`s0:armstate`] SHA512_BULK_READ_INPUT) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0] THEN DISCH_TAC THEN
  ABBREV_TAC `table=read (memory :> bytes(word 0x2ff200,640)) s0` THEN
  SUBGOAL_THEN `!t. read (memory :> bytes(word 0x2ff200,640)) t=table ==> sha512_fips_constants_at t`
      (LABEL_TAC "mapped_table") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(SPECL[`s0:armstate`;`t:armstate`] SHA512_FIPS_TABLE_UNCHANGED) THEN
    ASM_REWRITE_TAC[] THEN W(fun(_,g)->failwith("original constants: "^string_of_term g));
    ALL_TAC] THEN
  MP_TAC enter THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[ACCEPT_TAC pc;FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s1" THEN
  W(fun(_,g)->if name_of(fst(strip_comb g))="eventually" then ALL_TAC else
    ASM_SIMP_TAC[REWRITE_RULE[ADD_CLAUSES] SHA512_HW_OPEN_LOADED] THEN W(fun(_,g)->failwith("full prologue: "^string_of_term g))) THEN
  USE_THEN "mapped_table"(fun th->MP_TAC(SPEC `s1:armstate` th) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN W(fun(_,g)->failwith("constant persistence: "^string_of_term g)); DISCH_TAC]) THEN
  MP_TAC loop THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:armstate` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SPECL[`x:armstate`;`s1:armstate`;`src:int64`;`n:num`;`input:num`] SHA512_BULK_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN W(fun(_,g)->failwith("original loop image: "^string_of_term g));
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s2" THEN TRY(ASM_SIMP_TAC[sha512_hw_loop_state;sha512_stream_state;MULT_CLAUSES;
          ADD_CLAUSES;SUB_0;WORD_ADD_0;ARITH_RULE `0<n ==> MIN 1 n=1`;ARITH_RULE `MIN 0 n=0`] THEN NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[sha512_hw_loop_state]) THEN
  MP_TAC close THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s3" THEN TRY(ASM_SIMP_TAC[SHA512_HW_CLOSE_LOADED] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
