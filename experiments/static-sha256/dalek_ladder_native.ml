(* Place the linked differential routine in the actual scalar-loop frame. *)
let dalek_native_ladder_layout = new_definition
 `dalek_native_ladder_layout bb sp low seed <=>
    dalek_loop_geometry 0xb461b8 bb sp seed /\ aligned 16 low /\
    word_add low (word 1104) = sp /\ nonoverlapping (low,1104) (sp,352) /\
    ALLPAIRS nonoverlapping [(low,1104);(sp,352);(bb,16)]
      [(word 0xb461b8,716);(word 0xb46528,20);(word 0xb45adc,960);
       (word 0xb457d4,400);(word 0xb45f20,664);(word 0xad4f98,40);(seed,32)]`;;

let DALEK_LADDER_INPUT_RANGES = prove
 (`!pq peer. dalek_point_pair_valid pq ==> !i. i<5 ==>
    dalek_point_x(FST pq) i < 2 EXP 52 /\ dalek_point_z(FST pq) i < 2 EXP 52 /\
    dalek_point_x(SND pq) i < 2 EXP 52 /\ dalek_point_z(SND pq) i < 2 EXP 52 /\
    dalek_ladder_delta peer i < 2 EXP 52`,
  REWRITE_TAC[dalek_point_pair_valid;dalek_point_x;dalek_point_z] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DALEK_PEER_FIELD_BOUND;ARITH_RULE `i<5 ==> i<10 /\ 5+i<10`]);;

let CANDIDATE_DALEK_NATIVE_DIFFERENTIAL_CONTRACT =
  let fix = INST
    [`word_add sp (word 48):int64`,`p:int64`;`word_add sp (word 128):int64`,`q:int64`;
     `word_add sp (word 8):int64`,`difference:int64`;`dalek_ladder_delta peer`,`delta:num->num`;
     `dalek_point_x(FST(pq:(num->int64)#(num->int64)))`,`x:num->num`;
     `dalek_point_z(FST(pq:(num->int64)#(num->int64)))`,`z:num->num`;
     `dalek_point_x(SND(pq:(num->int64)#(num->int64)))`,`u:num->num`;
     `dalek_point_z(SND(pq:(num->int64)#(num->int64)))`,`w:num->num`;
     `word_add sp (word 256):int64`,`fp:int64`;`word(0xb461b8+520):int64`,`lr:int64`;
     `word 0:int64`,`r20:int64`;`word 0:int64`,`r21:int64`;`word(bitval b):int64`,`r23:int64`;
     `read X19 s0`,`r19:int64`;`word_add sp (word 128):int64`,`r22:int64`;`read X24 s0`,`r24:int64`;
     `read X25 s0`,`r25:int64`;`read X26 s0`,`r26:int64`;`read X28 s0`,`r28:int64`]
    (SPEC_ALL CANDIDATE_DALEK_DIFFERENTIAL_NATIVE) in
  let normalize = CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) in
  let code = [dalek_differential_code;DALEK_CODE_AS_MEMORY] @ map (fun th ->
    CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` th))
    [candidate_dalek_mul_mc;candidate_dalek_black_box_mc;candidate_dalek_differential_mc;
     candidate_dalek_pow2k_mc;candidate_dalek_fieldmul_mc] in
  let coords=map (fun (n,th) -> let off=mk_small_numeral n in
    prove(vsubst[off,`off:num`] `!sp pt s. dalek_field51_at (word_add sp (word off)) (FST pt) s /\
      dalek_field51_at (word_add sp (word(off+40))) (SND pt) s ==>
      dalek_ladder_point sp off (dalek_point_words pt) s`,
      REWRITE_TAC[FORALL_PAIR_THM;FST;SND] THEN CONV_TAC NUM_REDUCE_CONV THEN MATCH_ACCEPT_TAC th))
   [48,DALEK_FIELDS_AS_LEFT;128,DALEK_FIELDS_AS_RIGHT] in
  let unpacked=CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) o
    REWRITE_RULE[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] in
  let context = [dalek_loop_call;dalek_loop_return;dalek_loop_state;dalek_loop_live;C_ARGUMENTS] in
  let frame = [dalek_full_loop_frame;dalek_loop_caller_frame;SOME_FLAGS] in
  let prepared = CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)
    (REWRITE_RULE(WORD_ADD_ASSOC_CONSTS::code) fix) in
  prove(`!bb sp low seed raw peer. dalek_native_ladder_layout bb sp low seed
    ==> dalek_differential_contract 0xb461b8 bb sp seed raw peer
        dalek_differential_code dalek_point_pair_valid (dalek_native_step peer) low 1104`,
    REPEAT GEN_TAC THEN REWRITE_TAC[dalek_native_ladder_layout;dalek_loop_geometry;ALL;ALLPAIRS;
                                    dalek_differential_contract] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`b:bool`;`i:num`;`pq:(num->int64)#(num->int64)`] THEN DISCH_TAC THEN
    REWRITE_TAC(context @ code @ frame) THEN normalize THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (fst(EQ_IMP_RULE(SPEC_ALL DALEK_LEFT_AS_FIELDS)))) THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (fst(EQ_IMP_RULE(SPEC_ALL DALEK_RIGHT_AS_FIELDS)))) THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (fst(EQ_IMP_RULE(SPEC_ALL DALEK_PEER_AS_FIELD)))) THEN DISCH_TAC THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb457d4) candidate_dalek_pow2k_mc` ASSUME_TAC THENL
     [REWRITE_TAC code THEN normalize THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASSUM_LIST(fun hs -> MAP_EVERY (fun th -> let f,args=strip_comb(concl th) in
      if f=`dalek_field51_at` && (aconv(hd args) `word 0xad4f98:int64` || aconv(hd args) `word_add sp (word 8):int64`)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS(unpacked th)) else ALL_TAC) hs) THEN
    MAP_EVERY (fun (r,n) -> let off=mk_small_numeral n in let addr=mk_comb(`word:num->int64`,mk_small_numeral(0xad4f98+n)) in
      let claim=vsubst[r,`r:int64#num`;addr,`a:int64`] `nonoverlapping (r:int64#num) ((a:int64),8)` in
      SUBGOAL_THEN claim ASSUME_TAC THENL
       [GEN_REWRITE_TAC(RAND_CONV o LAND_CONV)
         [GSYM(WORD_ADD_CONV(list_mk_comb(`word_add:int64->int64->int64`,[`word 0xad4f98:int64`;mk_comb(`word:num->int64`,off)])))] THEN
        NONOVERLAPPING_TAC;ALL_TAC])
      (allpairs (fun r n->r,n) [`(low:int64,1104)`;`(word_add sp (word 48):int64,80)`;`(word_add sp (word 128):int64,80)`] [8;16;24;32]) THEN
    MP_TAC prepared THEN ANTS_TAC THENL
     [REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN
      W(fun (_,g) -> if is_forall g then
        MATCH_MP_TAC(CONV_RULE NUM_REDUCE_CONV DALEK_LADDER_INPUT_RANGES) THEN ASM_REWRITE_TAC[]
       else FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ARM_BIGSTEP_TAC CANDIDATE_DALEK_POW2K_EXEC "s1" THEN
    TRY (ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN normalize THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[dalek_native_step;LET_DEF;LET_END_DEF;FST;SND] THEN
    REPEAT CONJ_TAC THEN FIRST
     [MATCH_MP_TAC(hd coords) THEN ASM_REWRITE_TAC[ARITH];MATCH_MP_TAC(hd(tl coords)) THEN ASM_REWRITE_TAC[ARITH];
      REWRITE_TAC[DALEK_PEER_AS_FIELD;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN normalize THEN ASM_REWRITE_TAC[]]);;
(* In this concrete layout the iterator's 16-byte call frame ends at the
   ladder stack pointer, and the clamped scalar follows the 352-byte frame. *)
let DALEK_NATIVE_LADDER_LAYOUT_EXAMPLE = prove
 (`dalek_native_ladder_layout (word 0x10003ff0) (word 0x10004000)
                             (word 0x10003bb0) (word 0x10004160)`,
  REWRITE_TAC[dalek_native_ladder_layout;dalek_loop_geometry;ALL;ALLPAIRS;aligned;
              NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
(* All five linked instruction images and Dalek's 121666 constant coexist in
   one ARM state. Each instruction image is installed using its actual bytes. *)
let CANDIDATE_DALEK_NATIVE_IMAGES_INHABITED =
 let addrs = [0xb461b8,candidate_dalek_mul_mc;0xb46528,candidate_dalek_black_box_mc;
              0xb45adc,candidate_dalek_differential_mc;0xb457d4,candidate_dalek_pow2k_mc;
              0xb45f20,candidate_dalek_fieldmul_mc] in
 let word n=mk_comb(`word:num->int64`,mk_small_numeral n) in
 let lens = map (fun (_,mc) -> CONV_RULE (RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc)) addrs in
 let images=map2 (fun (addr,mc) th -> word addr,rhs(concl th),mk_comb(`num_of_bytelist`,lhs(concl mc))) addrs lens in
 let cells = images @ map (fun i -> word(0xad4f98+8*i),`8`,mk_small_numeral(if i=0 then 121666 else 0)) (0--4) in
 let put (a,n,x) s=vsubst [a,`a:int64`;n,`n:num`;x,`x:num`;s,`old:armstate`]
    `write(memory :> bytes(a,n)) x old` in
 let sep=prove
  (`!a:int64. !k b n. nonoverlapping(a,k)(b,n) ==> !v s. read(memory :> bytes(a,k))
       (write(memory :> bytes(b,n)) v s) = read(memory :> bytes(a,k)) s`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
 let separate (a,n,_) (b,m,_) = if aconv a b then [] else
   let th=SPECL[a;n;b;m] sep in
   [MP th (prove(lhand(concl th),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
        CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV))] in
 let writes=flat(allpairs separate cells cells) in
 let same=prove
  (`!a:int64. !k n s. k<=2 EXP 64 /\ n<2 EXP (8*k) ==>
      read(memory :> bytes(a,k))(write(memory :> bytes(a,k)) n s)=n`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE;WRITE_COMPONENT_COMPOSE] THEN
   CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN ASM_SIMP_TAC[READ_WRITE_BYTES;DIMINDEX_64;MOD_LT]) in
 let equals=map(fun (a,n,x) -> let t=SPEC_ALL(SPECL[a;n;x] same) in
   let bound=prove(lhand(concl t),CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
     if is_numeral x then CONV_TAC NUM_REDUCE_CONV else
     MP_TAC(SPEC(rand x) NUM_OF_BYTELIST_BOUND) THEN REWRITE_TAC(EXP_MULT::(ARITH_RULE `2 EXP 8=256`)::lens)) in
   GEN_ALL(MP t bound)) cells in
 let wordread=prove(`!a s. read(memory :> bytes64 a)s = word(read(memory :> bytes(a,8))s)`,
      REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE;asword;through;read]) in
 prove(`?s. dalek_native_ladder_layout (word 0x10003ff0) (word 0x10004000) (word 0x10003bb0) (word 0x10004160) /\
       aligned_bytes_loaded s (word 0xb461b8) candidate_dalek_mul_mc /\
       aligned_bytes_loaded s (word 0xb46528) candidate_dalek_black_box_mc /\ dalek_differential_code s`,
   EXISTS_TAC(itlist put cells `@s:armstate. T`) THEN
   REWRITE_TAC(DALEK_NATIVE_LADDER_LAYOUT_EXAMPLE::dalek_differential_code::DALEK_FIELD51_AT_COMPONENTS::
      DALEK_CODE_AS_MEMORY::wordread::lens) THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
   REWRITE_TAC(writes @ equals) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
