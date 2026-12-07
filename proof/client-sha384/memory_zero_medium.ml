(* For a 97..112-byte call the initial unaligned store and the two aligned
   pairs jointly zero at least the first 64 bytes for every address. *)
let client_clear_middle off =
  let stat=vsubst[mk_small_numeral off,`off:num`]
   `!pc dst n lr. 97<=n /\ n<=112 /\ nonoverlapping (word pc,260) (dst,80) /\
      word_and dst (word 15)=word off ==>
      ensures arm
        (\s. aligned_bytes_loaded s (word pc) client_clear_mc /\ read PC s=word pc /\
             read X0 s=dst /\ read X1 s=word 0 /\ read X2 s=word n /\ read X30 s=lr)
        (\s. read PC s=word(pc+248) /\ read X0 s=dst /\ read X4 s=word_add dst (word n) /\
             read Q0 s=word 0 /\ (!i. i<64 ==> read (memory :> bytes8(word_add dst (word i))) s=word 0))
        (MAYCHANGE [PC;X1;X2;X3;X4] ,, MAYCHANGE [Q0] ,, MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes(dst,80)] ,, MAYCHANGE [events])` in
  let offtm=mk_small_numeral off in
  let address delta =
    WORD_RULE(vsubst [offtm,`off:num`;mk_small_numeral delta,`d:num`;
                      mk_small_numeral(delta-16-off),`r:num`]
      `word_add (word_sub (word_sub x (word off)) (word 16)) (word d) =
       word_add x (word r):int64`) in
  let addresses=map address [32;48;64;80] in
  let displacement=mk_numeral(Num.power_num (Num.num_of_int 2) (Num.num_of_int 64) +/
                              Num.num_of_int(off-80)) in
  let decrease=prove(vsubst [displacement,`k:num`;offtm,`off:num`]
      `word_add (word n) (word k) = word_sub (word(n+off)) (word 80):int64`,
      REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub (word_add x a) b=word_add x (word_sub a b):int64`] THEN
      CONV_TAC WORD_REDUCE_CONV) in
  let register_value i reg convert =
    let component=mk_comb(reg,mk_var("s"^string_of_int i,`:armstate`)) in
    FIRST_X_ASSUM(fun th -> if lhs(concl th)=component then ASSUME_TAC(convert th)
                             else failwith "expected memset register value") in
  let reduced rules = CONV_RULE(RAND_CONV WORD_REDUCE_CONV) o REWRITE_RULE rules in
  let cursor i = match i with
    | 6 -> register_value i `read X3` (REWRITE_RULE[CLIENT_CLEAR_ALIGNMENT;
               ASSUME(vsubst [offtm,`off:num`] `word_and dst (word 15):int64=word off`)])
    | 11 -> register_value i `read X2` (reduced
               [WORD_RULE `word_sub (word_add x a) (word_sub x b)=word_add a b:int64`])
    | 13 -> register_value i `read X2` (reduced
               [WORD_RULE `word_sub (word_add (word n) (word a)) (word b)=word_sub (word(n+a)) (word b):int64`])
    | _ -> ALL_TAC in
  let step i = ARM_SINGLE_STEP_TAC CLIENT_CLEAR_EXEC ("s"^string_of_int i) THEN cursor i THEN
    RULE_ASSUM_TAC(REWRITE_RULE addresses) THEN
    client_zero_project in
  let f=mk_small_numeral off in
  let bound=vsubst[f,`off:num`] `80<=n+off /\ (n+off)-80<64 /\ n+off<2 EXP 64` in
  prove(stat,REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `val(word n:int64)=n /\ ~ (val(word n:int64)<=96) /\ val(word n:int64)<160`
     STRIP_ASSUME_TAC THENL
      [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n<=112 ==> n<2 EXP 64`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `96<=n /\ ~(160<=n) /\ word_sub (word n:int64) (word 96)=word(n-96) /\ ~(val(word(n-96):int64)=0)`
       STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [ASM_ARITH_TAC;ASM_SIMP_TAC[WORD_SUB;ARITH_RULE `97<=n ==> 96<=n`] THEN NO_TAC;
         ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n<=112 ==> n-96<2 EXP 64`] THEN ASM_ARITH_TAC];ALL_TAC] THEN
    SUBGOAL_THEN bound STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN (vsubst[f,`off:num`] `word_sub (word(n+off):int64) (word 80)=word((n+off)-80) /\
       val(word((n+off)-80):int64)=(n+off)-80 /\ ~(64<=(n+off)-80)`) STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[WORD_SUB;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `k<64 ==> k<2 EXP 64`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
    REWRITE_TAC(SOME_FLAGS::(!simulation_precanon_thms)) THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY step (1--17) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[decrease] THEN CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0]);;

let _,clear_end_mc,CLEAR_END_EXEC=mk_sublist_of_mc "clear_end_mc" client_clear_mc
        (mk_small_numeral 248,mk_small_numeral 12) client_clear_size;;
let client_clear_end n =
  let stat=vsubst[mk_small_numeral n,`n:num`]
   `!pc dst lr. nonoverlapping (word pc,12) (dst,n) ==>
      ensures arm
        (\s. aligned_bytes_loaded s (word pc) clear_end_mc /\ read PC s=word pc /\ read X0 s=dst /\
             read X4 s=word_add dst (word n) /\ read X30 s=lr /\ read Q0 s=word 0 /\
             (!i. i<64 ==> read (memory :> bytes8(word_add dst (word i))) s=word 0))
        (\s. read PC s=lr /\ read X0 s=dst /\ read (memory :> bytes(dst,n)) s=0)
        (MAYCHANGE [PC] ,, MAYCHANGE [memory :> bytes(dst,n)] ,, MAYCHANGE [events])` in
  let step i = ARM_SINGLE_STEP_TAC CLEAR_END_EXEC ("s"^string_of_int i) THEN
    client_zero_project in
  prove(stat, REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(fun th -> if not(is_forall(concl th)) then failwith "prefix" else
       MAP_EVERY(fun i->ASSUME_TAC(REWRITE_RULE[WORD_ADD_0](CONV_RULE NUM_REDUCE_CONV(SPEC(mk_small_numeral i)th)))) (0--(n-65))) THEN
    MAP_EVERY step (1--3) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLIENT_ZERO_BYTES THEN CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0]);;

let CLIENT_MEMSET_MEDIUM_PREFIX = prove
 (`!off. off<16 ==> !pc dst n lr. 97<=n /\ n<=112 /\ nonoverlapping (word pc,260) (dst,80) /\
      word_and dst (word 15)=word off ==>
      ensures arm
        (\s. aligned_bytes_loaded s (word pc) client_clear_mc /\ read PC s=word pc /\
             read X0 s=dst /\ read X1 s=word 0 /\ read X2 s=word n /\ read X30 s=lr)
        (\s. read PC s=word(pc+248) /\ read X0 s=dst /\ read X4 s=word_add dst (word n) /\
             read Q0 s=word 0 /\ (!i. i<64 ==> read (memory :> bytes8(word_add dst (word i))) s=word 0))
        (MAYCHANGE [PC;X1;X2;X3;X4] ,, MAYCHANGE [Q0] ,, MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes(dst,80)] ,, MAYCHANGE [events])`,
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC(map client_clear_middle (0--15)));;

let CLIENT_MEMSET_MEDIUM_TAIL = prove
 (`!n. n<113 ==> 97<=n ==> !pc dst lr. nonoverlapping (word pc,12) (dst,n) ==>
      ensures arm
        (\s. aligned_bytes_loaded s (word pc) clear_end_mc /\ read PC s=word pc /\ read X0 s=dst /\
             read X4 s=word_add dst (word n) /\ read X30 s=lr /\ read Q0 s=word 0 /\
             (!i. i<64 ==> read (memory :> bytes8(word_add dst (word i))) s=word 0))
        (\s. read PC s=lr /\ read X0 s=dst /\ read (memory :> bytes(dst,n)) s=0)
        (MAYCHANGE [PC] ,, MAYCHANGE [memory :> bytes(dst,n)] ,, MAYCHANGE [events])`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC(map client_clear_end (97--112)));;

let CLIENT_CLEAR_TAIL_LOADED =
  ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_clear_mc clear_end_mc 248;;

let CLIENT_MEMSET_BOUNDED_ZERO = prove
 (`!n pc dst lr. n<=112 /\ nonoverlapping (word pc,260) (dst,n) ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_clear_mc /\ read PC s=word pc /\
           read X0 s=dst /\ read X1 s=word 0 /\ read X2 s=word n /\ read X30 s=lr)
      (\s. read PC s=lr /\ read X0 s=dst /\ read (memory :> bytes(dst,n)) s=0)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n<97` THENL
   [MATCH_MP_TAC(SPECL [`pc:num`;`dst:int64`;`lr:int64`]
       (MATCH_MP (SPEC `n:num` CLIENT_MEMSET_SMALL_ZERO) (ASSUME `n<97`))) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `n<113 /\ 97<=n /\ val (dst:int64) MOD 16<16` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MOD_LT_EQ;ARITH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  let head=SPECL [`pc:num`;`dst:int64`;`n:num`;`lr:int64`] (MATCH_MP
    (SPEC `val(dst:int64) MOD 16` CLIENT_MEMSET_MEDIUM_PREFIX) (ASSUME `val(dst:int64) MOD 16<16`)) in
  let tail=SPECL [`pc+248`;`dst:int64`;`lr:int64`] (MATCH_MP(MATCH_MP
    (SPEC `n:num` CLIENT_MEMSET_MEDIUM_TAIL) (ASSUME `n<113`)) (ASSUME `97<=n`)) in
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS] head) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NONOVERLAPPING_TAC;
      REWRITE_TAC[ARITH_RULE `15=2 EXP 4-1`;WORD_AND_MASK_WORD] THEN CONV_TAC NUM_REDUCE_CONV];ALL_TAC] THEN
  ARM_BIGSTEP_TAC CLIENT_CLEAR_EXEC "s1" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC tail THEN ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  ARM_BIGSTEP_TAC CLIENT_CLEAR_EXEC "s2" THEN TRY(ASM_SIMP_TAC[CLIENT_CLEAR_TAIL_LOADED] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
