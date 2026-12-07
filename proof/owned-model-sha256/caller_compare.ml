let OWNED_OCTETS_INJECTIVE = prove
 (`!x y:int256. (!j. j<32 ==>
      (word_subword x (8*j,8):byte)=word_subword y (8*j,8)) ==> x=y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_REWRITE_TAC I [WORD_EQ_BITS_ALT] THEN
  REWRITE_TAC[DIMINDEX_256] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i DIV 8` o check(is_forall o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN(MP_TAC o AP_TERM `bit (i MOD 8):byte->bool`)] THEN
  REWRITE_TAC[BIT_WORD_SUBWORD;DIMINDEX_8;ARITH_RULE `MIN 8 8=8`;ARITH;ARITH_RULE `i MOD 8 < 8`;ARITH_RULE `8*(i DIV 8)+i MOD 8=i`]);;

let OWNED_LOADER_DIGEST_DECISION =
  let byte rules =
    let simp=PURE_REWRITE_CONV[DIMINDEX_8;DIMINDEX_16;DIMINDEX_32;DIMINDEX_64;DIMINDEX_128;DIMINDEX_256]
      THENC NUM_REDUCE_CONV in
    CONV_RULE(DEPTH_CONV (fun tm ->
      let th=PART_MATCH (lhs o snd o dest_imp) WORD_SUBWORD_SUBWORD tm in
      CONV_RULE (LAND_CONV simp THENC REWRITE_CONV[IMP_CLAUSES] THENC RAND_CONV NUM_REDUCE_CONV) th)
      THENC rules) in
  let rec run i =
    let begin_step=if i=0 then 1 else if i=1 then 5 else 4*i+2 in
    let branch=if i=0 then 4 else 4*(i+1)+1 in
    ARM_STEPS_TAC OWNED_LOADER_EXEC (begin_step--(branch-1)) THEN
    FIRST_ASSUM(fun th ->
      if is_iff(concl th) && lhs(concl th)=mk_comb(`read ZF`,mk_var("s"^string_of_int(branch-1),`:armstate`))
      then
        let test=rhs(concl th) in
        let octet v=find_term (fun t->is_comb t && type_of t = `:byte` && mem v (frees t)) test in
        let x=octet `d:int256` and y=octet `e:int256` in
        let template=subst [`a:byte`,x;`b:byte`,y] test in
        let cmp=prove(mk_iff(template,`a:byte=b`),
          REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0] THEN CONV_TAC WORD_BLAST) in
        let trim=INST [x,`a:byte`;y,`b:byte`] cmp in
        ASSUME_TAC trim THEN ASSUME_TAC(REWRITE_RULE[trim] th) THEN ASM_CASES_TAC(mk_eq(x,y)) else failwith "native CMP") THENL
     [ARM_STEPS_TAC OWNED_LOADER_EXEC [branch] THEN
      (if i<31 then run(i+1) else
        SUBGOAL_THEN `d=e:int256` ASSUME_TAC THENL
         [MATCH_MP_TAC OWNED_OCTETS_INJECTIVE THEN CONV_TAC EXPAND_CASES_CONV THEN
          REWRITE_TAC[ARITH] THEN ASM_REWRITE_TAC[];
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);
      ARM_STEPS_TAC OWNED_LOADER_EXEC [branch] THEN
      SUBGOAL_THEN `~(d=e:int256)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[];
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]] in
  prove
   (`!pc lp expected d e. aligned 16 lp ==>
     ensures arm
      (\s. aligned_bytes_loaded s (word pc) owned_loader_mc /\ read PC s=word(pc+396) /\
           read SP s=lp /\ read X23 s=expected /\ read(memory :> bytes256(word_add lp(word 32))) s=d /\
           read(memory :> bytes256 expected) s=e)
      (\s. read PC s=(if d=e then word(pc+912) else word(pc+980)))
      (MAYCHANGE [PC;X8;X9;X10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
   EVERY_ASSUM(fun th->try
     STRIP_ASSUME_TAC(byte ALL_CONV (CONV_RULE(READ_MEMORY_SPLIT_CONV 5) th))
     with Failure _ -> ALL_TAC) THEN run 0);;
