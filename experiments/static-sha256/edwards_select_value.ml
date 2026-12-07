let edwards_select_coordinate = new_definition
 `edwards_select_coordinate a off = dalek_field51_residue (\i. val((a:num->int64)(off+i)))`;;
let edwards_select_coordinates = new_definition
 `edwards_select_coordinates a = (edwards_select_coordinate a 0,edwards_select_coordinate a 5,
    edwards_select_coordinate a 10,edwards_select_coordinate a 15)`;;
let EDWARDS_SELECT_RESIDUE_EQ = prove
 (`!a b. (!i. i<5 ==> a i=b i) ==> dalek_field51_residue a=dalek_field51_residue b`,
  SIMP_TAC[dalek_field51_residue;dalek_field51_number;ARITH]);;
let EDWARDS_SELECT_SIGNED_RESIDUES =
 let f=`\i:num. val((a:num->int64)(15+i))` and zero=`\i:num. 0` in let neg=list_mk_comb(`dalek_field51_diff`,[zero;f]) in
 let bound=el 2(CONJUNCTS DALEK_DIFFERENTIAL_BOUNDS) and diff=el 1(CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES) in
 prove(`!a n. (!i. i<5 ==> val((a:num->int64)(15+i))<2 EXP 52) ==>
   edwards_select_coordinates(edwards_select_signed_row n a) =
     if n then (edwards_select_coordinate a 5,edwards_select_coordinate a 0,
                edwards_select_coordinate a 10,dalek_rfc_sub 0 (edwards_select_coordinate a 15))
     else edwards_select_coordinates a`,
 REPEAT GEN_TAC THEN DISCH_TAC THEN BOOL_CASES_TAC `n:bool` THENL
 [ALL_TAC;REWRITE_TAC[edwards_select_coordinates;edwards_select_coordinate;edwards_select_signed_row]] THEN
 SUBGOAL_THEN(mk_comb(mk_comb(`dalek_field51_bound`,`52`),f)) ASSUME_TAC THENL
  [ASM_REWRITE_TAC[dalek_field51_bound];ALL_TAC] THEN
 SUBGOAL_THEN(mk_comb(mk_comb(`dalek_field51_bound`,`52`),neg)) (ASSUME_TAC o REWRITE_RULE[dalek_field51_bound]) THENL
  [MATCH_MP_TAC(SPECL[zero;f]bound) THEN ASM_REWRITE_TAC[dalek_field51_bound;ARITH];ALL_TAC] THEN
 SUBGOAL_THEN `dalek_field51_residue (\i:num. 0)=0` ASSUME_TAC THENL
  [REWRITE_TAC[dalek_field51_residue;dalek_field51_number;dalek_field51_value] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
 MP_TAC(SPECL[zero;f]diff) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
 REWRITE_TAC[edwards_select_coordinates;edwards_select_coordinate;PAIR_EQ] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;ALL_TAC;
    FIRST_ASSUM(fun h->if is_eq(concl h) && fst(strip_comb(lhs(concl h)))=`dalek_field51_residue` && is_comb(rand(lhs(concl h))) &&
      fst(strip_comb(rand(lhs(concl h))))=`dalek_field51_diff` then ONCE_REWRITE_TAC[GSYM h] else failwith "difference")] THEN
 MATCH_MP_TAC EDWARDS_SELECT_RESIDUE_EQ THEN GEN_TAC THEN DISCH_TAC THEN
 ASM_SIMP_TAC[edwards_select_signed_row;ARITH_RULE `i<5 ==> 0+i<5 /\ (0+i)+5=5+i /\ ~(5+i<5) /\ 5+i<10 /\ (5+i)-5=0+i /\ ~(10+i<5) /\ ~(10+i<10) /\ 10+i<15 /\ ~(15+i<5) /\ ~(15+i<10) /\ ~(15+i<15) /\ (15+i)-15=i`;
   ARITH;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `x<2 EXP 52 ==> x<2 EXP 64`] THEN
 MATCH_MP_TAC MOD_LT THEN EVERY_ASSUM(fun h->try MP_TAC(MP(SPEC `i:num` h)(ASSUME`i<5`)) with Failure _->ALL_TAC) THEN ARITH_TAC);;
