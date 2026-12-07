(* The subtraction of a sum of two squares may see a 53-bit subtrahend.
   The native 16p bias is still larger than all five limbs. *)
let EDWARDS_DIFFERENCE_NUMBER = prove
 (`!a b. (!i. i<5 ==> b i<2 EXP 53) ==>
     dalek_field51_number(dalek_field51_raw a b) + dalek_field51_number b =
     dalek_field51_number a + 16*(2 EXP 255-19)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[dalek_field51_number;dalek_field51_value;dalek_field51_raw;dalek_field51_bias] THEN
  FIRST_X_ASSUM(fun h->MAP_EVERY(MP_TAC o C SPEC h o mk_small_numeral)(0--4)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let EDWARDS_WIDE_SUB_RESIDUE = prove
 (`!a b. dalek_field51_bound 53 b ==>
     dalek_field51_residue(dalek_field51_diff a b)=dalek_rfc_sub(dalek_field51_residue a)(dalek_field51_residue b)`,
  let cancel=REWRITE_RULE[CONG](NUMBER_RULE `!x y z n. (x+z == y+z)(mod n) ==> (x==y)(mod n)`) in
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_field51_bound;dalek_field51_residue] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`a:num->num`;`b:num->num`] DALEK_FIELD51_CARRY) THEN
  MP_TAC(SPECL[`a:num->num`;`b:num->num`] EDWARDS_DIFFERENCE_NUMBER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(dalek_field51_number(dalek_field51_diff a b)+dalek_field51_number b) +
                (2 EXP 255-19)*(dalek_field51_raw a b 4 DIV 2 EXP 51) =
                dalek_field51_number a + 16*(2 EXP 255-19)`
   (MP_TAC o AP_TERM `\v. v MOD(2 EXP 255-19)`) THENL [ASM_ARITH_TAC;REWRITE_TAC[MOD_MULT_ADD] THEN DISCH_TAC] THEN
  MP_TAC(SPECL[`dalek_field51_number(dalek_field51_diff a b)`;`dalek_rfc_sub(dalek_field51_number a)(dalek_field51_number b)`;
               `dalek_field51_number b`;`2 EXP 255-19`] cancel) THEN
  ASM_REWRITE_TAC[DALEK_RFC_SUB_ADD;dalek_rfc_sub;MOD_MOD_REFL]);;
let EDWARDS_DIFF_LIMB_BOUND = prove
 (`!a b. dalek_field51_bound 53 a ==> dalek_field51_bound 52 (dalek_field51_diff a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_field51_bound] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. j<5 ==> dalek_field51_raw a b j DIV 2 EXP 51 < 32` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN SIMP_TAC[RDIV_LT_EQ;EXP_EQ_0;ARITH_EQ] THEN
    REWRITE_TAC[dalek_field51_raw;dalek_field51_bias] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[dalek_field51_diff] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `4`);FIRST_X_ASSUM(MP_TAC o SPEC `i-1`)] THEN ASM_ARITH_TAC);;
let edwards_completed_double_limbs = new_definition
 `edwards_completed_double_limbs (x,y,z) =
   let xx=dalek_pow2k_limbs x 1 and yy=dalek_pow2k_limbs y 1 and zz=dalek_pow2k_limbs z 1 and
       ss=dalek_pow2k_limbs (\i. x i+y i) 1 in
   let sum=(\i. xx i+yy i) and diff=dalek_field51_diff yy xx in
   dalek_field51_diff ss sum,sum,diff,dalek_field51_diff (\i. 2*zz i) diff`;;
let edwards_completed_double = new_definition
 `edwards_completed_double (x,y,z) =
   let p=2 EXP 255-19 in let xx=x EXP 2 MOD p and yy=y EXP 2 MOD p and zz=z EXP 2 MOD p and
       ss=((x+y) MOD p) EXP 2 MOD p in
   let sum=(xx+yy) MOD p and diff=dalek_rfc_sub yy xx in
   dalek_rfc_sub ss sum,sum,diff,dalek_rfc_sub((2*zz) MOD p)diff`;;
let EDWARDS_COMPLETED_DOUBLE_RESIDUES = prove
 (`!x y z. (!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52) ==>
   edwards_coordinates(edwards_completed_double_limbs(x,y,z)) =
   edwards_completed_double(dalek_field51_residue x,dalek_field51_residue y,dalek_field51_residue z)`,
  let sq f=list_mk_comb(`dalek_pow2k_limbs`,[f;`1`]) in
  let add f g=mk_abs(`i:num`,mk_binary "+"(mk_comb(f,`i:num`),mk_comb(g,`i:num`))) in
  let x=`x:num->num` and y=`y:num->num` and z=`z:num->num` in
  let xx=sq x and yy=sq y and zz=sq z and ss=sq(add x y) in
  let diff=list_mk_comb(`dalek_field51_diff`,[yy;xx]) in
  let steps=CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY(fun(f,g)->let th=SPECL[f;g] EDWARDS_WIDE_SUB_RESIDUE in
    SUBGOAL_THEN(lhand(concl th))(ASSUME_TAC o MP th) THENL [DALEK_FIELD51_BOUND_TAC;ALL_TAC])
    [yy,xx;ss,add xx yy;add zz zz,diff] THEN
  REWRITE_TAC[edwards_coordinates;edwards_completed_double_limbs;edwards_completed_double;
              LET_DEF;LET_END_DEF;ARITH_RULE `2*n=n+n`] THEN
  REPEAT(CHANGED_TAC(CONV_TAC(REDEPTH_CONV ETA_CONV) THEN ASM_REWRITE_TAC[el 0 steps;el 2 steps])) THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;
let EDWARDS_COMPLETED_DOUBLE_RANGES = prove
 (`!x y z. (!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52) ==>
   edwards_completed_in_range(edwards_completed_double_limbs(x,y,z))`,
  let x=`x:num->num` and y=`y:num->num` and z=`z:num->num` in
  let sq f=list_mk_comb(`dalek_pow2k_limbs`,[f;`1`]) and
      df a b=list_mk_comb(`dalek_field51_diff`,[a;b]) in
  let xx=sq x and yy=sq y and zz=sq z and ss=sq `\i:num. x i+y i` in
  let twice=mk_abs(`i:num`,mk_binary "*"(mk_small_numeral 2,mk_comb(zz,`i:num`))) in
  let sum=mk_abs(`i:num`,mk_binary "+"(mk_comb(xx,`i:num`),mk_comb(yy,`i:num`))) in
  let need bits f=mk_comb(mk_comb(`dalek_field51_bound`,mk_small_numeral bits),f) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY(fun (bits,f)->SUBGOAL_THEN(need bits f)(ASSUME_TAC o REWRITE_RULE[dalek_field51_bound]) THENL
    [DALEK_FIELD51_BOUND_TAC;ALL_TAC]) [53,sum;52,zz;52,df yy xx] THEN
  SUBGOAL_THEN(need 53 twice) ASSUME_TAC THENL
   [REWRITE_TAC[dalek_field51_bound] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun h->try let l=MP(SPEC `i:num` h)(ASSUME `i<5`) in
      if aconv(lhand(concl l))(mk_comb(zz,`i:num`)) then MP_TAC l else failwith "square z"
      with Failure _->failwith "square z") THEN ARITH_TAC;ALL_TAC] THEN
  MAP_EVERY(fun (f,g)->let th=SPECL[f;g] EDWARDS_DIFF_LIMB_BOUND in
    SUBGOAL_THEN(lhand(concl th))(fun h->ASSUME_TAC(REWRITE_RULE[dalek_field51_bound](MP th h))) THENL
     [FIRST_ASSUM ACCEPT_TAC ORELSE DALEK_FIELD51_BOUND_TAC;ALL_TAC]) [ss,sum;twice,df yy xx] THEN
  REWRITE_TAC[edwards_completed_in_range;edwards_completed_double_limbs;LET_DEF;LET_END_DEF] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  EVERY_ASSUM(fun h->try MP_TAC(MP(SPEC `j:num` h)(ASSUME `j<5`)) with Failure _->ALL_TAC) THEN
  ARITH_TAC);;
