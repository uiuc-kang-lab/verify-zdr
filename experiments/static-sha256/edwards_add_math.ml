(* The final coordinates use three summands in 2*ZZ+TT. The sharper
   multiplication bound keeps that coordinate within the next leaf's range. *)
let EDWARDS_PRODUCT_LIMB_BOUND = prove
 (`!a b. (!i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53) ==>
         !i. i<5 ==> dalek_square_limbs(dalek_mul_coeffs a b) i < 2 EXP 51 + 2 EXP 13`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->
    ASSUME_TAC(CONV_RULE(REDEPTH_CONV ETA_CONV)(el 2(CONJUNCTS(MATCH_MP DALEK_SQUARE_CARRY_BOUNDS
      (MATCH_MP DALEK_MUL_COEFFICIENT_BOUNDS h)))))) THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[dalek_square_limbs] THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let EDWARDS_WIDE_DIFFERENCE_BOUND = prove
 (`!a b. (!i. i<5 ==> a i <2 EXP 53 /\ b i <2 EXP 52) ==>
         !i. i<5 ==> dalek_field51_diff a b i < 2 EXP 52`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. j<5 ==> dalek_field51_raw a b j DIV 2 EXP 51 < 32` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN SIMP_TAC[RDIV_LT_EQ;EXP_EQ_0;ARITH_EQ] THEN
    REWRITE_TAC[dalek_field51_raw;dalek_field51_bias] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[dalek_field51_diff] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `4`);FIRST_X_ASSUM(MP_TAC o SPEC `i-1`)] THEN ASM_ARITH_TAC);;

let edwards_completed_add_limbs = new_definition
 `edwards_completed_add_limbs (x,y,z,t) (ny,nm,nz,nt) =
    let mul=(\a b. dalek_square_limbs(dalek_mul_coeffs a b)) in
    let pp=mul (\i. y i+x i) ny and mm=mul (dalek_field51_diff y x) nm and
        tt=mul t nt and zz=mul z nz in
    dalek_field51_diff pp mm,(\i. pp i+mm i),(\i. 2*zz i+tt i),
    dalek_field51_diff (\i. 2*zz i) tt`;;
let edwards_coordinates = new_definition
 `edwards_coordinates(a,b,c,d) =
   (dalek_field51_residue a,dalek_field51_residue b,dalek_field51_residue c,dalek_field51_residue d)`;;
let edwards_completed_add = new_definition
 `edwards_completed_add (x,y,z,t) (ny,nm,nz,nt) =
    let p=2 EXP 255-19 in
    let pp=(((y+x) MOD p)*ny) MOD p and mm=(dalek_rfc_sub y x * nm) MOD p and
        tt=(t*nt) MOD p and zz=(z*nz) MOD p in
    dalek_rfc_sub pp mm,(pp+mm) MOD p,(2*zz+tt) MOD p,dalek_rfc_sub ((2*zz) MOD p) tt`;;

let EDWARDS_COMPLETED_ADD_RESIDUES = prove
 (`!x y z t ny nm nz nt.
   (!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52 /\ t i<2 EXP 52 /\
               ny i<2 EXP 53 /\ nm i<2 EXP 53 /\ nz i<2 EXP 53 /\ nt i<2 EXP 53)
   ==> edwards_coordinates(edwards_completed_add_limbs (x,y,z,t) (ny,nm,nz,nt)) =
       edwards_completed_add (edwards_coordinates(x,y,z,t)) (edwards_coordinates(ny,nm,nz,nt))`,
  let add a b=mk_abs(`i:num`,mk_binary "+"(mk_comb(a,`i:num`),mk_comb(b,`i:num`))) in
  let diff a b=list_mk_comb(`dalek_field51_diff`,[a;b]) in
  let mul a b=mk_comb(`dalek_square_limbs`,list_mk_comb(`dalek_mul_coeffs`,[a;b])) in
  let x=`x:num->num` and y=`y:num->num` in
  let pp=mul(add y x) `ny:num->num` and mm=mul(diff y x) `nm:num->num` and
      tt=mul `t:num->num` `nt:num->num` and zz=mul `z:num->num` `nz:num->num` in
  let steps=CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun (lhs,rhs)->let th=SPECL[lhs;rhs] (el 1 steps) in
    SUBGOAL_THEN(lhand(concl th))(ASSUME_TAC o MP th) THENL [DALEK_FIELD51_BOUND_TAC;ALL_TAC])
    [y,x;pp,mm;add zz zz,tt] THEN
  REWRITE_TAC[edwards_completed_add_limbs;edwards_coordinates;edwards_completed_add;
              LET_DEF;LET_END_DEF;ARITH_RULE `2*n=n+n`] THEN
  REPEAT(CHANGED_TAC(CONV_TAC(REDEPTH_CONV ETA_CONV) THEN ASM_REWRITE_TAC[el 0 steps;el 3 steps])) THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

let edwards_completed_in_range = new_definition
 `edwards_completed_in_range (x,y,z,t) <=>
   !i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 53 /\ z i<2 EXP 53 /\ t i<2 EXP 52`;;
let EDWARDS_COMPLETED_ADD_RANGES = prove
 (`!x y z t ny nm nz nt.
   (!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52 /\ t i<2 EXP 52 /\
               ny i<2 EXP 53 /\ nm i<2 EXP 53 /\ nz i<2 EXP 53 /\ nt i<2 EXP 53)
   ==> edwards_completed_in_range(edwards_completed_add_limbs (x,y,z,t) (ny,nm,nz,nt))`,
  let f=`\i:num. y i+x i` and g=`dalek_field51_diff y x` in
  let mul a b=mk_comb(`dalek_square_limbs`,list_mk_comb(`dalek_mul_coeffs`,[a;b])) in
  let tt=mul `t:num->num` `nt:num->num` and zz=mul `z:num->num` `nz:num->num` in
  let twice=mk_abs(`i:num`,mk_binary "*"(mk_small_numeral 2,mk_comb(zz,`i:num`))) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun (a,b)->let th=SPECL[a;b] EDWARDS_PRODUCT_LIMB_BOUND in
    SUBGOAL_THEN (lhand(concl th))(ASSUME_TAC o MP th) THENL [BETA_TAC THEN DALEK_DIFFERENTIAL_BOUND_TAC;ALL_TAC])
    [f,`ny:num->num`;g,`nm:num->num`;`t:num->num`,`nt:num->num`;`z:num->num`,`nz:num->num`] THEN
  let twodiff=BETA_RULE(SPECL[twice;tt] EDWARDS_WIDE_DIFFERENCE_BOUND) in
  SUBGOAL_THEN(lhand(concl twodiff))(ASSUME_TAC o MP twodiff) THENL
   [GEN_TAC THEN DISCH_TAC THEN
    EVERY_ASSUM(fun h->try let j=SPEC `i:num` h in
       let b=MP j (ASSUME `i<5`) in MP_TAC b with Failure _->ALL_TAC) THEN ARITH_TAC;ALL_TAC] THEN
  let dm=mk_comb(mk_comb(`dalek_field51_diff`,mul f `ny:num->num`),mul g `nm:num->num`) in
  let bdm=mk_comb(mk_comb(`dalek_field51_bound`,`52`),dm) in
  SUBGOAL_THEN bdm (ASSUME_TAC o REWRITE_RULE[dalek_field51_bound]) THENL [DALEK_FIELD51_BOUND_TAC;ALL_TAC] THEN
  REWRITE_TAC[edwards_completed_in_range;edwards_completed_add_limbs;LET_DEF;LET_END_DEF] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  EVERY_ASSUM(fun h->try MP_TAC(MP(SPEC `j:num` h)(ASSUME `j<5`)) with Failure _->ALL_TAC) THEN
  ARITH_TAC);;
