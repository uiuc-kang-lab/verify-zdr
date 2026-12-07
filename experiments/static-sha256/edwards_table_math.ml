(* Edwards25519's canonical field representative and the linked constant 2d. *)
let edwards_table_d = new_definition
 `edwards_table_d = 37095705934669439343138083508754565189542113879843219016388785533085940283555`;;
let EDWARDS_TABLE_PARAMETER = prove
 (`edwards_table_d<2 EXP 255-19 /\ (121666*edwards_table_d+121665) MOD (2 EXP 255-19)=0 /\
   dalek_field51_number edwards_niels_twod=(2*edwards_table_d) MOD (2 EXP 255-19)`,
  REWRITE_TAC[edwards_table_d;edwards_niels_twod;dalek_field51_number;dalek_field51_value] THEN CONV_TAC NUM_REDUCE_CONV);;
let EDWARDS_TABLE_NIELS_FORMULA = prove
 (`!x y z t. (!i. i<5 ==> x i<2 EXP 52) ==>
   edwards_coordinates(edwards_niels_limbs(x,y,z,t))=edwards_niels_coords edwards_table_d (edwards_coordinates(x,y,z,t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[EDWARDS_NIELS_RESIDUES;edwards_coordinates;edwards_niels_coords;LET_DEF;LET_END_DEF;
    last(CONJUNCTS EDWARDS_TABLE_PARAMETER);MOD_MULT_RMOD] THEN
  REWRITE_TAC[MULT_AC]);;
let EDWARDS_TABLE_NIELS_RANGES = prove
 (`!x y z t. (!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52 /\ t i<2 EXP 52) ==>
   !i. i<5 ==> y i+x i<2 EXP 53 /\ dalek_field51_diff y x i<2 EXP 52 /\
      z i<2 EXP 52 /\ dalek_square_limbs(dalek_mul_coeffs t edwards_niels_twod)i<2 EXP 52`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i<5 ==> edwards_niels_twod i<2 EXP 52` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `i:num`(CONJUNCT1 EDWARDS_NIELS_TWOD)) THEN ASM_ARITH_TAC;DALEK_DIFFERENTIAL_BOUND_TAC]);;
let edwards_table_extended_limbs = new_definition
 `edwards_table_extended_limbs (a,b,c,d) =
   let product=(\x y. dalek_square_limbs(dalek_mul_coeffs x y)) in
   product a d,product b c,product c d,product a b`;;
let EDWARDS_TABLE_EXTENDED_VALUE = prove
 (`!a b c d. edwards_coordinates(edwards_table_extended_limbs(a,b,c,d))=
     edwards_extend_completed(edwards_coordinates(a,b,c,d))`,
  REWRITE_TAC[edwards_table_extended_limbs;edwards_extend_completed;edwards_coordinates;LET_DEF;LET_END_DEF;
   el 3(CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES)]);;
let EDWARDS_TABLE_EXTENDED_RANGES = prove
 (`!a b c d. (!i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53 /\ c i<2 EXP 53 /\ d i<2 EXP 53) ==>
   !i. i<5 ==> dalek_square_limbs(dalek_mul_coeffs a d)i<2 EXP 52 /\ dalek_square_limbs(dalek_mul_coeffs b c)i<2 EXP 52 /\
      dalek_square_limbs(dalek_mul_coeffs c d)i<2 EXP 52 /\ dalek_square_limbs(dalek_mul_coeffs a b)i<2 EXP 52`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DALEK_DIFFERENTIAL_BOUND_TAC);;
