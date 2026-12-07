(* The linked field constant is the Edwards25519 parameter 2d.
   The equivalent modular product avoids assuming existence of a division. *)
let edwards_niels_twod = new_definition
 `edwards_niels_twod i = if i=0 then 1859910466990425 else if i=1 then 932731440258426 else
    if i=2 then 1072319116312658 else if i=3 then 1815898335770999 else 633789495995903`;;
let EDWARDS_NIELS_TWOD = prove
 (`(!i. i<5 ==> edwards_niels_twod i < 2 EXP 51) /\
   dalek_field51_number edwards_niels_twod < 2 EXP 255-19 /\
   (121666 * dalek_field51_number edwards_niels_twod + 2*121665) MOD (2 EXP 255-19) = 0`,
 REWRITE_TAC[dalek_field51_number;dalek_field51_value;edwards_niels_twod] THEN
 CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;
let edwards_niels_limbs = new_definition
 `edwards_niels_limbs (x,y,z,t) =
    (\i. y i+x i),dalek_field51_diff y x,z,dalek_square_limbs(dalek_mul_coeffs t edwards_niels_twod)`;;
let EDWARDS_NIELS_RESIDUES =
 let diff=el 1(CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES) and mul=el 3(CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES) in
 prove(`!x y z t. (!i. i<5 ==> x i<2 EXP 52) ==>
  edwards_coordinates(edwards_niels_limbs(x,y,z,t)) =
    ((dalek_field51_residue y+dalek_field51_residue x) MOD (2 EXP 255-19),
     dalek_rfc_sub (dalek_field51_residue y) (dalek_field51_residue x),dalek_field51_residue z,
     (dalek_field51_residue t*dalek_field51_number edwards_niels_twod) MOD (2 EXP 255-19))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards_niels_limbs;edwards_coordinates;hd(CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES);mul] THEN
  ASM_SIMP_TAC[diff;dalek_field51_bound] THEN REWRITE_TAC[dalek_field51_residue;MOD_MULT_MOD2;MOD_MULT_RMOD;MOD_MULT_LMOD]);;
