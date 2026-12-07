(* For a=-1 these are the four extended-projective coordinates of doubling.
   They use only X, Y and Z of the input point. *)
let edwards_extended_double = new_definition
 `edwards_extended_double (x:int,y,z) =
   let p=edwards_add_modulus in let e= &2*x*y and h=y pow 2+x pow 2 and
       g=y pow 2-x pow 2 and f= &2*z pow 2-(y pow 2-x pow 2) in
   (e*f) rem p,(h*g) rem p,(g*f) rem p,(e*h) rem p`;;
let EDWARDS_PROJECTIVE_DOUBLE = prove
 (`!x y z. edwards_int_coords(edwards_extend_completed(edwards_completed_double(x,y,z))) =
             edwards_extended_double (&x,&y,&z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_extend_completed;edwards_completed_double;edwards_int_coords;
      edwards_extended_double;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  REWRITE_TAC[EDWARDS_FIELD_SUB_INT;edwards_add_modulus;GSYM INT_OF_NUM_REM;GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_ADD;GSYM INT_OF_NUM_POW] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;
