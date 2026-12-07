(* Compare the returned CompletedPoint coordinates with the standard
   extended-projective addition formula for Edwards a = -1. A completed
   point stores two projective pairs (E:G, H:F). Conversion to extended
   coordinates forms (EF,HG,GF,EH). *)
let edwards_add_modulus = new_definition
 `edwards_add_modulus:int = &(2 EXP 255-19)`;;
let EDWARDS_FIELD_SUB_INT = prove
 (`!x y. &(dalek_rfc_sub x y):int = (&x - &y) rem edwards_add_modulus`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_add_modulus;dalek_rfc_sub] THEN
  ABBREV_TAC `p=2 EXP 255-19` THEN
  SUBGOAL_THEN `y MOD p <= x MOD p+p` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(p=0)` ASSUME_TAC THENL [EXPAND_TAC "p" THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    MP_TAC(SPECL[`y:num`;`p:num`] MOD_LT_EQ_LT) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_REM;GSYM INT_OF_NUM_SUB;GSYM INT_OF_NUM_ADD] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_RING `((x:int)+p)-y = p* &1+(x-y)`;INT_REM_MUL_ADD]);;
let edwards_niels_coords = new_definition
 `edwards_niels_coords d (x,y,z,t) =
    let p=2 EXP 255-19 in (y+x) MOD p,dalek_rfc_sub y x,z,(2*d*t) MOD p`;;
let edwards_extend_completed = new_definition
 `edwards_extend_completed(e,h,g,f) =
   let p=2 EXP 255-19 in (e*f) MOD p,(h*g) MOD p,(g*f) MOD p,(e*h) MOD p`;;
let edwards_int_coords = new_definition
 `edwards_int_coords(a,b,c,d) = (&a:int,&b:int,&c:int,&d:int)`;;
let edwards_extended_add4 = new_definition
 `edwards_extended_add4 d (x:int,y,z,t) (u:int,v,w,q) =
    let e=x*v+y*u and h=y*v+x*u and f=z*w-d*t*q and g=z*w+d*t*q in
    let p=edwards_add_modulus in (&4*e*f) rem p,(&4*h*g) rem p,(&4*g*f) rem p,(&4*e*h) rem p`;;
let EDWARDS_PROJECTIVE_NIELS_ADD = prove
 (`!d x y z t u v w q.
     edwards_int_coords(edwards_extend_completed(edwards_completed_add (x,y,z,t) (edwards_niels_coords d (u,v,w,q)))) =
     edwards_extended_add4 (&d) (&x,&y,&z,&t) (&u,&v,&w,&q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_niels_coords;edwards_extend_completed;edwards_completed_add;
       edwards_int_coords;edwards_extended_add4;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  REWRITE_TAC[EDWARDS_FIELD_SUB_INT;edwards_add_modulus;GSYM INT_OF_NUM_REM;GSYM INT_OF_NUM_MUL;GSYM INT_OF_NUM_ADD] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;
