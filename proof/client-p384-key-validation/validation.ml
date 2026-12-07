let VALID_KEY_DECODE_ONE = prove
 (`!x. x < p_384 ==> (((x * 2 EXP 384) MOD p_384) * inverse_mod p_384 (2 EXP 384)) MOD p_384 = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MOD_MULT_LMOD;GSYM MULT_ASSOC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MOD_MULT_RMOD] THEN
  ASM_SIMP_TAC[P384_MONT_UNIT;MULT_CLAUSES;MOD_LT]);;

let VALID_KEY_DECODE_BOTH = prove
 (`!x y. sec1_pair x y ==>
   let r = 2 EXP 384 and i = inverse_mod p_384 (2 EXP 384) in
   ((r MOD p_384) * i) MOD p_384 = 1 /\
   (((x*r) MOD p_384)*i) MOD p_384 = x /\
   (((y*r) MOD p_384)*i) MOD p_384 = y /\ x < p_384 /\ y < p_384`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sec1_pair;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VALID_KEY_DECODE_ONE;MOD_MULT_LMOD;P384_MONT_UNIT]);;

let VALID_KEY_ORDER = prove
 (`!x y. sec1_pair x y ==> let q = SOME(&x,&y) in
   ~(q = group_id p384_group) /\ group_element_order p384_group q = n_384 /\
   group_pow p384_group q n_384 = group_id p384_group`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SEC1_CURVE;LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p384_group`;`SOME(&x,&y):(int#int)option`] GROUP_POW_ELEMENT_ORDER) THEN
  ASM_SIMP_TAC[P384_GROUP_ELEMENT_ORDER;P384_GROUP;option_DISTINCT]);;

List.iter (fun th -> if hyp th<>[] || frees(concl th)<>[] then failwith "open key validation theorem")
 [VALID_KEY_DECODE_ONE;VALID_KEY_DECODE_BOTH;VALID_KEY_ORDER];;
Hol_lib.check_axioms ();; print_endline "P384_KEY_VALIDATION_CLOSED";;
