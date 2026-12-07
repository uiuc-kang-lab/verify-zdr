(* The carrier element encoded by generator/public-point coefficients. *)
let native_basis = new_definition
 `native_basis (E:A group) G Q a b =
    group_mul E (group_zpow E G a) (group_zpow E Q b)`;;

let NATIVE_BASIS_ADD = prove
 (`!(E:A group) G Q a b c d.
     abelian_group E /\ G IN group_carrier E /\ Q IN group_carrier E
     ==> group_mul E (native_basis E G Q a b) (native_basis E G Q c d)
          = native_basis E G Q (a+c) (b+d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[native_basis;GROUP_ZPOW_ADD] THEN
  MP_TAC(ISPEC `E:A group` ABELIAN_GROUP_MUL_AC) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW;GROUP_MUL;GSYM GROUP_MUL_ASSOC] THEN
  ASM_MESON_TAC[GROUP_ZPOW;GROUP_MUL;GROUP_MUL_ASSOC;abelian_group]);;

let NATIVE_BASIS_NEG = prove
 (`!(E:A group) G Q a b.
     abelian_group E /\ G IN group_carrier E /\ Q IN group_carrier E
     ==> group_inv E (native_basis E G Q a b) = native_basis E G Q (--a) (--b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[native_basis;GROUP_ZPOW_NEG;GROUP_INV_MUL;GROUP_ZPOW] THEN
  ASM_MESON_TAC[abelian_group;GROUP_INV;GROUP_ZPOW]);;

let NATIVE_BASIS_ENDPOINTS = prove
 (`!(E:A group) G Q a b. G IN group_carrier E /\ Q IN group_carrier E ==>
    native_basis E G Q (&0) (&0) = group_id E /\
    native_basis E G Q (&1) (&0) = G /\ native_basis E G Q (&0) (&1) = Q /\
    native_basis E G Q (&a) (&b) = group_mul E (group_pow E G a) (group_pow E Q b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[native_basis; GROUP_ZPOW_0;GROUP_ZPOW_1;
    GROUP_ID;GROUP_MUL_LID;GROUP_MUL_RID;GROUP_NPOW]);;

Hol_lib.check_axioms ();;
List.iter (fun (name,th) ->
  if hyp th <> [] || frees(concl th) <> [] then failwith("open "^name);
  print_endline ("BEGIN "^name); print_endline(string_of_term(concl th)); print_endline "END")
 ["NATIVE_BASIS_ADD",NATIVE_BASIS_ADD;"NATIVE_BASIS_NEG",NATIVE_BASIS_NEG;
  "NATIVE_BASIS_ENDPOINTS",NATIVE_BASIS_ENDPOINTS];;
print_endline "NATIVE_TWO_SCALAR_BASIS_CLOSED";;
