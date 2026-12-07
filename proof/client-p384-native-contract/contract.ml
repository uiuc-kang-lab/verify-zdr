(* Connect the physical graph's per-result modular contracts. The graph
   definition is made from the two actual, ordered source producers at
   each call. Only the HOL kernel constructs or combines its equalities. *)
let native_red = new_definition
 `native_red x y <=> ?t q. (2 EXP 384)*t = x+n_384*q /\ t<2*n_384 /\
                           y=(if t<n_384 then t else t-n_384)`;;
let NATIVE_RAW_CANCEL = prove
 (`!x t q. (2 EXP 384)*t = x+n_384*q
    ==> (x * inverse_mod n_384 (2 EXP 384)) MOD n_384 = t MOD n_384`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P384_RADIX_INV] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(((2 EXP 384)*t)*p384_radix_inv) MOD n_384 =
                (x*p384_radix_inv) MOD n_384` (SUBST1_TAC o SYM) THENL
   [FIRST_X_ASSUM(fun eq -> ONCE_REWRITE_TAC[eq]) THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; GSYM MULT_ASSOC; MOD_MULT_ADD];
    SUBGOAL_THEN `(((2 EXP 384)*t)*p384_radix_inv) MOD n_384 =
      ((((2 EXP 384)*p384_radix_inv) MOD n_384)*t) MOD n_384` SUBST1_TAC THENL
     [CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[MULT_AC];REWRITE_TAC[P384_RADIX_UNIT;MULT_CLAUSES]]]);;
let NATIVE_CORRECTION = prove
 (`!t. t < 2*n_384 ==> (if t<n_384 then t else t-n_384) = t MOD n_384`,
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[MOD_LT];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC(SPECL [`t:num`;`n_384`;`1`;`t-n_384`] MOD_UNIQ) THEN
    ASM_ARITH_TAC]);;
let NATIVE_RED_VALUE = prove
 (`!x y. native_red x y ==> y = (x * inverse_mod n_384 (2 EXP 384)) MOD n_384`,
  REWRITE_TAC[native_red] THEN MESON_TAC[NATIVE_RAW_CANCEL;NATIVE_CORRECTION]);;
let native_rr = new_definition `native_rr = ((2 EXP 384)*(2 EXP 384)) MOD n_384`;;
let NATIVE_ENCODE = prove
 (`!s x. native_red (s*native_rr) x ==> x = p384_encoded s 1`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NATIVE_RED_VALUE) THEN
  REWRITE_TAC[native_rr; p384_encoded; EXP_1; P384_RADIX_INV] THEN
  SUBGOAL_THEN
   `((s * ((2 EXP 384 * 2 EXP 384) MOD n_384)) * p384_radix_inv) MOD n_384 =
     (((2 EXP 384 * p384_radix_inv) MOD n_384) * (2 EXP 384 * s)) MOD n_384`
   SUBST1_TAC THENL [CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[MULT_AC];
                     REWRITE_TAC[P384_RADIX_UNIT; MULT_CLAUSES]]);;
let NATIVE_PRODUCT = prove
 (`!s a b x y z. native_red (x*y) z /\ x = p384_encoded s a /\ y = p384_encoded s b
                ==> z = p384_encoded s (a+b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NATIVE_RED_VALUE) THEN
  ASM_REWRITE_TAC[P384_ENCODED_PRODUCT]);;
let NATIVE_DECODE = prove
 (`!s a x z. native_red x z /\ x = p384_encoded s a ==> z = s EXP a MOD n_384`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NATIVE_RED_VALUE) THEN ASM_REWRITE_TAC[P384_ENCODED_FROM]);;
let NATIVE_MOD_REMAINDER = prove
 (`!v q u. v=q*n_384+u /\ u<n_384 ==> u=v MOD n_384`,
  MESON_TAC[MOD_UNIQ]);;
let NATIVE_ORDER_NONZERO = prove
 (`!s. 0<s /\ s<n_384 ==> 0 < inverse_mod n_384 s /\ inverse_mod n_384 s < n_384`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN MATCH_MP_TAC INVERSE_MOD_NONZERO THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
    ASM_REWRITE_TAC[PRIME_N384];
    REWRITE_TAC[INVERSE_MOD_BOUND; n_384] THEN CONV_TAC NUM_REDUCE_CONV]);;

let export name th =
  if hyp th <> [] || frees(concl th) <> [] then failwith ("unclosed "^name);
  print_endline ("BEGIN_STATEMENT "^name);
  print_endline (string_of_term (concl th));
  print_endline "END_STATEMENT";;

let check_program pairs final =
  let h = `h:num->num` and s = `s:num` and w = `w:num` in
  let cell i = mk_comb(h,mk_small_numeral i) in
  let product x y = list_mk_comb(`(*):num->num->num`,[x;y]) in
  let red x y = list_mk_comb(`native_red`,[x;y]) in
  let facts = [mk_eq(cell 0,`2 EXP 384 - n_384`); red (product s `native_rr`) (cell 1)]
    @ List.mapi (fun i (a,b) -> red (product (cell a) (cell b)) (cell(i+2))) pairs
    @ [red (cell final) w] in
  let applied = list_mk_comb(mk_var("native_p384_rows",`:num->(num->num)->num->bool`),[s;h;w]) in
  let def = new_definition (mk_eq(applied,list_mk_conj facts)) in
  print_endline "BEGIN_NATIVE_ROWS";
  print_endline (string_of_term (concl def));
  print_endline "END_NATIVE_ROWS";
  let predicate = list_mk_comb(mk_const("native_p384_rows",[]),[s;h;w]) in
  let leaves = Array.of_list(CONJUNCTS (REWRITE_RULE[def] (ASSUME predicate))) in
  let nodes = Array.make (List.length pairs+2) TRUTH in
  nodes.(0) <- TRANS leaves.(0) (SYM(SPEC s P384_TABLE_IDENTITY));
  nodes.(1) <- MATCH_MP NATIVE_ENCODE leaves.(1);
  List.iteri (fun i (a,b) ->
     let edge = MATCH_MP NATIVE_PRODUCT (CONJ leaves.(i+2) (CONJ nodes.(a) nodes.(b))) in
     nodes.(i+2) <- CONV_RULE (RAND_CONV (RAND_CONV NUM_ADD_CONV)) edge) pairs;
  let decoded = MATCH_MP NATIVE_DECODE (CONJ leaves.(Array.length leaves - 1) nodes.(final)) in
  let nexp = rand(lhand(rhs(concl decoded))) in
  let exponent = prove(mk_eq(nexp,`n_384-2`),REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV) in
  let uncond = GENL [s;h;w] (DISCH predicate (SUBS [exponent] decoded)) in
  let inv = prove
   (`!s h w. 0<s /\ s<n_384 /\ native_p384_rows s h w ==> w=inverse_mod n_384 s`,
    MESON_TAC[uncond;P384_FERMAT_INVERSE]) in
  let range = prove
   (`!s h w. 0<s /\ s<n_384 /\ native_p384_rows s h w ==> 0<w /\ w<n_384`,
    MESON_TAC[inv;NATIVE_ORDER_NONZERO]) in
  let scalars = prove
   (`!s h w e r q1 q2 u1 u2.
       0<s /\ s<n_384 /\ native_p384_rows s h w /\
       e*w=q1*n_384+u1 /\ u1<n_384 /\ r*w=q2*n_384+u2 /\ u2<n_384
       ==> u1=(e*inverse_mod n_384 s) MOD n_384 /\ u2=(r*inverse_mod n_384 s) MOD n_384`,
    MESON_TAC[inv;NATIVE_MOD_REMAINDER]) in
  Hol_lib.check_axioms ();
  export "NATIVE_INVERSE" inv;
  export "NATIVE_INVERSE_RANGE" range;
  export "NATIVE_REDUCED_SCALARS" scalars;
  print_endline "NATIVE_P384_FIXED_TOP_INVERSE_AND_SCALARS";;
