(* The driver introduces p384_window_digits using the digits extracted by the
   linked ARM64 run and replays the unchanged order-inverse kernel article. *)
let p384_encoded = new_definition
 `p384_encoded b e = ((2 EXP 384) * b EXP e) MOD n_384`;;
let p384_radix_inv = new_definition
 `p384_radix_inv = 8213155180316830564023772752902517460134849974600554980379995049303147060140144611822562736815346652390458105321745`;;
let P384_RADIX_UNIT = prove
 (`(2 EXP 384 * p384_radix_inv) MOD n_384 = 1`,
  REWRITE_TAC[n_384; p384_radix_inv] THEN CONV_TAC NUM_REDUCE_CONV);;
let P384_RADIX_INV = prove
 (`inverse_mod n_384 (2 EXP 384) = p384_radix_inv`,
  MATCH_MP_TAC INVERSE_MOD_UNIQUE THEN REWRITE_TAC[CONG; n_384; p384_radix_inv] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let P384_ENCODED_BOUND = prove
 (`!s e. p384_encoded s e < n_384`,
  REWRITE_TAC[p384_encoded; MOD_LT_EQ; n_384] THEN CONV_TAC NUM_REDUCE_CONV);;
let P384_TABLE_IDENTITY = prove
 (`!s. p384_encoded s 0 = 2 EXP 384 - n_384`,
  REWRITE_TAC[p384_encoded; EXP; MULT_CLAUSES; n_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let P384_MONT_PRODUCT_REDUCE = prove
 (`!r k n x y. (r*k) MOD n = 1
       ==> (((r*x) MOD n * (r*y) MOD n) * k) MOD n = (r * (x*y)) MOD n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(((r*x) MOD n * (r*y) MOD n) * k) MOD n =
     (((r*k) MOD n) * (r*(x*y))) MOD n` SUBST1_TAC THENL
   [CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[MULT_AC];
    ASM_REWRITE_TAC[MULT_CLAUSES]]);;
let P384_ENCODED_PRODUCT = prove
 (`!s a b. ((p384_encoded s a * p384_encoded s b) * inverse_mod n_384 (2 EXP 384))
           MOD n_384 = p384_encoded s (a+b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p384_encoded; EXP_ADD; P384_RADIX_INV] THEN
  MATCH_MP_TAC P384_MONT_PRODUCT_REDUCE THEN REWRITE_TAC[P384_RADIX_UNIT]);;
let P384_ENCODED_FROM = prove
 (`!s e. (p384_encoded s e * inverse_mod n_384 (2 EXP 384)) MOD n_384 = s EXP e MOD n_384`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p384_encoded; P384_RADIX_INV] THEN
  SUBGOAL_THEN
   `((((2 EXP 384) * s EXP e) MOD n_384) * p384_radix_inv) MOD n_384 =
    (((2 EXP 384 * p384_radix_inv) MOD n_384) * s EXP e) MOD n_384`
   SUBST1_TAC THENL
   [CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[MULT_AC];
    REWRITE_TAC[P384_RADIX_UNIT; MULT_CLAUSES]]);;

let p384_square = new_definition
 `p384_square n x = (x * x) MOD n`;;
let p384_square5 = new_definition
 `p384_square5 n x =
   p384_square n (p384_square n (p384_square n (p384_square n (p384_square n x))))`;;
let p384_scan = new_recursive_definition list_RECURSION
 `(p384_scan [] b n x = x) /\
  (p384_scan (CONS d ds) b n x =
   p384_scan ds b n ((p384_square5 n x * (b EXP d MOD n)) MOD n))`;;
let p384_digits = new_recursive_definition list_RECURSION
 `(p384_digits [] e = e) /\
  (p384_digits (CONS d ds) e = p384_digits ds (32 * e + d))`;;

let P384_CHAIN_PRODUCT = prove
 (`!b n e d. ((b EXP e MOD n) * (b EXP d MOD n)) MOD n = b EXP (e + d) MOD n`,
  REWRITE_TAC[MOD_MULT_MOD2; EXP_ADD]);;
let P384_CHAIN_SQUARE = prove
 (`!n b e. p384_square n (b EXP e MOD n) = b EXP (2 * e) MOD n`,
  REWRITE_TAC[p384_square; P384_CHAIN_PRODUCT; ARITH_RULE `e + e = 2 * e`]);;
let P384_CHAIN_FIVE = prove
 (`!n b e. p384_square5 n (b EXP e MOD n) = b EXP (32 * e) MOD n`,
  REWRITE_TAC[p384_square5; P384_CHAIN_SQUARE;
              ARITH_RULE `2 * (2 * (2 * (2 * (2 * e)))) = 32 * e`]);;

let P384_SCAN_POWER = prove
 (`!ds b n e. p384_scan ds b n (b EXP e MOD n) = b EXP (p384_digits ds e) MOD n`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[p384_scan; p384_digits; P384_CHAIN_FIVE; P384_CHAIN_PRODUCT]);;

let P384_WINDOW_EXPONENT = prove
 (`p384_digits p384_window_digits p384_window_head = n_384 - 2`,
  REWRITE_TAC[p384_digits; p384_window_digits; p384_window_head; n_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let P384_WINDOW_INVERSE = prove
 (`!s. 0 < s /\ s < n_384
       ==> p384_scan p384_window_digits s n_384 (s EXP p384_window_head MOD n_384)
           = inverse_mod n_384 s`,
  SIMP_TAC[P384_SCAN_POWER; P384_WINDOW_EXPONENT; P384_FERMAT_INVERSE]);;

Hol_lib.check_axioms ();;
List.iter (fun th -> if hyp th <> [] || frees (concl th) <> []
                     then failwith "unclosed window theorem")
  [P384_RADIX_INV; P384_TABLE_IDENTITY; P384_ENCODED_BOUND; P384_ENCODED_PRODUCT;
   P384_ENCODED_FROM; P384_CHAIN_PRODUCT; P384_SCAN_POWER; P384_WINDOW_EXPONENT; P384_WINDOW_INVERSE];;
print_endline "P384_WINDOW_INVERSE_CLOSED";;
print_thm P384_WINDOW_INVERSE;;
