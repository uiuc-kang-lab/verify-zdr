let native_low_value = new_recursive_definition list_RECURSION
  `(native_low_value [] = &0:int) /\
   (!d ds. native_low_value (CONS d ds) = d + &2 * native_low_value ds)`;;
let native_high_loop = new_recursive_definition list_RECURSION
  `(native_high_loop [] (a:int) = a) /\
   (!d ds a. native_high_loop (CONS d ds) a = native_high_loop ds (&2 * a + d))`;;

let NATIVE_HIGH_APPEND = prove
 (`!l r a. native_high_loop (APPEND l r) a = native_high_loop r (native_high_loop l a)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;native_high_loop]);;

let P384_WNAF_HORNER = prove
 (`!ds a. native_high_loop (REVERSE ds) a =
          (&2:int) pow LENGTH ds * a + native_low_value ds`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[REVERSE;LENGTH;native_low_value;native_high_loop;
                  NATIVE_HIGH_APPEND;INT_POW] THEN CONV_TAC INT_RING);;

let P384_WNAF_FROM_INFINITY = prove
 (`!ds. native_high_loop (REVERSE ds) (&0) = native_low_value ds`,
  REWRITE_TAC[P384_WNAF_HORNER;INT_MUL_RZERO;INT_ADD_LID]);;

let native_pad = new_definition
 `native_pad n (ds:int list) = APPEND ds (REPLICATE (n - LENGTH ds) (&0))`;;

let P384_WNAF_PAD_VALUE = prove
 (`!ds k. native_low_value (APPEND ds (REPLICATE k (&0))) = native_low_value ds`,
  SUBGOAL_THEN `!k. native_low_value (REPLICATE k (&0)) = &0` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE;native_low_value] THEN CONV_TAC INT_RING;
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;native_low_value]]);;

let P384_WNAF_PAD_DIGIT = prove
 (`!n ds i. i < n ==> EL i (native_pad n ds) =
                      if i < LENGTH ds then EL i ds else &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[native_pad;EL_APPEND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`REPLICATE (n - LENGTH(ds:int list)) (&0:int)`;`i - LENGTH(ds:int list)`] MEM_EL) THEN
  REWRITE_TAC[LENGTH_REPLICATE;MEM_REPLICATE] THEN ASM_ARITH_TAC);;

let P384_WNAF_TWO_ROW_HORNER = prove
 (`!q g. let n = MAX (LENGTH q) (LENGTH g) in
      LENGTH(native_pad n q) = n /\ LENGTH(native_pad n g) = n /\
      (native_high_loop (REVERSE (native_pad n q)) (&0),
       native_high_loop (REVERSE (native_pad n g)) (&0)) =
      (native_low_value q,native_low_value g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;P384_WNAF_FROM_INFINITY;native_pad;
              P384_WNAF_PAD_VALUE;LENGTH_APPEND;LENGTH_REPLICATE] THEN ARITH_TAC);;

Hol_lib.check_axioms ();;
List.iter (fun t -> if hyp t <> [] || frees(concl t) <> [] then failwith "open theorem"; print_thm t)
 [NATIVE_HIGH_APPEND;P384_WNAF_HORNER;P384_WNAF_FROM_INFINITY;
  P384_WNAF_PAD_VALUE;P384_WNAF_PAD_DIGIT;P384_WNAF_TWO_ROW_HORNER];;
print_endline "P384_WNAF_HORNER_CLOSED";;
