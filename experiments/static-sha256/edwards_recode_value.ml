let edwards_window_carry = new_recursive_definition num_RECURSION
 `(!a. edwards_window_carry a 0 = 0) /\
  (!a i. edwards_window_carry a (SUC i) = (a i + edwards_window_carry a i + 8) DIV 16)`;;
let edwards_window_value = new_definition
 `edwards_window_value a i = a i + edwards_window_carry a i`;;
let edwards_unsigned_prefix = new_recursive_definition num_RECURSION
 `(!a. edwards_unsigned_prefix a 0 = &0:int) /\
  (!a i. edwards_unsigned_prefix a (SUC i) = edwards_unsigned_prefix a i + (&16:int) pow i * &(a i))`;;
let edwards_signed_prefix = new_recursive_definition num_RECURSION
 `(!a. edwards_signed_prefix a 0 = &0:int) /\
  (!a i. edwards_signed_prefix a (SUC i) = edwards_signed_prefix a i +
                                        (&16:int) pow i * ival(edwards_recode_digit(edwards_window_value a i)))`;;
let EDWARDS_WINDOW_BOUNDS = prove
 (`!a. (!i. a i<16) ==> !i. edwards_window_carry a i<=1 /\ edwards_window_value a i<17`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN REWRITE_TAC[edwards_window_carry;edwards_window_value] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ARITH_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[edwards_window_value]) THEN
    SUBGOAL_THEN `(a i+edwards_window_carry a i+8) DIV 16 <= 1` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `j<=1 <=> j<2`;RDIV_LT_EQ;ARITH] THEN ASM_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o SPEC `SUC i`) THEN ASM_ARITH_TAC]]);;
let EDWARDS_WINDOW_PREFIX = prove
 (`!a. (!i. a i<16) ==> !i.
   edwards_signed_prefix a i + (&16:int) pow i * &(edwards_window_carry a i) = edwards_unsigned_prefix a i`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[edwards_signed_prefix;edwards_unsigned_prefix;edwards_window_carry;
                INT_POW;INT_MUL_RZERO;INT_ADD_RID];
    MP_TAC(SPEC `edwards_window_value a i` EDWARDS_RECODE_SMALL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[EDWARDS_WINDOW_BOUNDS];ALL_TAC] THEN
    REWRITE_TAC[edwards_signed_prefix;edwards_unsigned_prefix;edwards_window_carry;
                edwards_window_value;INT_POW] THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    UNDISCH_TAC `edwards_signed_prefix a i + &16 pow i * &(edwards_window_carry a i) = edwards_unsigned_prefix a i` THEN
    DISCH_THEN(fun h->GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM h]) THEN
    REWRITE_TAC[ARITH_RULE `(a+b)+c=a+(b+c)`] THEN CONV_TAC INT_RING]);;
let EDWARDS_WINDOW_SCALAR = prove
 (`!a. (!i. a i<16) ==>
  edwards_signed_prefix a 63 + (&16:int) pow 63 * &(edwards_window_value a 63) =
  edwards_unsigned_prefix a 64`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ARITH_RULE `64=SUC 63`] THEN REWRITE_TAC[edwards_unsigned_prefix;edwards_window_value;
     GSYM INT_OF_NUM_ADD] THEN MP_TAC(SPECL [`a:num->num`] EDWARDS_WINDOW_PREFIX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun h->SUBST1_TAC(SYM(SPEC `63` h))) THEN CONV_TAC INT_RING);;
