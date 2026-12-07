(* Polynomial coefficients are integers. Index zero is the constant term. *)
let POLY1305_PRIME_CHECKED = PRIME_RULE
 ["2";"3";"5";"7";"11";"13";"17";"23";"43";"47";"67";"73";"89";"109";
  "461";"487";"881";"4889";"19403";"37003";"221101";"3134801";"32985101";
  "4024685905107147541";"897064739519922787230182993783"]
 `prime 1361129467683753853853498429727072845819`;;
let poly1305_p = new_definition
 `poly1305_p:int = &1361129467683753853853498429727072845819`;;
let poly1305_m = new_definition
 `poly1305_m:int = &340282366920938463463374607431768211456`;;
let poly1305_coeff = new_definition
 `poly1305_coeff (a:num->int) z (j:num) i =
    if i = 0 then --(z + (&j - &4) * poly1305_m) else a i`;;
let poly1305_roots = new_definition
 `poly1305_roots d a z j = {r:int | &0 <= r /\ r <= poly1305_m - &1 /\
   (isum(0..d) (\i. poly1305_coeff a z j i * r pow i) == &0) (mod poly1305_p)}`;;
let POLY1305_ONE_LIFT = prove
 (`!d a z j. (?i. 0 < i /\ i <= d /\ ~(a i == &0) (mod poly1305_p))
   ==> CARD (poly1305_roots d a z j) <= d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[poly1305_roots] THEN
  MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM;IMP_IMP] INT_POLY_LAGRANGE) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[poly1305_p;INT_PRIME;POLY1305_PRIME_CHECKED];
    REWRITE_TAC[poly1305_p;poly1305_m] THEN INT_ARITH_TAC;
    REWRITE_TAC[NOT_FORALL_THM;NOT_IMP] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[poly1305_coeff;ARITH_RULE `0 < i ==> ~(i = 0)`]]);;
let POLY1305_EIGHT_LIFTS = prove
 (`!d a z. (?i. 0 < i /\ i <= d /\ ~(a i == &0) (mod poly1305_p))
   ==> CARD(UNIONS {poly1305_roots d a z j | j IN (0..7)}) <= 8 * d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CARD_UNIONS_LE THEN
  CONJ_TAC THENL
   [REWRITE_TAC[HAS_SIZE;FINITE_NUMSEG;CARD_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT STRIP_TAC THENL
    [REWRITE_TAC[poly1305_roots;FINITE_INTSEG_RESTRICT];
     MATCH_MP_TAC POLY1305_ONE_LIFT THEN ASM_REWRITE_TAC[]]]);;
let POLY1305_CLAMPED_ROOTS = prove
 (`!C d a z. (?i. 0 < i /\ i <= d /\ ~(a i == &0) (mod poly1305_p))
   ==> CARD(C INTER UNIONS {poly1305_roots d a z j | j IN (0..7)}) <= 8 * d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD(UNIONS {poly1305_roots d a z j | j IN (0..7)})` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[INTER_SUBSET] THEN
   SIMP_TAC[FINITE_UNIONS;SIMPLE_IMAGE;FINITE_IMAGE;FINITE_NUMSEG;FORALL_IN_IMAGE;
            poly1305_roots;FINITE_INTSEG_RESTRICT];
   MATCH_MP_TAC POLY1305_EIGHT_LIFTS THEN ASM_REWRITE_TAC[]]);;
(* Each slot can depend on the fixed observer tape, stream and published tag.
   Silent, malformed and exact-replay queries use an empty difference set. *)
let poly1305_bad = new_definition
 `poly1305_bad C d a z =
  if ?i. 0 < i /\ i <= d /\ ~(a i == &0) (mod poly1305_p) then
       C INTER UNIONS {poly1305_roots d a z j | j IN (0..7)} else {}`;;
let POLY1305_BAD_FINITE = prove
 (`!C d a z. FINITE(poly1305_bad C d a z) /\ CARD(poly1305_bad C d a z) <= 8*d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_bad] THEN COND_CASES_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS {poly1305_roots d a z j | j IN (0..7)}` THEN
    REWRITE_TAC[INTER_SUBSET] THEN
    SIMP_TAC[FINITE_UNIONS;SIMPLE_IMAGE;FINITE_IMAGE;FINITE_NUMSEG;FORALL_IN_IMAGE;
             poly1305_roots;FINITE_INTSEG_RESTRICT];
    MATCH_MP_TAC POLY1305_CLAMPED_ROOTS THEN ASM_REWRITE_TAC[]];
   SIMP_TAC[FINITE_EMPTY;CARD_CLAUSES;LE_0]]);;
let POLY1305_ALL_SLOTS = prove
 (`!C q d (a:num->num->int) z.
  CARD(UNIONS {poly1305_bad C d (a k) (z k) | k IN {i | i < q}}) <= q*(8*d)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CARD_UNIONS_LE THEN
  SIMP_TAC[HAS_SIZE_NUMSEG_LT;POLY1305_BAD_FINITE]);;

(* This is the increasing-degree partial sum used by the Verus source bridge. *)
let poly1305_series = new_recursive_definition num_RECURSION
  `(poly1305_series (c:num->int) r 0 = &0) /\
   (poly1305_series c r (SUC i) = poly1305_series c r i + c(SUC i)*r pow (SUC i))`;;
let POLY1305_DIFFERENCE = prove
 (`!c b r z j d.
  isum(0..d) (\i. poly1305_coeff (\k. c k - b k) z j i * r pow i) =
  poly1305_series c r d - poly1305_series b r d - (z + (&j - &4)*poly1305_m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG;LE_0;poly1305_coeff;poly1305_series;
                  INT_POW;NOT_SUC;INT_MUL_RID] THEN CONV_TAC INT_RING);;
let POLY1305_ACCEPTED_MEMBER = prove
 (`!C c b r z j d. r IN C /\ &0 <= r /\ r < poly1305_m /\ j < 8 /\
    (?i. 0<i /\ i<=d /\ ~(c i-b i == &0) (mod poly1305_p)) /\
    (poly1305_series c r d - poly1305_series b r d - (z + (&j - &4)*poly1305_m)
      == &0) (mod poly1305_p)
    ==> r IN poly1305_bad C d (\i. c i - b i) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i. 0<i /\ i<=d /\ ~(c i-b i == &0) (mod poly1305_p)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[poly1305_bad;IN_INTER;IN_UNIONS;EXISTS_IN_GSPEC] THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[IN_NUMSEG;LE_0;poly1305_roots;IN_ELIM_THM;POLY1305_DIFFERENCE] THEN
  ASM_REWRITE_TAC[GSYM INT_LT_DISCRETE] THEN ASM_ARITH_TAC);;

(* Summing over the published tag is a Cartesian joint count. The query
   coefficients and guessed tag difference may each depend on that tag. *)
let poly1305_post = new_definition
 `poly1305_post C q d (a:num->num->int) z =
    UNIONS {poly1305_bad C d (a k) (z k) | k IN {i | i < q}}`;;
let POLY1305_POST_FINITE = prove
 (`!C q d a z. FINITE(poly1305_post C q d a z)`,
  SIMP_TAC[poly1305_post;FINITE_UNIONS;SIMPLE_IMAGE;FINITE_IMAGE;
           FINITE_NUMSEG_LT;FORALL_IN_IMAGE;POLY1305_BAD_FINITE]);;
let POLY1305_PUBLIC_FIBRES = prove
 (`!C q d m (a:num->num->num->int) (z:num->num->int).
    CARD(UNIONS {IMAGE (\r. (u,r)) (poly1305_post C q d (a u) (z u)) |
                 u IN {i | i < m}}) <= m*(q*(8*d))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CARD_UNIONS_LE THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT] THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  CONJ_TAC THENL [SIMP_TAC[FINITE_IMAGE;POLY1305_POST_FINITE];ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD(poly1305_post C q d (a(x:num)) (z x))` THEN CONJ_TAC THENL
  [MATCH_MP_TAC CARD_IMAGE_LE THEN REWRITE_TAC[POLY1305_POST_FINITE];
   REWRITE_TAC[poly1305_post;POLY1305_ALL_SLOTS]]);;

if List.exists (fun th -> hyp th <> [] || frees(concl th) <> [])
   [POLY1305_PRIME_CHECKED;POLY1305_ONE_LIFT;POLY1305_EIGHT_LIFTS;POLY1305_CLAMPED_ROOTS;POLY1305_BAD_FINITE;POLY1305_ALL_SLOTS;POLY1305_DIFFERENCE;POLY1305_ACCEPTED_MEMBER;POLY1305_POST_FINITE;POLY1305_PUBLIC_FIBRES]
then failwith "open Poly1305 theorem";;
Hol_lib.check_axioms ();;
print_endline "EXPOSED_POLY_ROOTS_CLOSED";;
