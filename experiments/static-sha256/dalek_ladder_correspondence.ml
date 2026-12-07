(* The scalar-coefficient model and the native trace use the same orientation.
   The representation relation can admit many projective representatives of
   the same multiple. The field contract is needed only for adjacent multiples. *)
let dalek_pair_rep = new_definition
 `dalek_pair_rep rep (ab:num#num) (pq:A#A) <=>
    rep (FST ab) (FST pq) /\ rep (SND ab) (SND pq)`;;
let dalek_coefficient_step = new_definition
 `dalek_coefficient_step (ab:num#num) = (2*FST ab,FST ab + SND ab)`;;
let dalek_adjacent = new_definition
 `dalek_adjacent (ab:num#num) <=> FST ab+1 = SND ab \/ SND ab+1 = FST ab`;;

let DALEK_INDICES_PREVIOUS = prove
 (`!raw j. SND(dalek_ladder_indices raw j) = dalek_previous_bit raw j`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[dalek_ladder_indices;LET_DEF;LET_END_DEF;SND;
     DALEK_PREVIOUS_SUCC;dalek_previous_bit]);;
let DALEK_COEFFICIENT_STEP = prove
 (`!raw j. FST(dalek_ladder_indices raw (SUC j)) =
    dalek_coefficient_step (dalek_select_pair (dalek_previous_bit raw j) (bit (254-j) raw)
                          (FST(dalek_ladder_indices raw j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_ladder_indices;DALEK_INDICES_PREVIOUS;LET_DEF;LET_END_DEF;
     FST;dalek_select_pair;dalek_coefficient_step] THEN
  BOOL_CASES_TAC `dalek_previous_bit raw j <=> bit (254-j) (raw:int256)` THEN
  ASM_REWRITE_TAC[FST;SND;ADD_SYM]);;
let DALEK_SELECT_ADJACENT = prove
 (`!ab old b. dalek_adjacent ab ==> dalek_adjacent (dalek_select_pair old b ab)`,
  REWRITE_TAC[dalek_adjacent;dalek_select_pair] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST;SND] THEN MESON_TAC[]);;
let DALEK_INDICES_ADJACENT = prove
 (`!raw j. dalek_adjacent (FST(dalek_ladder_indices raw j))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[dalek_ladder_indices;FST;SND;dalek_adjacent] THEN ARITH_TAC;
    REWRITE_TAC[DALEK_COEFFICIENT_STEP] THEN MATCH_MP_TAC (prove
     (`!ab. dalek_adjacent ab ==> dalek_adjacent(dalek_coefficient_step ab)`,
      REWRITE_TAC[dalek_adjacent;dalek_coefficient_step;FST;SND] THEN ARITH_TAC)) THEN
    MATCH_MP_TAC DALEK_SELECT_ADJACENT THEN ASM_REWRITE_TAC[]]);;

let DALEK_TRAJECTORY_REFINES_INDICES = prove
 (`!raw diff (initial:A#A) valid rep.
   dalek_pair_rep rep (0,1) initial /\
   (!j. j<255 ==> valid(dalek_ladder_selected raw diff initial j)) /\
   (!ab pq. dalek_adjacent ab /\ valid pq /\ dalek_pair_rep rep ab pq ==>
            dalek_pair_rep rep (dalek_coefficient_step ab) (diff pq))
   ==> !j. j<=255 ==> dalek_pair_rep rep (FST(dalek_ladder_indices raw j)) (dalek_ladder_trajectory raw diff initial j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[dalek_ladder_indices;dalek_ladder_trajectory;FST];ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[DALEK_COEFFICIENT_STEP;dalek_ladder_trajectory] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DALEK_SELECT_ADJACENT THEN REWRITE_TAC[DALEK_INDICES_ADJACENT];
    REWRITE_TAC[GSYM dalek_ladder_selected] THEN ASM_SIMP_TAC[ARITH_RULE `SUC j<=255 ==> j<255`];
    MATCH_MP_TAC (prove(`!old b ab (pq:A#A). dalek_pair_rep rep ab pq ==>
         dalek_pair_rep rep (dalek_select_pair old b ab) (dalek_select_pair old b pq)`,
     REWRITE_TAC[dalek_pair_rep;dalek_select_pair] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
     REWRITE_TAC[FST;SND] THEN MESON_TAC[])) THEN ASM_SIMP_TAC[ARITH_RULE `SUC j<=255 ==> j<=255`]]);;

let DALEK_CLAMPED_TRAJECTORY_MULTIPLES =
  let clamp = `dalek_clamped_scalar(seedvalue:int256)` in
  let th = INST [clamp,`raw:int256`] (SPEC_ALL DALEK_TRAJECTORY_REFINES_INDICES) in
  let guard = fst(dest_imp(concl th)) in
  GEN_ALL(DISCH guard (REWRITE_RULE[LE_REFL;DALEK_LADDER_CLAMPED_COEFFICIENT;FST]
     (SPEC `255` (UNDISCH th))));;
