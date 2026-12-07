(* Native five-limb representations of one Montgomery differential step. *)
let dalek_differential_limbs = new_definition
 `dalek_differential_limbs delta x z u w =
    let add = (\a b (i:num). a i + b i) in
    let sq = (\a. dalek_pow2k_limbs a 1) in
    let mul = (\a b. dalek_square_limbs(dalek_mul_coeffs a b)) in
    let a=add x z and b=dalek_field51_diff x z and c=add u w and d=dalek_field51_diff u w in
    let aa=sq a and bb=sq b and da=mul a d and cb=mul b c in
    let e=dalek_field51_diff aa bb in
    ((mul aa bb,mul e (add bb (mul (\i. if i=0 then 121666 else 0) e))),
     (sq (add da cb),mul delta (sq (dalek_field51_diff da cb))))`;;

let dalek_field51_bound = new_definition
 `dalek_field51_bound n f <=> !i. i<5 ==> f i < 2 EXP n`;;
let DALEK_DIFFERENTIAL_BOUNDS = prove
 (`(!a. dalek_field51_bound 52 a ==> dalek_field51_bound 53 a) /\
   (!a b. dalek_field51_bound 52 a /\ dalek_field51_bound 52 b ==>
          dalek_field51_bound 53 (\i. a i + b i)) /\
   (!a b. dalek_field51_bound 52 a /\ dalek_field51_bound 52 b ==>
          dalek_field51_bound 52 (dalek_field51_diff a b)) /\
   (!a. dalek_field51_bound 53 a ==> dalek_field51_bound 52 (dalek_pow2k_limbs a 1)) /\
   (!a b. dalek_field51_bound 53 a /\ dalek_field51_bound 53 b ==>
          dalek_field51_bound 52 (dalek_square_limbs(dalek_mul_coeffs a b))) /\
   dalek_field51_bound 52 (\i. if i=0 then 121666 else 0)`,
  REWRITE_TAC[dalek_field51_bound] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MP(SPEC `i:num` th)(ASSUME `i<5`))) THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:num->num`;`b:num->num`] DALEK_FIELD51_RANGES) THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:num->num`;`b:num->num`] DALEK_FIELD51_RANGES) THEN ASM_MESON_TAC[];
    GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`a:num->num`;`1`] DALEK_POW2K_LIMBS) THEN ASM_REWRITE_TAC[ARITH] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `dalek_mul_coeffs a b` DALEK_SQUARE_CARRY_BOUNDS) THEN
    ANTS_TAC THENL [MATCH_MP_TAC DALEK_MUL_COEFFICIENT_BOUNDS THEN ASM_MESON_TAC[];MESON_TAC[]];
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let DALEK_FIELD51_BOUND_TAC =
  let rules=CONJUNCTS DALEK_DIFFERENTIAL_BOUNDS in
  let basic = REWRITE_TAC[dalek_field51_bound] THEN W(fun (hs,w) ->
    let j=variant (freesl (w::map (concl o snd) hs)) `j:num` in
    X_GEN_TAC j THEN DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_ASSUM(fun th -> let fact=SPEC j th in
      FIRST(map (fun h -> ACCEPT_TAC(CONV_RULE NUM_REDUCE_CONV h)) (CONJUNCTS(UNDISCH fact))))) in
  let rec solve g = (CONV_TAC(REDEPTH_CONV ETA_CONV) THEN FIRST
    [MATCH_ACCEPT_TAC(el 5 rules);
     (MATCH_MP_TAC(el 1 rules) THEN CONJ_TAC THEN solve);
     (MATCH_MP_TAC(el 2 rules) THEN CONJ_TAC THEN solve);
     (MATCH_MP_TAC(el 3 rules) THEN solve);
     (MATCH_MP_TAC(el 4 rules) THEN CONJ_TAC THEN solve);
     (MATCH_MP_TAC(el 0 rules) THEN solve);
     basic]) g in solve;;
let DALEK_DIFFERENTIAL_BOUND_TAC =
  fun (hs,w as g) ->
    let i,bod=dest_forall w in let cond,body=dest_imp bod in
    let pieces=conjuncts body in
    let prove_one atom =
      let left,right=dest_binop `(<):num->num->bool` atom in
      let bits=if aconv (rhs(concl(NUM_REDUCE_CONV right))) (mk_numeral(power_num(num 2)(num 52))) then 52 else 53 in
      let f=rhs(concl(REDEPTH_CONV ETA_CONV(mk_abs(i,left)))) in
      let goal=list_mk_comb(`dalek_field51_bound`,[mk_small_numeral bits;f]) in
      SUBGOAL_THEN goal (fun th ->
         MP_TAC(SPEC i (REWRITE_RULE[dalek_field51_bound] th)) THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN NO_TAC) THEN DALEK_FIELD51_BOUND_TAC in
    (X_GEN_TAC i THEN DISCH_TAC THEN
      fun g -> if length pieces=1 then prove_one(hd pieces) g else
       (REPEAT CONJ_TAC THENL map prove_one pieces) g) g;;

let DALEK_DIFFERENTIAL_LIMB_RANGES = prove
 (`!delta x z u w. (!i. i<5 ==> delta i<2 EXP 52 /\ x i<2 EXP 52 /\ z i<2 EXP 52 /\ u i<2 EXP 52 /\ w i<2 EXP 52)
   ==> !i. i<5 ==> FST(FST(dalek_differential_limbs delta x z u w)) i<2 EXP 52 /\
                   SND(FST(dalek_differential_limbs delta x z u w)) i<2 EXP 52 /\
                   FST(SND(dalek_differential_limbs delta x z u w)) i<2 EXP 52 /\
                   SND(SND(dalek_differential_limbs delta x z u w)) i<2 EXP 52`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[dalek_differential_limbs;LET_DEF;LET_END_DEF;FST;SND] THEN
  DALEK_DIFFERENTIAL_BOUND_TAC);;
(* All scalar field operations below use the prime from RFC 7748 section 5.
   Taking residues before subtraction keeps the natural-number subtraction exact. *)
let dalek_field51_residue = new_definition
 `dalek_field51_residue f = dalek_field51_number f MOD (2 EXP 255-19)`;;
let dalek_rfc_sub = new_definition
 `dalek_rfc_sub x z = ((x MOD (2 EXP 255-19) + (2 EXP 255-19)) - z MOD (2 EXP 255-19)) MOD (2 EXP 255-19)`;;
let DALEK_RFC_SUB_ADD = prove
 (`!x z. (dalek_rfc_sub x z + z) MOD (2 EXP 255-19) = x MOD (2 EXP 255-19)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_rfc_sub] THEN
  ABBREV_TAC `p=2 EXP 255-19` THEN
  TRANS_TAC EQ_TRANS `(((x MOD p + p) - z MOD p) + z MOD p) MOD p` THEN CONJ_TAC THENL
   [CONV_TAC MOD_DOWN_CONV THEN REFL_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `((x MOD p+p)-z MOD p) + z MOD p = p*1 + x MOD p` SUBST1_TAC THENL
   [MP_TAC(SPECL [`z:num`;`p:num`] MOD_LT_EQ_LT) THEN EXPAND_TAC "p" THEN ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD;MOD_MOD_REFL]]);;
let DALEK_RFC_A24 = prove
 (`!aa bb. (bb + 121666 * dalek_rfc_sub aa bb) MOD (2 EXP 255-19) =
            (aa + 121665 * dalek_rfc_sub aa bb) MOD (2 EXP 255-19)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NUM_RING `bb + 121666*e = (e+bb) + 121665*e`] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[DALEK_RFC_SUB_ADD]);;
let DALEK_DIFFERENTIAL_RESIDUES = prove
 (`(!a b. dalek_field51_residue (\i. a i + b i) = (dalek_field51_residue a + dalek_field51_residue b) MOD (2 EXP 255-19)) /\
   (!a b. dalek_field51_bound 52 b ==> dalek_field51_residue(dalek_field51_diff a b) =
          dalek_rfc_sub (dalek_field51_residue a) (dalek_field51_residue b)) /\
   (!a. dalek_field51_residue(dalek_pow2k_limbs a 1) = dalek_field51_residue a EXP 2 MOD (2 EXP 255-19)) /\
   (!a b. dalek_field51_residue(dalek_square_limbs(dalek_mul_coeffs a b)) =
          (dalek_field51_residue a * dalek_field51_residue b) MOD (2 EXP 255-19)) /\
   dalek_field51_residue (\i. if i=0 then 121666 else 0) = 121666`,
    let cancel=REWRITE_RULE[CONG](NUMBER_RULE `!x y z n. (x+z == y+z) (mod n) ==> (x==y)(mod n)`) in
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[dalek_field51_residue;DALEK_FIELD51_SUM;MOD_ADD_MOD];
    REPEAT GEN_TAC THEN REWRITE_TAC[dalek_field51_bound;dalek_field51_residue] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:num->num`;`b:num->num`] DALEK_FIELD51_DIFFERENCE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`dalek_field51_number(dalek_field51_diff a b)`;`dalek_rfc_sub (dalek_field51_number a) (dalek_field51_number b)`;
                  `dalek_field51_number b`;`2 EXP 255-19`] cancel) THEN
    ASM_REWRITE_TAC[DALEK_RFC_SUB_ADD;dalek_rfc_sub;MOD_MOD_REFL];
    GEN_TAC THEN REWRITE_TAC[ARITH_RULE `1=SUC 0`;dalek_pow2k_limbs;dalek_field51_residue;DALEK_SQUARE_RESIDUE;MOD_EXP_MOD];
    REWRITE_TAC[dalek_field51_residue;DALEK_MUL_RESIDUE;MOD_MULT_MOD2];
    REWRITE_TAC[dalek_field51_residue;dalek_field51_number;dalek_field51_value] THEN CONV_TAC NUM_REDUCE_CONV]);;

let dalek_projective_residues = new_definition
 `dalek_projective_residues ((x,z),(u,w)) =
    ((dalek_field51_residue x,dalek_field51_residue z),(dalek_field51_residue u,dalek_field51_residue w))`;;
let dalek_rfc7748_step = new_definition
 `dalek_rfc7748_step delta ((x,z),(u,w)) =
    let p=2 EXP 255-19 in
    let a=(x+z) MOD p and b=dalek_rfc_sub x z and c=(u+w) MOD p and d=dalek_rfc_sub u w in
    let aa=a EXP 2 MOD p and bb=b EXP 2 MOD p and da=(d*a) MOD p and cb=(c*b) MOD p in
    let e=dalek_rfc_sub aa bb in
    (((aa*bb) MOD p,(e*((aa+121665*e) MOD p)) MOD p),
     (((da+cb) MOD p) EXP 2 MOD p,(delta*(dalek_rfc_sub da cb EXP 2 MOD p)) MOD p))`;;
let DALEK_DIFFERENTIAL_RFC7748 = prove
 (`!delta x z u w. (!i. i<5 ==> delta i<2 EXP 52 /\ x i<2 EXP 52 /\ z i<2 EXP 52 /\ u i<2 EXP 52 /\ w i<2 EXP 52)
  ==> dalek_projective_residues(dalek_differential_limbs delta x z u w) =
      dalek_rfc7748_step (dalek_field51_residue delta) (dalek_projective_residues ((x,z),(u,w)))`,
  let x=`x:num->num` and z=`z:num->num` and u=`u:num->num` and w=`w:num->num` in
  let add a b = mk_abs(`i:num`,mk_binary "+"(mk_comb(a,`i:num`),mk_comb(b,`i:num`))) in
  let diff a b = list_mk_comb(`dalek_field51_diff`,[a;b]) in
  let sq a=list_mk_comb(`dalek_pow2k_limbs`,[a;`1`]) in
  let mul a b=mk_comb(`dalek_square_limbs`,list_mk_comb(`dalek_mul_coeffs`,[a;b])) in
  let a=add x z and b=diff x z and c=add u w and d=diff u w in
  let steps = CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun (lhs,rhs) ->
   let th=SPECL [lhs;rhs] (el 1 steps) in
   SUBGOAL_THEN (lhand(concl th)) (ASSUME_TAC o MP th) THENL [DALEK_FIELD51_BOUND_TAC;ALL_TAC])
   [x,z;u,w;sq a,sq b;mul a d,mul b c] THEN
  REWRITE_TAC[dalek_differential_limbs;dalek_projective_residues;dalek_rfc7748_step;LET_DEF;LET_END_DEF] THEN
  REPEAT(CHANGED_TAC(CONV_TAC(REDEPTH_CONV ETA_CONV) THEN ASM_REWRITE_TAC[el 0 steps;el 2 steps;el 3 steps;el 4 steps])) THEN
  REWRITE_TAC[prove(`!a b. (b+(121666*dalek_rfc_sub a b) MOD (2 EXP 255-19)) MOD (2 EXP 255-19) =
                            (a+121665*dalek_rfc_sub a b) MOD (2 EXP 255-19)`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM DALEK_RFC_A24] THEN CONV_TAC MOD_DOWN_CONV THEN REFL_TAC)] THEN
  REWRITE_TAC[MULT_SYM]);;
