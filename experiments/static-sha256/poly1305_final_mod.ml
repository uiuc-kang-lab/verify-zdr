(* Redundant accumulator digits are first converted to canonical radix
   digits and then conditionally reduced modulo 2^130-5. *)
let poly1305_select_digits = new_definition
 `poly1305_select_digits (a0,a1,a2,a3,a4) =
    let z0 = a0 + 5 in let z1 = a1 + z0 DIV 2 EXP 26 in
    let z2 = a2 + z1 DIV 2 EXP 26 in let z3 = a3 + z2 DIV 2 EXP 26 in
    let z4 = a4 + z3 DIV 2 EXP 26 in
    if z4 < 2 EXP 26 then (a0,a1,a2,a3,a4)
    else (z0 MOD 2 EXP 26,z1 MOD 2 EXP 26,z2 MOD 2 EXP 26,z3 MOD 2 EXP 26,z4 MOD 2 EXP 26)`;;

let POLY1305_NORMAL_DIGITS = prove
 (`!h0 h1 h2 h3 h4. poly1305_h_bound (h0,h1,h2,h3,h4)
    ==> poly1305_r_bound (poly1305_carry_digits (h0,h1,h2,h3,h4))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_h_bound;poly1305_carry_digits;LET_DEF;LET_END_DEF;poly1305_r_bound] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIV_LT;ARITH_RULE `x <= 67108863 ==> x < 67108864`;ADD_CLAUSES] THEN
  ASM_CASES_TAC `h1 < 67108864` THENL
   [ASM_SIMP_TAC[DIV_LT;MOD_LT;ADD_CLAUSES;MULT_CLAUSES;ARITH_RULE `x <= 67108863 ==> x < 67108864`] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `h1 MOD 67108864 <= 64` ASSUME_TAC THENL
     [MP_TAC(SPECL [`h1:num`;`67108864`] MOD_CASES) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    REPEAT CONJ_TAC THEN (fun (asl,w as g) ->
      let bound = poly1305_upper (map snd asl) (lhand w) in (MP_TAC bound THEN ASM_ARITH_TAC) g)]);;

let POLY1305_SELECT_VALUE =
 let base = `67108864` in
 let digits = map (fun s -> mk_var(s,`:num`)) ["a0";"a1";"a2";"a3";"a4"] in
 let quotient = map (fun s -> mk_var(s,`:num`)) ["q0";"q1";"q2";"q3";"q4"] in
 let residue = map (fun s -> mk_var(s,`:num`)) ["r0";"r1";"r2";"r3";"r4"] in
 let pack limbs = mk_comb(`poly1305_num`,end_itlist (fun x y->mk_pair(x,y)) limbs) in
 let plus x y=mk_binop `(+):num->num->num` x y and times x y=mk_binop `(*):num->num->num` x y in
 let less x y=mk_binary "<" (x,y) in
 let carry_inputs=map2 plus digits (`5`::butlast quotient) in
 let equations=map2 (fun n (q,r)->mk_eq(n,plus(times q base)r)) carry_inputs (zip quotient residue) in
 (* Carry equalities reconstruct H+5. Keep DIV and MOD out of the linear
    arithmetic solver by proving the numeric identities for arbitrary limbs. *)
 let weighted = prove(list_mk_forall(digits@quotient@residue,mk_imp(list_mk_conj equations,
   mk_eq(plus(pack digits)`5`,plus(times(last quotient)`2 EXP 130`)(pack residue)))),
   REWRITE_TAC[poly1305_num] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC) in
 let small = prove(list_mk_forall(digits,mk_imp(list_mk_conj(map(fun a->less a base)digits),less(pack digits)`2 EXP 130`)),
   REWRITE_TAC[poly1305_num] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC) in
 (* A canonical input is below 2^130. Adding five therefore produces a
    top carry of either zero or one, determining the single subtraction. *)
 let reduce = prove
  (`!h r z q t. h<2 EXP 130 /\ r<2 EXP 130 /\ h+5=q*2 EXP 130+r /\ z=q*67108864+t /\ t<67108864 ==>
     (if z<67108864 then h else r)=h MOD (2 EXP 130-5)`,
   CONV_TAC NUM_REDUCE_CONV THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   ASM_CASES_TAC `q=0` THENL
    [SUBGOAL_THEN `z<67108864` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[]] THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
     SUBGOAL_THEN `q<=1` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
     SUBGOAL_THEN `q=1` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
     SUBGOAL_THEN `~(z<67108864)` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[]] THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC]) in
 let nz=EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_eq(base,`0`)))) in
 (* Instantiate the five Euclidean divisions from the binary carry chain. *)
 let rec carries incoming = function
  | []->[]
  | a::rest->let z=plus a incoming in
    let q=mk_binop `(DIV)` z base and r=mk_binop `(MOD)` z base in
    (z,q,r,MP(SPECL[z;base]DIVISION)nz)::carries q rest in
 let elems=carries `5` digits in
 let qs=map(fun(_,q,_,_)->q)elems and rs=map(fun(_,_,r,_)->r)elems in
 let divs=map(fun(_,_,_,th)->CONJUNCT1 th)elems and mods=map(fun(_,_,_,th)->CONJUNCT2 th)elems in
 let exact=MP(SPECL(digits@qs@rs)weighted)(end_itlist CONJ divs) in
 let rb=MP(SPECL rs small)(end_itlist CONJ mods) in
 let z,q,r,_=last elems in
 prove(`!a0 a1 a2 a3 a4. poly1305_r_bound(a0,a1,a2,a3,a4) ==>
    poly1305_num(poly1305_select_digits(a0,a1,a2,a3,a4)) =
      poly1305_num(a0,a1,a2,a3,a4) MOD (2 EXP 130 - 5)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun bounded ->
   let hs=CONJUNCTS(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[poly1305_r_bound]bounded)) in
   let strict=map(MATCH_MP(ARITH_RULE `a<=67108863 ==> a<67108864`)) hs in
   let hb=MP(SPECL digits small)(end_itlist CONJ strict) in
   let result=MP(SPECL[pack digits;pack rs;z;q;r]reduce)(end_itlist CONJ[hb;rb;exact;last divs;last mods]) in
   REWRITE_TAC[poly1305_select_digits;LET_DEF;LET_END_DEF;ARITH_RULE `2 EXP 26=67108864`] THEN GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN ACCEPT_TAC result));;

let poly1305_finish_masks = prove
 (`!x:int32. word_ule x (word 67108928) ==>
    (word_ishr (word_add x (word 0xfc000000)) 31 =
      if word_ult x (word 67108864) then word_not (word 0) else word 0) /\
    (word_sub (word_ushr (word_add x (word 0xfc000000)) 31) (word 1) =
      if word_ult x (word 67108864) then word 0 else word_not(word 0))`,
  GEN_TAC THEN BITBLAST_TAC);;

let poly1305_pack_limbs = new_definition
 `poly1305_pack_limbs ((a:int32),b,c,d,e) =
    poly1305_pack(word_or a (word_shl b 26),word_or (word_ushr b 6) (word_shl c 20),
                  word_or (word_ushr c 12) (word_shl d 14),word_or (word_ushr d 18) (word_shl e 8))`;;

let POLY1305_PACK_LIMBS_VALUE = prove
 (`!a b c d e. poly1305_r_bound(poly1305_limbvals (a,b,c,d,e)) ==>
      val(poly1305_pack_limbs(a,b,c,d,e)) = poly1305_num(poly1305_limbvals(a,b,c,d,e)) MOD 2 EXP 128`,
  let join = prove
   (`!(a:26 word) (b:26 word) (c:26 word) (d:26 word) (e:26 word).
       poly1305_pack_limbs(word_zx a, word_zx b, word_zx c, word_zx d, word_zx e) =
       word_zx (word_join e (word_join d (word_join c (word_join b a:52 word):78 word):104 word):130 word)`,
    REWRITE_TAC[poly1305_pack_limbs;poly1305_pack] THEN REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST) in
  let fit = prove
   (`!x:int32. val x <= 67108863 ==> word_zx(word_zx x:26 word):int32 = x`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_ZX_GEN] THEN
    CONV_TAC (DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<=67108863 ==> n<67108864 /\ n<4294967296`]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_r_bound;poly1305_limbvals;poly1305_num] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  MP_TAC(SPECL(map (fun w -> mk_icomb(`word_zx:int32->26 word`,w))
               [`a:int32`;`b:int32`;`c:int32`;`d:int32`;`e:int32`]) join) THEN
  ASM_SIMP_TAC[fit] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN;VAL_WORD_JOIN] THEN CONV_TAC (DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<=67108863 ==> n<67108864`] THEN
  (fun (asl,w as g) ->
    let upper = poly1305_upper (map snd asl) in
    let drop tm = let x,n=dest_binop `(MOD)` tm in
      let th = upper x in let b=rand(concl th) in
      MATCH_MP MOD_LT (MATCH_MP LET_TRANS (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` b n))))) in
    CONV_TAC (DEPTH_CONV drop) g) THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING);;
let poly1305_normalize_words = new_definition
 `poly1305_normalize_words ((h0:int32),h1,h2,h3,h4) =
    let q2 = word_add h2 (word_ushr h1 26) in let q3 = word_add h3 (word_ushr q2 26) in
    let q4 = word_add h4 (word_ushr q3 26) in let k = word_ushr q4 26 in
    let q0 = word_add (word_add k (word_shl k 2)) h0 in let m = word 67108863 in
    ((word_and q0 m,word_add (word_and h1 m) (word_ushr q0 26),word_and q2 m,word_and q3 m,word_and q4 m),q4)`;;

let poly1305_plus5_words = new_definition
 `poly1305_plus5_words ((a0:int32),a1,a2,a3,a4) =
    let z0 = word_add a0 (word 5) in let z1 = word_add a1 (word_ushr z0 26) in
    let z2 = word_add a2 (word_ushr z1 26) in let z3 = word_add a3 (word_ushr z2 26) in
    (z0,z1,z2,z3,word_add a4 (word_ushr z3 26))`;;

let poly1305_plus5_digits = new_definition
 `poly1305_plus5_digits (a0,a1,a2,a3,a4) =
    let z0 = a0 + 5 in let z1 = a1 + z0 DIV 67108864 in
    let z2 = a2 + z1 DIV 67108864 in let z3 = a3 + z2 DIV 67108864 in
    (z0,z1,z2,z3,a4 + z3 DIV 67108864)`;;

let poly1305_select_words = new_definition
 `poly1305_select_words ((a0:int32),a1,a2,a3,a4) (z0,z1,z2,z3,z4) =
    if word_ult z4 (word 67108864) then (a0,a1,a2,a3,a4)
    else let m=word 67108863 in (word_and z0 m,word_and z1 m,word_and z2 m,word_and z3 m,word_and z4 m)`;;

let poly1305_emit_words = new_definition
 `poly1305_emit_words ((a0:int32),a1,a2,a3,a4) (z0,z1,z2,z3,z4) q4 =
    let t = word_add z4 (word 0xfc000000) in let keep = word_ishr t 31 in
    let take = word_sub (word_ushr t 31) (word 1) in let low = word_and take (word 67108863) in
    let pick = \x y. word_or (word_and keep x) (word_and low y) in
    poly1305_pack_limbs (pick a0 z0,pick a1 z1,pick a2 z2,pick a3 z3,
                         word_or (word_and keep q4) (word_and take z4))`;;

let POLY1305_FINISH_EMIT = prove
 (`!h. poly1305_pack(poly1305_finish_words h) =
    poly1305_emit_words (FST(poly1305_normalize_words h))
         (poly1305_plus5_words(FST(poly1305_normalize_words h))) (SND(poly1305_normalize_words h))`,
  REWRITE_TAC[FORALL_PAIR_THM;poly1305_finish_words;poly1305_emit_words;poly1305_plus5_words;
              poly1305_normalize_words;poly1305_pack_limbs;LET_DEF;LET_END_DEF;FST;SND]);;

let POLY1305_MASK_SELECT = prove
 (`!a0 a1 a2 a3 a4 z0 z1 z2 z3 z4 q4.
    word_and q4 (word 67108863) = a4 /\ word_ule z4 (word 67108928) ==>
    poly1305_emit_words (a0,a1,a2,a3,a4) (z0,z1,z2,z3,z4) q4 =
    poly1305_pack_limbs(poly1305_select_words (a0,a1,a2,a3,a4) (z0,z1,z2,z3,z4))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    (STRIP_ASSUME_TAC o MATCH_MP poly1305_finish_masks)) THEN
  ASM_REWRITE_TAC[poly1305_emit_words;poly1305_select_words;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[poly1305_pack_limbs;poly1305_pack;WORD_AND_NOT0;WORD_AND_0;WORD_OR_0] THEN
  CONV_TAC WORD_BLAST);;

let poly1305_final_values defs (asl,w) =
  let mask = CONV_RULE NUM_REDUCE_CONV (ISPEC `26` (GEN `k:num` (SPEC_ALL VAL_WORD_AND_MASK_WORD))) in
  let ub = poly1305_upper (map snd asl) in
  let drop tm = let x,n=dest_binop `(MOD)` tm in let th=ub x in
    MATCH_MP MOD_LT (MATCH_MP LET_TRANS(CONJ th (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` (rand(concl th)) n))))) in
  (REWRITE_TAC(defs @ [poly1305_limbvals;LET_DEF;LET_END_DEF;FST;SND;mask;VAL_WORD_ADD;VAL_WORD_SHL;VAL_WORD_USHR;VAL_WORD;DIMINDEX_32]) THEN
   CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV drop)) (asl,w);;

let POLY1305_NORMALIZE_WORDS_EXACT = prove
 (`!h. poly1305_h_bound(poly1305_limbvals h) ==>
    poly1305_limbvals(FST(poly1305_normalize_words h)) = poly1305_carry_digits(poly1305_limbvals h)`,
  REWRITE_TAC[FORALL_PAIR_THM;poly1305_h_bound;poly1305_limbvals] THEN REPEAT GEN_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  poly1305_final_values [poly1305_normalize_words;poly1305_carry_digits] THEN
  ASM_SIMP_TAC[DIV_LT;MOD_LT;ADD_CLAUSES;ARITH_RULE `x <= 67108863 ==> x < 67108864`;
               ARITH_RULE `x+4*x=5*x`;ARITH_RULE `4*x+x+y=5*x+y`; ADD_AC]);;

let POLY1305_PLUS5_WORDS_EXACT = prove
 (`!a. poly1305_r_bound(poly1305_limbvals a) ==>
    poly1305_limbvals(poly1305_plus5_words a) = poly1305_plus5_digits(poly1305_limbvals a)`,
  REWRITE_TAC[FORALL_PAIR_THM;poly1305_r_bound;poly1305_limbvals] THEN REPEAT GEN_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN poly1305_final_values [poly1305_plus5_words;poly1305_plus5_digits] THEN REFL_TAC);;
let POLY1305_SELECT_BOUND = prove
 (`!a. poly1305_r_bound a ==> poly1305_r_bound(poly1305_select_digits a)`,
  REWRITE_TAC[FORALL_PAIR_THM;poly1305_select_digits;LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[poly1305_r_bound] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  (fun (asl,w as g) -> let th = poly1305_upper (map snd asl) (lhand w) in (MP_TAC th THEN ARITH_TAC) g));;

let POLY1305_SELECT_WORDS_EXACT = prove
 (`!a z. poly1305_r_bound(poly1305_limbvals a) /\
         poly1305_limbvals z = poly1305_plus5_digits(poly1305_limbvals a)
    ==> word_ule (SND(SND(SND(SND z)))) (word 67108928) /\
        poly1305_limbvals(poly1305_select_words a z) = poly1305_select_digits(poly1305_limbvals a)`,
  let mask = CONV_RULE NUM_REDUCE_CONV (ISPEC `26` (GEN `k:num` (SPEC_ALL VAL_WORD_AND_MASK_WORD))) in
  REWRITE_TAC[FORALL_PAIR_THM;poly1305_plus5_digits;poly1305_select_digits;poly1305_select_words;poly1305_limbvals;
              poly1305_r_bound;LET_DEF;LET_END_DEF;SND;word_ule;word_ult;relational2;VAL_WORD;DIMINDEX_32;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(fun (asl,w as g) -> let th = poly1305_upper (map snd asl) (lhand w) in (MP_TAC th THEN ARITH_TAC) g);
    COND_CASES_TAC THEN ASM_REWRITE_TAC[poly1305_limbvals;mask]]);;

let POLY1305_FINISH_VALUE =
  let norm = prove(`!h. poly1305_h_bound h ==> poly1305_r_bound(poly1305_carry_digits h)`,
                   REWRITE_TAC[FORALL_PAIR_THM;POLY1305_NORMAL_DIGITS]) in
  let carry = prove(`!h. poly1305_num(poly1305_carry_digits h) MOD (2 EXP 130 - 5) = poly1305_num h MOD (2 EXP 130 - 5)`,
                   REWRITE_TAC[FORALL_PAIR_THM;POLY1305_CARRY_MOD]) in
  let choose = prove(`!a. poly1305_r_bound a ==> poly1305_num(poly1305_select_digits a) = poly1305_num a MOD (2 EXP 130 - 5)`,
                   REWRITE_TAC[FORALL_PAIR_THM;POLY1305_SELECT_VALUE]) in
  let mask = prove(`!a z q4. word_and q4 (word 67108863) = SND(SND(SND(SND a))) /\
                             word_ule (SND(SND(SND(SND z)))) (word 67108928)
             ==> poly1305_emit_words a z q4 = poly1305_pack_limbs(poly1305_select_words a z)`,
                     REWRITE_TAC[FORALL_PAIR_THM;SND;POLY1305_MASK_SELECT]) in
  let high = prove(`!h. word_and (SND(poly1305_normalize_words h)) (word 67108863) =
                         SND(SND(SND(SND(FST(poly1305_normalize_words h)))))`,
                    REWRITE_TAC[FORALL_PAIR_THM;poly1305_normalize_words;LET_DEF;LET_END_DEF;FST;SND]) in
  let pack = prove(`!a. poly1305_r_bound(poly1305_limbvals a) ==>
    val(poly1305_pack_limbs a) = poly1305_num(poly1305_limbvals a) MOD 2 EXP 128`,
                    REWRITE_TAC[FORALL_PAIR_THM;POLY1305_PACK_LIMBS_VALUE]) in
  prove
   (`!h. poly1305_h_bound(poly1305_limbvals h) ==>
         val(poly1305_pack(poly1305_finish_words h)) =
           poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5) MOD 2 EXP 128`,
    GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `a=FST(poly1305_normalize_words h)` THEN ABBREV_TAC `z=poly1305_plus5_words a` THEN
    SUBGOAL_THEN `poly1305_limbvals a = poly1305_carry_digits(poly1305_limbvals h)` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN ASM_SIMP_TAC[POLY1305_NORMALIZE_WORDS_EXACT];ALL_TAC] THEN
    SUBGOAL_THEN `poly1305_r_bound(poly1305_limbvals a)` ASSUME_TAC THENL [ASM_SIMP_TAC[norm];ALL_TAC] THEN
    SUBGOAL_THEN `poly1305_limbvals z = poly1305_plus5_digits(poly1305_limbvals a)` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[POLY1305_PLUS5_WORDS_EXACT];ALL_TAC] THEN
    MP_TAC(SPECL[`a:int32#int32#int32#int32#int32`;`z:int32#int32#int32#int32#int32`] POLY1305_SELECT_WORDS_EXACT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    REWRITE_TAC[POLY1305_FINISH_EMIT] THEN
    ASM_SIMP_TAC[mask;high;pack;choose;carry;POLY1305_SELECT_BOUND;norm]);;

let POLY1305_TAG_VALUE = prove
 (`!h pad. poly1305_h_bound(poly1305_limbvals h) ==>
      val(poly1305_pad_add (poly1305_finish_words h) pad) =
      (poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5) + val(poly1305_pack pad)) MOD 2 EXP 128`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY1305_PAD_ADD;VAL_WORD_ADD;DIMINDEX_128;POLY1305_FINISH_VALUE] THEN
  MP_TAC(SPECL[`poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5)`;`val(poly1305_pack pad)`;`2 EXP 128`] MOD_ADD_MOD) THEN
  SIMP_TAC[MOD_LT;REWRITE_RULE[DIMINDEX_128] (ISPEC `poly1305_pack pad` VAL_BOUND)]);;

let CANDIDATE_POLY1305_FINAL_MOD =
  let raw = SPEC_ALL CANDIDATE_POLY1305_FINAL in
  let layout,body = dest_imp(concl raw) in
  let head,args = strip_comb body in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let s,old = dest_abs post in
  let pc,remaining = dest_conj old in
  let bytes,wiped = dest_conj remaining in
  let tag,pad = dest_comb(rhs bytes) in
  let h = rand(rand tag) in
  let reduced = SPECL[h;pad] POLY1305_TAG_VALUE in
  let valid,formula = dest_imp(concl reduced) in
  let numeric = mk_eq(mk_icomb(`val:int128->num`,lhs bytes),rhs formula) in
  GEN_ALL(prove(mk_imp(mk_conj(layout,valid),list_mk_comb(head,
    [step;pre;mk_abs(s,list_mk_conj[pc;numeric;wiped]);frame])),
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ENSURES_POSTCONDITION_TAC post THEN
    BETA_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ACCEPT_TAC(MP reduced (ASSUME valid));
      ACCEPT_TAC(MP raw (ASSUME layout))]));;
