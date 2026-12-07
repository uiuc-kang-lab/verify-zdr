(* Radix-2^26 reconstruction and the exact integer identities behind the
   five wrapped columns and their carry propagation. *)
let poly1305_num = new_definition
 `poly1305_num (a0,a1,a2,a3,a4) = a0 + 2 EXP 26 * (a1 + 2 EXP 26 * (a2 + 2 EXP 26 * (a3 + 2 EXP 26 * a4)))`;;

let poly1305_diagonal = new_definition
 `poly1305_diagonal (r0,r1,r2,r3,r4) (a0,a1,a2,a3,a4) =
   ((a0*r0 + 5*a1*r4 + 5*a2*r3 + 5*a3*r2 + 5*a4*r1),(a0*r1 + a1*r0 + 5*a2*r4 + 5*a3*r3 + 5*a4*r2),(a0*r2 + a1*r1 + a2*r0 + 5*a3*r4 + 5*a4*r3),(a0*r3 + a1*r2 + a2*r1 + a3*r0 + 5*a4*r4),(a0*r4 + a1*r3 + a2*r2 + a3*r1 + a4*r0))`;;

let POLY1305_DIAGONAL_MOD = prove
 (`!r0 r1 r2 r3 r4 a0 a1 a2 a3 a4.
    poly1305_num (poly1305_diagonal (r0,r1,r2,r3,r4) (a0,a1,a2,a3,a4)) MOD (2 EXP 130 - 5) =
    (poly1305_num (r0,r1,r2,r3,r4) * poly1305_num (a0,a1,a2,a3,a4)) MOD (2 EXP 130 - 5)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `poly1305_num (r0,r1,r2,r3,r4) * poly1305_num (a0,a1,a2,a3,a4) =
     (2 EXP 130 - 5) * ((a1*r4 + a2*r3 + a3*r2 + a4*r1) + 2 EXP 26 * ((a2*r4 + a3*r3 + a4*r2) + 2 EXP 26 * ((a3*r4 + a4*r3) + 2 EXP 26 * ((a4*r4))))) +
     poly1305_num (poly1305_diagonal (r0,r1,r2,r3,r4) (a0,a1,a2,a3,a4))`
    SUBST1_TAC THENL
   [REWRITE_TAC[poly1305_num;poly1305_diagonal] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING;
    REWRITE_TAC[MOD_MULT_ADD]]);;

let poly1305_carry_digits = new_definition
 `poly1305_carry_digits (d0,d1,d2,d3,d4) =
    let t1 = d1 + d0 DIV 2 EXP 26 in
    let t2 = d2 + t1 DIV 2 EXP 26 in
    let t3 = d3 + t2 DIV 2 EXP 26 in
    let t4 = d4 + t3 DIV 2 EXP 26 in
    let t0 = d0 MOD 2 EXP 26 + 5 * (t4 DIV 2 EXP 26) in
    (t0 MOD 2 EXP 26, t1 MOD 2 EXP 26 + t0 DIV 2 EXP 26,
     t2 MOD 2 EXP 26,t3 MOD 2 EXP 26,t4 MOD 2 EXP 26)`;;

let POLY1305_CARRY_MOD = prove
 (`!d0 d1 d2 d3 d4. poly1305_num (poly1305_carry_digits (d0,d1,d2,d3,d4)) MOD (2 EXP 130 - 5) =
                    poly1305_num (d0,d1,d2,d3,d4) MOD (2 EXP 130 - 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_carry_digits;LET_DEF;LET_END_DEF;poly1305_num] THEN
  ABBREV_TAC `t1 = d1 + d0 DIV 2 EXP 26` THEN ABBREV_TAC `t2 = d2 + t1 DIV 2 EXP 26` THEN
  ABBREV_TAC `t3 = d3 + t2 DIV 2 EXP 26` THEN ABBREV_TAC `t4 = d4 + t3 DIV 2 EXP 26` THEN
  ABBREV_TAC `t0 = d0 MOD 2 EXP 26 + 5 * (t4 DIV 2 EXP 26)` THEN
  W(fun (_,goal) ->
    let l = lhand(lhs goal) and r = lhand(rhs goal) in
    SUBGOAL_THEN (mk_eq(r,list_mk_comb(`(+):num->num->num`,
      [mk_comb(`(*)(2 EXP 130 - 5)`,`t4 DIV 2 EXP 26`);l]))) SUBST1_TAC) THENL
   [MAP_EVERY (fun n -> MP_TAC(SPECL[n;`2 EXP 26`] DIVISION)) [`d0:num`;`t0:num`;`t1:num`;`t2:num`;`t3:num`;`t4:num`] THEN
    RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]]);;

let poly1305_limbvals = new_definition
 `poly1305_limbvals ((w0:int32),(w1:int32),(w2:int32),(w3:int32),(w4:int32)) =
    (val w0,val w1,val w2,val w3,val w4)`;;

let poly1305_block_add = new_definition
 `poly1305_block_add (h0,h1,h2,h3,h4) (m:int128) =
    (h0 + val(word_subword m (0,26):int32),h1 + val(word_subword m (26,26):int32),
     h2 + val(word_subword m (52,26):int32),h3 + val(word_subword m (78,26):int32),
     h4 + 2 EXP 24 + val(word_subword m (104,24):int32))`;;

let poly1305_r_bound = new_definition
 `poly1305_r_bound (r0,r1,r2,r3,r4) <=>
   r0 <= 2 EXP 26 - 1 /\ r1 <= 2 EXP 26 - 1 /\ r2 <= 2 EXP 26 - 1 /\
   r3 <= 2 EXP 26 - 1 /\ r4 <= 2 EXP 26 - 1`;;

let poly1305_h_bound = new_definition
 `poly1305_h_bound (h0,h1,h2,h3,h4) <=>
   h0 <= 2 EXP 26 - 1 /\ h1 <= 2 EXP 26 + 64 /\ h2 <= 2 EXP 26 - 1 /\
   h3 <= 2 EXP 26 - 1 /\ h4 <= 2 EXP 26 - 1`;;

(* Carry widths in the linked block routine are justified with ordinary
   kernel theorems for addition, multiplication, quotient and remainder. *)
let poly1305_upper assumptions =
  let bounds = Hashtbl.create 128 in
  do_list (fun th -> if is_binary "<=" (concl th) then Hashtbl.replace bounds (lhand(concl th)) th) assumptions;
  let ub th = rand(concl th) in
  let plus = `(+):num->num->num` and times = `(*):num->num->num` in
  let rem = prove(`!a n. ~(n=0) ==> a MOD n <= n-1`,REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:num`;`n:num`] MOD_LT_EQ) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC) in
  let rec bound tm = try Hashtbl.find bounds tm with Not_found ->
    let th =
      if is_numeral tm then SPEC tm LE_REFL else
      match strip_comb tm with
      | op,[a;b] when op = plus || op = times ->
          MATCH_MP (if op = plus then LE_ADD2 else LE_MULT2) (CONJ(bound a)(bound b))
      | op,[a;b] when op = `(DIV)` ->
          let ta = bound a in MP(SPECL[a;ub ta;b] DIV_MONO) ta
      | op,[a;b] when op = `(MOD)` ->
          let pos = EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_eq(b,`0`)))) in
          MP(SPECL[a;b] rem) pos
      | _ -> failwith "poly1305_upper" in
    let th = CONV_RULE (RAND_CONV NUM_REDUCE_CONV) th in
    Hashtbl.replace bounds tm th; th in
  bound;;

let poly1305_word_exact =
  let less = ARITH_RULE `!x y z. x <= y /\ y < z ==> x < z` in
  let mask = CONV_RULE NUM_REDUCE_CONV (ISPEC `26` (GEN `k:num` (SPEC_ALL VAL_WORD_AND_MASK_WORD))) in
  fun (asl,w) ->
    let upper = poly1305_upper (map snd asl) in
    let drop tm =
      let x,n = dest_binop `(MOD)` tm in
      let bound = upper x in
      let b = rand(concl bound) in
      let good = EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` b n)) in
      MATCH_MP MOD_LT (MP(SPECL[x;b;n] less) (CONJ bound good)) in
    (REWRITE_TAC[poly1305_block;LET_DEF;LET_END_DEF;poly1305_product;poly1305_five;
                 poly1305_lo26;poly1305_carry;poly1305_limbvals;VAL_WORD_ADD;VAL_WORD_MUL;
                 VAL_WORD_ZX_GEN;VAL_WORD_SHL;VAL_WORD_USHR;VAL_WORD;mask;DIMINDEX_32;DIMINDEX_64] THEN
     CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC (DEPTH_CONV (CACHE_CONV drop))) (asl,w);;

let poly1305_msg_bounds =
  let rem = prove(`!x n. ~(n=0) ==> x MOD n <= n-1`,
    REPEAT STRIP_TAC THEN MP_TAC(SPECL[`x:num`;`n:num`] MOD_LT_EQ) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC) in
  map (fun (i,k) ->
    let g = vsubst [mk_small_numeral i,`i:num`;mk_small_numeral k,`k:num`]
      `val(word_subword (m:int128) (i,k):int32) <= 2 EXP k - 1` in
    CONV_RULE (RAND_CONV NUM_REDUCE_CONV) (prove(g,REWRITE_TAC[VAL_WORD_SUBWORD;DIMINDEX_32] THEN
      CONV_TAC (DEPTH_CONV NUM_MIN_CONV) THEN MATCH_MP_TAC rem THEN REWRITE_TAC[EXP_EQ_0;ARITH])))
    [0,26;26,26;52,26;78,26;104,24];;

let POLY1305_BLOCK_EXACT = prove
 (`!r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 m.
   poly1305_r_bound (poly1305_limbvals (r0,r1,r2,r3,r4)) /\
   poly1305_h_bound (poly1305_limbvals (h0,h1,h2,h3,h4))
   ==> poly1305_limbvals (poly1305_block (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) m) =
       poly1305_carry_digits (poly1305_diagonal (poly1305_limbvals (r0,r1,r2,r3,r4))
         (poly1305_block_add (poly1305_limbvals (h0,h1,h2,h3,h4)) m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_r_bound;poly1305_h_bound;poly1305_limbvals] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN MAP_EVERY ASSUME_TAC poly1305_msg_bounds THEN
  poly1305_word_exact THEN REWRITE_TAC[poly1305_carry_digits;poly1305_diagonal;poly1305_block_add;
                                      poly1305_limbvals;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `x + 4*x = 5*x`;ARITH_RULE `y*(5*x) = 5*y*x`;
              CONV_RULE NUM_REDUCE_CONV (SPECL[`x:num`;`2`;`32`;`26`] MOD_MOD_EXP_MIN)] THEN
  CONV_TAC(DEPTH_CONV(CHANGED_CONV (PURE_REWRITE_CONV[ADD_AC;MULT_AC]))) THEN REWRITE_TAC[]);;
let POLY1305_BLOCK_ADD_VALUE = prove
 (`!h0 h1 h2 h3 h4 m. poly1305_num (poly1305_block_add (h0,h1,h2,h3,h4) m) =
                        poly1305_num(h0,h1,h2,h3,h4) + val m + 2 EXP 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_num;poly1305_block_add;VAL_WORD_SUBWORD;DIMINDEX_32] THEN
  let levels = map (fun i -> vsubst [mk_small_numeral (26*i),`i:num`] `val(m:int128) DIV 2 EXP i`) (0--3) in
  MAP_EVERY (fun n -> MP_TAC(SPECL[n;`2 EXP 26`] DIVISION)) levels THEN
  MP_TAC(SPECL[`val (m:int128) DIV 2 EXP 104`;`2 EXP 24`] DIVISION) THEN
  SUBGOAL_THEN `val(m:int128) DIV 2 EXP 128 = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_LT THEN REWRITE_TAC[GSYM DIMINDEX_128;VAL_BOUND];ALL_TAC] THEN
  MP_TAC(ISPEC `m:int128` VAL_BOUND) THEN REWRITE_TAC[DIV_DIV;GSYM EXP_ADD;DIMINDEX_128;DIV_1;EXP] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC);;

let POLY1305_BLOCK_NAT_BOUND = prove
 (`!r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 m.
   poly1305_r_bound (r0,r1,r2,r3,r4) /\ poly1305_h_bound (h0,h1,h2,h3,h4)
   ==> poly1305_h_bound (poly1305_carry_digits
       (poly1305_diagonal (r0,r1,r2,r3,r4) (poly1305_block_add (h0,h1,h2,h3,h4) m)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_r_bound;poly1305_h_bound;poly1305_carry_digits;
    poly1305_diagonal;poly1305_block_add;LET_DEF;LET_END_DEF] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN MAP_EVERY ASSUME_TAC poly1305_msg_bounds THEN REPEAT CONJ_TAC THEN
  (fun (asl,w as g) -> let bound = poly1305_upper (map snd asl) (lhand w) in
    (MP_TAC bound THEN ARITH_TAC) g));;

let POLY1305_BLOCK_MOD =
  let carry = prove
   (`!d. poly1305_num(poly1305_carry_digits d) MOD (2 EXP 130 - 5) = poly1305_num d MOD (2 EXP 130 - 5)`,
    REWRITE_TAC[FORALL_PAIR_THM;POLY1305_CARRY_MOD]) in
  let diagonal = prove
   (`!r a. poly1305_num(poly1305_diagonal r a) MOD (2 EXP 130 - 5) =
           (poly1305_num r * poly1305_num a) MOD (2 EXP 130 - 5)`,
    REWRITE_TAC[FORALL_PAIR_THM;POLY1305_DIAGONAL_MOD]) in
  let add = prove
   (`!h m. poly1305_num(poly1305_block_add h m) = poly1305_num h + val m + 2 EXP 128`,
    REWRITE_TAC[FORALL_PAIR_THM;POLY1305_BLOCK_ADD_VALUE]) in
  let bound = prove
   (`!r h m. poly1305_r_bound r /\ poly1305_h_bound h ==>
            poly1305_h_bound(poly1305_carry_digits(poly1305_diagonal r (poly1305_block_add h m)))`,
    REWRITE_TAC[FORALL_PAIR_THM;POLY1305_BLOCK_NAT_BOUND]) in
  let exact = prove
   (`!r h m. poly1305_r_bound(poly1305_limbvals r) /\ poly1305_h_bound(poly1305_limbvals h)
      ==> poly1305_limbvals(poly1305_block r h m) = poly1305_carry_digits
            (poly1305_diagonal (poly1305_limbvals r) (poly1305_block_add (poly1305_limbvals h) m))`,
    REWRITE_TAC[FORALL_PAIR_THM;POLY1305_BLOCK_EXACT]) in
  prove
   (`!r h m. poly1305_r_bound (poly1305_limbvals r) /\ poly1305_h_bound (poly1305_limbvals h)
       ==> poly1305_h_bound (poly1305_limbvals (poly1305_block r h m)) /\
           poly1305_num (poly1305_limbvals (poly1305_block r h m)) MOD (2 EXP 130 - 5) =
           ((poly1305_num (poly1305_limbvals h) + val m + 2 EXP 128) *
            poly1305_num (poly1305_limbvals r)) MOD (2 EXP 130 - 5)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[exact;bound;carry;diagonal;add;MULT_SYM]);;

let poly1305_machine_block_mod theorem message =
  let raw = SPEC_ALL theorem in
  let layout,body = dest_imp(concl raw) in
  let head,args = strip_comb body in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let s,result = dest_abs post in
  let pc,limbs = dest_conj result in
  let r,h = match strip_comb(rhs limbs) with
    | fn,[r;h;m] when fn = `poly1305_block` && aconv m message -> r,h
    | _ -> failwith "expected the Poly1305 block and supplied message" in
  let checked = SPECL[r;h;message] POLY1305_BLOCK_MOD in
  let valid,math = dest_imp(concl checked) in
  let ring = subst [lhs limbs,rhs limbs] math in
  GEN_ALL(prove(mk_imp(mk_conj(layout,valid),list_mk_comb(head,
    [step;pre;mk_abs(s,mk_conj(pc,ring));frame])),
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ENSURES_POSTCONDITION_TAC post THEN
    BETA_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ACCEPT_TAC(MP checked (ASSUME valid));
      ACCEPT_TAC(MP raw (ASSUME layout))]));;

let CANDIDATE_POLY1305_BLOCK_MOD =
  poly1305_machine_block_mod CANDIDATE_POLY1305_BLOCK `m:int128`;;
