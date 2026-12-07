(* For a radix-2^26 accumulator below 2^130, reduction modulo 2^130-5
   subtracts the modulus at most once. The final tag adds the 128-bit pad. *)
let candidate_poly_final_mc = define_word_list "candidate_poly_final_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_POLY_FINAL_BIN")));;
let CANDIDATE_POLY_FINAL_EXEC = ARM_MK_EXEC_RULE candidate_poly_final_mc;;

let poly1305_canonical = new_definition
 `poly1305_canonical (h:130 word) =
    if word_ule (word(2 EXP 130 - 5)) h then word_add h (word 5) else h`;;

let poly1305_tag = new_definition
 `poly1305_tag h (pad:int128) = word_add (word_zx (poly1305_canonical h)) pad`;;

let poly1305_finish_words = new_definition
 `poly1305_finish_words ((h0:int32),h1,h2,h3,h4) =
   let mask = word 0x3ffffff:int32 in
   let q2 = word_add h2 (word_ushr h1 26) in
   let q3 = word_add h3 (word_ushr q2 26) in
   let q4 = word_add h4 (word_ushr q3 26) in
   let k = word_ushr q4 26 in
   let q0 = word_add (word_add k (word_shl k 2)) h0 in
   let a0 = word_and q0 mask and a1 = word_add (word_and h1 mask) (word_ushr q0 26)
   and a2 = word_and q2 mask and a3 = word_and q3 mask and a4 = word_and q4 mask in
   let z0 = word_add a0 (word 5) in
   let z1 = word_add a1 (word_ushr z0 26) in
   let z2 = word_add a2 (word_ushr z1 26) in
   let z3 = word_add a3 (word_ushr z2 26) in
   let z4 = word_add a4 (word_ushr z3 26) in
   let top = word_add z4 (word 0xfc000000) in
   let keep = word_ishr top 31 and take = word_sub (word_ushr top 31) (word 1) in
   let low = word_and take mask in
   let pick = \x y. word_or (word_and keep x) (word_and low y) in
   let b0 = pick a0 z0 and b1 = pick a1 z1 and b2 = pick a2 z2 and b3 = pick a3 z3
   and b4 = word_or (word_and keep q4) (word_and take z4) in
   (word_or b0 (word_shl b1 26), word_or (word_ushr b1 6) (word_shl b2 20),
    word_or (word_ushr b2 12) (word_shl b3 14),word_or (word_ushr b3 18) (word_shl b4 8))`;;
let CANDIDATE_POLY1305_FINAL_WORDS = prove
 (`!pc obj out lr h0 h1 h2 h3 h4.
    nonoverlapping (word pc,292) (obj,56) /\ nonoverlapping (word pc,292) (out,16) /\
    nonoverlapping (obj,56) (out,16)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_poly_final_mc /\ read PC s = word pc /\
          read X0 s = obj /\ read X8 s = out /\ read X30 s = lr /\

          read (memory :> bytes32(word_add obj (word 36))) s = h0 /\
          read (memory :> bytes32(word_add obj (word 40))) s = h1 /\
          read (memory :> bytes32(word_add obj (word 44))) s = h2 /\
          read (memory :> bytes32(word_add obj (word 48))) s = h3 /\
          read (memory :> bytes32(word_add obj (word 52))) s = h4)
     (\s. read PC s = word(pc+196) /\
          (word_zx(read X10 s):int32,word_zx(read X11 s):int32,word_zx(read X12 s):int32,
           word_or (word_zx(read X14 s):int32) (word_shl (word_zx(read X9 s):int32) 8)) =
            poly1305_finish_words (h0,h1,h2,h3,h4))
     (MAYCHANGE [PC;X1;X2;X3;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
      MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ARM_SIM_TAC CANDIDATE_POLY_FINAL_EXEC (1--49) THEN
  REWRITE_TAC[poly1305_finish_words;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  SIMP_TAC[WORD_ZX_ZX;WORD_ZX_TRIVIAL;DIMINDEX_32;DIMINDEX_64;ARITH] THEN
  CONV_TAC (DEPTH_CONV (CHANGED_CONV (PURE_REWRITE_CONV[WORD_AND_SYM;WORD_OR_SYM;WORD_ADD_AC]))) THEN
  REWRITE_TAC[]);;


let poly1305_pack = new_definition
 `poly1305_pack ((a:int32),(b:int32),(c:int32),(d:int32)) = word_join (word_join d c:int64) (word_join b a:int64):int128`;;

let poly1305_pad_add = new_definition
 `poly1305_pad_add ((a:int32),(b:int32),(c:int32),(d:int32)) ((p:int32),(q:int32),(r:int32),(t:int32)) =
    let x = word_add a p in
    let y = word_add (word_add (word_zx b:int64) (word_zx q))
                     (word(bitval(~(val a + val p = val(word_add a p))))) in
    let z = word_add (word_add (word_zx c:int64) (word_zx r)) (word_ushr y 32) in
    let v = word_add (word_zx(word_add d t):int64) (word_ushr z 32) in
    poly1305_pack(x,word_zx y,word_zx z,word_zx v)`;;

let poly1305_add_carry = prove
 (`!a b:int32. (val a + val b = val (word_add a b)) <=> val a + val b < 4294967296`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
  REWRITE_TAC[VAL_WORD_ADD;DIMINDEX_32;MOD_EQ_SELF;EXP_EQ_0;ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_POLY1305_FINAL_STORE = prove
 (`!pc obj out lr (a:int32) (b:int32) (c:int32) (hi:int32) (lo:int32) (p:int32) (q:int32) (r:int32) (t:int32).
    nonoverlapping (word pc,292) (obj,56) /\ nonoverlapping (word pc,292) (out,16) /\
    nonoverlapping (obj,56) (out,16)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_poly_final_mc /\ read PC s = word(pc+196) /\
          read X0 s = obj /\ read X8 s = out /\ read X30 s = lr /\
          read X10 s = word_zx a /\ read X11 s = word_zx b /\ read X12 s = word_zx c /\
          read X9 s = word_zx hi /\ read X14 s = word_zx lo /\
          read X18 s = word_zx p /\ read X3 s = word_zx q /\
          read X13 s = word_zx r /\ read X15 s = word_zx t)
     (\s. read PC s = lr /\
          read (memory :> bytes128 out) s = poly1305_pad_add (a,b,c,word_or lo (word_shl hi 8)) (p,q,r,t) /\
          (!i. i<14 ==> read (memory :> bytes32(word_add obj (word(4*i)))) s = word 0))
     (MAYCHANGE [PC;X9;X10;X11;X12] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(obj,56);memory :> bytes(out,16)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0;SOME_FLAGS] THEN ARM_SIM_TAC CANDIDATE_POLY_FINAL_EXEC (1--24) THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
              GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;poly1305_pack;poly1305_pad_add;LET_DEF;LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[WORD_ZX_TRIVIAL;WORD_ZX_ZX;DIMINDEX_32;DIMINDEX_64;ARITH;poly1305_add_carry;WORD_ADD_ASSOC] THEN REFL_TAC);;

let CANDIDATE_POLY1305_FINAL = prove
 (`!pc obj out lr h0 h1 h2 h3 h4 p q r t.
    nonoverlapping (word pc,292) (obj,56) /\ nonoverlapping (word pc,292) (out,16) /\
    nonoverlapping (obj,56) (out,16)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_poly_final_mc /\ read PC s = word pc /\
          read X0 s = obj /\ read X8 s = out /\ read X30 s = lr /\
          read (memory :> bytes32 obj) s = p /\ read (memory :> bytes32(word_add obj (word 4))) s = q /\
          read (memory :> bytes32(word_add obj (word 8))) s = r /\ read (memory :> bytes32(word_add obj (word 12))) s = t /\

          read (memory :> bytes32(word_add obj (word 36))) s = h0 /\
          read (memory :> bytes32(word_add obj (word 40))) s = h1 /\
          read (memory :> bytes32(word_add obj (word 44))) s = h2 /\
          read (memory :> bytes32(word_add obj (word 48))) s = h3 /\
          read (memory :> bytes32(word_add obj (word 52))) s = h4)
     (\s. read PC s = lr /\
          read (memory :> bytes128 out) s =
            poly1305_pad_add (poly1305_finish_words (h0,h1,h2,h3,h4)) (p,q,r,t) /\
          (!i. i<14 ==> read (memory :> bytes32(word_add obj (word(4*i)))) s = word 0))
     (MAYCHANGE [PC;X1;X2;X3;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(obj,56);memory :> bytes(out,16)] ,,
      MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[SOME_FLAGS;WORD_ADD_0] THEN
  ARM_SIM_TAC CANDIDATE_POLY_FINAL_EXEC (1--73) THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
              GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;poly1305_pack;poly1305_pad_add;poly1305_finish_words;
              LET_DEF;LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  let prune = REWRITE_CONV [WORD_ADD;WORD_VAL;GSYM word_zx;WORD_ZX_TRIVIAL;WORD_ADD_AC;WORD_AND_SYM;WORD_OR_SYM;
                            prove(`!x:int32. word_zx(word_zx x:int64):int32 = x`,
                                  SIMP_TAC[WORD_ZX_ZX;DIMINDEX_32;DIMINDEX_64;ARITH])] in
  CONV_TAC (DEPTH_CONV (CACHE_CONV (CHANGED_CONV prune))) THEN REWRITE_TAC[]);;

let POLY1305_CANONICAL_MOD = prove
 (`!h:130 word. val(poly1305_canonical h) = val h MOD (2 EXP 130 - 5)`,
  GEN_TAC THEN
  MP_TAC(ISPEC `h:130 word` VAL_BOUND) THEN
  MP_TAC(SPECL [`val(h:130 word)`;`2 EXP 130 - 5`] MOD_CASES) THEN
  MP_TAC(SPECL [`val(h:130 word) + 5`;`2 EXP 130`] MOD_CASES) THEN
  REWRITE_TAC[poly1305_canonical;word_ule;relational2;VAL_WORD] THEN
  CONV_TAC (DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD_ADD;VAL_WORD]) THEN
  CONV_TAC (DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let POLY1305_TAG_MOD = prove
 (`!h pad. val(poly1305_tag h pad) = (val h MOD (2 EXP 130 - 5) + val pad) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly1305_tag;VAL_WORD_ADD;VAL_WORD_ZX_GEN;POLY1305_CANONICAL_MOD;
                                  DIMINDEX_128] THEN
  MP_TAC(SPECL [`val(h:130 word) MOD (2 EXP 130 - 5)`;`val(pad:int128)`;`2 EXP 128`] MOD_ADD_MOD) THEN
  SIMP_TAC[MOD_LT;REWRITE_RULE[DIMINDEX_128] (ISPEC `pad:int128` VAL_BOUND)]);;

let POLY1305_PAD_ADD = prove
 (`!x y. poly1305_pad_add x y = word_add (poly1305_pack x) (poly1305_pack y)`,
  let carry = prove
   (`!(a:int32) (b:int32). ~(val a + val b < 4294967296) <=> bit 32 (word_add (word_zx a:int64) (word_zx b))`,
    REPEAT GEN_TAC THEN MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN
    SIMP_TAC[BIT_VAL_MOD;VAL_WORD_ADD;VAL_WORD_ZX_GEN;DIMINDEX_32;DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MOD_LT;NOT_LT;ARITH_RULE `a<2 EXP 32 /\ b<2 EXP 32 ==> a+b<2 EXP 33` |> CONV_RULE NUM_REDUCE_CONV;
      ARITH_RULE `a<2 EXP 32 /\ b<2 EXP 32 ==> a+b<2 EXP 64` |> CONV_RULE NUM_REDUCE_CONV;
      ARITH_RULE `a<2 EXP 32 ==> a<2 EXP 64` |> CONV_RULE NUM_REDUCE_CONV]) in
  REWRITE_TAC[FORALL_PAIR_THM;poly1305_add_carry;poly1305_pad_add;poly1305_pack;LET_DEF;LET_END_DEF;carry] THEN
  REPEAT GEN_TAC THEN BITBLAST_TAC);;
