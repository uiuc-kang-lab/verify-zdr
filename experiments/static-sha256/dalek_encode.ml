(* The actual Montgomery ladder calls as_affine. Its last field multiply
   writes five 64-bit limbs at sp+40 and the inlined encoder emits 32 bytes. *)
let candidate_dalek_affine_mc = define_word_list "candidate_dalek_affine_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_DALEK_AFFINE_BIN")));;
let CANDIDATE_DALEK_AFFINE_EXEC = ARM_MK_EXEC_RULE candidate_dalek_affine_mc;;

let dalek_encode_pack = new_definition
 `dalek_encode_pack (a:int64) (b:int64) (c:int64) (d:int64) (e:int64):int256 =
   word_join (word_zx (word_subword e (0,51):51 word):52 word)
     (word_join (word_subword d (0,51):51 word)
       (word_join (word_subword c (0,51):51 word)
         (word_join (word_subword b (0,51):51 word) (word_subword a (0,51):51 word):102 word)
       :153 word):204 word)`;;

let dalek_encode_carry = new_definition
 `dalek_encode_carry (a:int64) b = word_add b (word_ushr a 51)`;;

let dalek_encode_propagate = new_definition
 `dalek_encode_propagate a b c d e =
     let b' = dalek_encode_carry a b in
     let c' = dalek_encode_carry b' c in
     let d' = dalek_encode_carry c' d in
     dalek_encode_pack a b' c' d' (dalek_encode_carry d' e)`;;

let CANDIDATE_DALEK_AFFINE_STORE_BYTES = prove
 (`!pc sp out a b c d e fp lr r21 r20 r19.
     aligned 16 sp /\ nonoverlapping (out,32) (word pc,484) /\ nonoverlapping (out,32) (sp,208)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_dalek_affine_mc /\ read PC s = word(pc+180) /\
            read SP s = sp /\ read X19 s = out /\ read X12 s = a /\ read X11 s = b /\
            read X10 s = c /\ read X9 s = d /\ read X8 s = e /\
            read (memory :> bytes64(word_add sp (word 160))) s = fp /\
            read (memory :> bytes64(word_add sp (word 168))) s = lr /\
            read (memory :> bytes64(word_add sp (word 176))) s = r21 /\
            read (memory :> bytes64(word_add sp (word 192))) s = r20 /\
            read (memory :> bytes64(word_add sp (word 200))) s = r19)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 208) /\
            read X29 s = fp /\ read X30 s = lr /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
            read (memory :> bytes256 out) s = dalek_encode_propagate a b c d e)
       (MAYCHANGE [PC;SP;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X19;X20;X21;X29;X30] ,,
        MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_AFFINE_EXEC (1--76) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[dalek_encode_propagate;dalek_encode_carry;
    dalek_encode_pack;LET_DEF;LET_END_DEF] THEN BITBLAST_TAC);;

let DALEK_ENCODE_PACK_VALUE =
  let dims = map DIMINDEX_CONV [`dimindex(:51)`;`dimindex(:52)`;`dimindex(:102)`;
     `dimindex(:153)`;`dimindex(:204)`;`dimindex(:256)`] in
  prove
   (`!a b c d e. val(dalek_encode_pack a b c d e) =
      dalek_field51_value (val a MOD 2 EXP 51) (val b MOD 2 EXP 51)
        (val c MOD 2 EXP 51) (val d MOD 2 EXP 51) (val e MOD 2 EXP 51)`,
    REPEAT GEN_TAC THEN SIMP_TAC (dims @ [dalek_encode_pack;dalek_field51_value;VAL_WORD_JOIN_SIMPLE;
      VAL_WORD_ZX;VAL_WORD_SUBWORD;ARITH;DIV_1;EXP;LE_REFL]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let dalek_encode_low = new_definition
 `dalek_encode_low a b c d e =
    let b' = b + a DIV 2 EXP 51 in let c' = c + b' DIV 2 EXP 51 in
    let d' = d + c' DIV 2 EXP 51 in let e' = e + d' DIV 2 EXP 51 in
    dalek_field51_value (a MOD 2 EXP 51) (b' MOD 2 EXP 51) (c' MOD 2 EXP 51)
                        (d' MOD 2 EXP 51) (e' MOD 2 EXP 51)`;;

let dalek_encode_high = new_definition
 `dalek_encode_high a b c d e =
    let b' = b + a DIV 2 EXP 51 in let c' = c + b' DIV 2 EXP 51 in
    let d' = d + c' DIV 2 EXP 51 in let e' = e + d' DIV 2 EXP 51 in e' DIV 2 EXP 51`;;

let DALEK_ENCODE_DIVISION = prove
 (`!a b c d e. dalek_field51_value a b c d e =
                 2 EXP 255 * dalek_encode_high a b c d e + dalek_encode_low a b c d e /\
               dalek_encode_low a b c d e < 2 EXP 255`,
  let x = `a:num` and r = `2 EXP 51` in
  let nxt n x = vsubst [mk_var(n,`:num`),`n:num`;x,`x:num`] `n + x DIV 2 EXP 51` in
  let b = nxt "b" x in let c = nxt "c" b in let d = nxt "d" c in
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_encode_high;dalek_encode_low;LET_DEF;LET_END_DEF;dalek_field51_value] THEN
  MAP_EVERY (fun t -> MP_TAC(MATCH_MP(SPECL [t;r] DIVISION) (ARITH_RULE `~(2 EXP 51 = 0)`)))
            [x;b;c;d;nxt "e" d] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let DALEK_ENCODE_LOW = prove
 (`!a b c d e. dalek_encode_low a b c d e = dalek_field51_value a b c d e MOD 2 EXP 255`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `dalek_encode_high a b c d e` THEN
  MP_TAC(SPECL [`a:num`;`b:num`;`c:num`;`d:num`;`e:num`] DALEK_ENCODE_DIVISION) THEN
  SIMP_TAC[MULT_SYM]);;

(* Fold the carry out of limb four using 2^255 = 19 in the field. The
   carry of the folded number plus 19 selects the final subtraction. *)
let DALEK_ENCODE_CORRECTION = prove
 (`!a b c d e. dalek_field51_value a b c d e < 2*(2 EXP 255 - 19)
      ==> let q = dalek_encode_high (a+19) b c d e in
          dalek_encode_low (a+19*q) b c d e = dalek_field51_value a b c d e MOD (2 EXP 255 - 19)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a+19`;`b:num`;`c:num`;`d:num`;`e:num`] DALEK_ENCODE_DIVISION) THEN
  ABBREV_TAC `v = dalek_field51_value a b c d e` THEN
  SUBGOAL_THEN `dalek_field51_value (a+19) b c d e = v+19` SUBST1_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[dalek_field51_value] THEN ARITH_TAC;ALL_TAC] THEN
  ABBREV_TAC `q = dalek_encode_high (a+19) b c d e` THEN STRIP_TAC THEN
  REWRITE_TAC[DALEK_ENCODE_LOW] THEN
  SUBGOAL_THEN `dalek_field51_value (a+19*q) b c d e = v+19*q` SUBST1_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[dalek_field51_value] THEN ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `q = 0` THENL
   [SUBGOAL_THEN `v < 2 EXP 255 /\ v < 2 EXP 255 - 19` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT;MULT_CLAUSES;ADD_CLAUSES]];
    SUBGOAL_THEN `q = 1 /\ 2 EXP 255 - 19 <= v` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `v - (2 EXP 255 - 19)` THEN CONJ_TAC THENL
     [ALL_TAC;CONV_TAC SYM_CONV] THEN MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC]);;

let dalek_encode_mask = new_definition
 `dalek_encode_mask (x:int64) = word_and x (word(2 EXP 51 - 1))`;;
let dalek_encode_select = new_definition
 `dalek_encode_select a b c d e =
    word_ushr (dalek_encode_carry (dalek_encode_carry (dalek_encode_carry
      (dalek_encode_carry (word_add a (word 19)) b) c) d) e) 51`;;
let dalek_encode_word = new_definition
 `dalek_encode_word a b c d e =
    let a' = word_add (dalek_encode_mask a) (word_mul (word_ushr e 51) (word 19)) in
    let b' = dalek_encode_carry a (dalek_encode_mask b) in
    let c' = dalek_encode_carry b (dalek_encode_mask c) in
    let d' = dalek_encode_carry c (dalek_encode_mask d) in
    let e' = dalek_encode_carry d (dalek_encode_mask e) in
    let q = dalek_encode_select a' b' c' d' e' in
    dalek_encode_propagate (word_add a' (word_mul q (word 19))) b' c' d' e'`;;

let DALEK_ENCODE_SHIFT32 = prove
 (`!x:int64. (word_zx (word_zx (word_ushr x 51):int32):int64) = word_ushr x 51`,
  GEN_TAC THEN BITBLAST_TAC);;

let CANDIDATE_DALEK_AFFINE_ENCODE_MACHINE = prove
 (`!pc sp out a b c d e fp lr r21 r20 r19.
     aligned 16 sp /\ nonoverlapping (out,32) (word pc,484) /\ nonoverlapping (out,32) (sp,208)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_dalek_affine_mc /\ read PC s = word(pc+92) /\
            read SP s = sp /\ read X19 s = out /\
            read (memory :> bytes64(word_add sp (word 40))) s = a /\
            read (memory :> bytes64(word_add sp (word 48))) s = b /\
            read (memory :> bytes64(word_add sp (word 56))) s = c /\
            read (memory :> bytes64(word_add sp (word 64))) s = d /\
            read (memory :> bytes64(word_add sp (word 72))) s = e /\
            read (memory :> bytes64(word_add sp (word 160))) s = fp /\
            read (memory :> bytes64(word_add sp (word 168))) s = lr /\
            read (memory :> bytes64(word_add sp (word 176))) s = r21 /\
            read (memory :> bytes64(word_add sp (word 192))) s = r20 /\
            read (memory :> bytes64(word_add sp (word 200))) s = r19)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 208) /\
            read X29 s = fp /\ read X30 s = lr /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
            read (memory :> bytes256 out) s = dalek_encode_word a b c d e)
       (MAYCHANGE [PC;SP;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X19;X20;X21;X29;X30] ,,
        MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  let fields = snd(strip_comb (rhs(concl(REWRITE_CONV[dalek_encode_word;LET_DEF;LET_END_DEF]
                       `dalek_encode_word a b c d e`)))) in
  let suffix = INST(zip fields (map (fun n -> mk_var(n,`:int64`)) ["a";"b";"c";"d";"e"]))
                    (SPEC_ALL CANDIDATE_DALEK_AFFINE_STORE_BYTES) in
  let args = snd(strip_comb(snd(dest_imp(concl suffix)))) in
  let s,body = dest_abs(el 1 args) in
  let mid = mk_abs(s,snd(dest_conj(snd(dest_conj body)))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_SEQUENCE_TAC `pc+180` mid THEN CONJ_TAC THENL
   [ARM_SIM_TAC CANDIDATE_DALEK_AFFINE_EXEC (1--22) THEN
    REWRITE_TAC[dalek_encode_carry;dalek_encode_mask;dalek_encode_select;WORD_ADD;WORD_MUL;
      WORD_VAL;GSYM word_zx;WORD_ZX_TRIVIAL;DALEK_ENCODE_SHIFT32;ARITH_RULE `2 EXP 51 - 1 = 2251799813685247`] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN BITBLAST_TAC;
    REWRITE_TAC[dalek_encode_word;LET_DEF;LET_END_DEF] THEN MATCH_MP_TAC suffix THEN ASM_REWRITE_TAC[]]);;

let DALEK_ENCODE_DIV51_BOUND = prove
 (`!x. x < 2 EXP 64 ==> x DIV 2 EXP 51 < 8192`,
  GEN_TAC THEN MP_TAC (MATCH_MP(SPECL [`x:num`;`2 EXP 51`] DIVISION) (ARITH_RULE `~(2 EXP 51 = 0)`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let DALEK_ENCODE_CARRY_BOUND = prove
 (`!x y. x < 2 EXP 64 /\ y < 2 EXP 52 ==> y + x DIV 2 EXP 51 < 2 EXP 64`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `x DIV 2 EXP 51 < 8192` ASSUME_TAC THENL
   [REWRITE_TAC[RDIV_LT_EQ;ARITH] THEN ASM_ARITH_TAC;ASM_ARITH_TAC]);;

let DALEK_ENCODE_CARRY_WORD = prove
 (`!a b. a < 2 EXP 64 ==> dalek_encode_carry (word a) (word b) = word(b + a DIV 2 EXP 51)`,
  SIMP_TAC[dalek_encode_carry;word_ushr;VAL_WORD;DIMINDEX_64;MOD_LT;GSYM WORD_ADD]);;

let DALEK_ENCODE_FOLDED_WORDS = prove
 (`!a b c d e. a < 2 EXP 52 /\ b < 2 EXP 52 /\ c < 2 EXP 52 /\ d < 2 EXP 52 /\ e < 2 EXP 52 /\
      dalek_field51_value a b c d e < 2*(2 EXP 255 - 19)
      ==> val(dalek_encode_propagate
            (word_add (word a) (word_mul (dalek_encode_select (word a) (word b) (word c) (word d) (word e))
                                         (word 19))) (word b) (word c) (word d) (word e)) =
          dalek_field51_value a b c d e MOD (2 EXP 255 - 19)`,
  let bounds first =
    let rec loop x = function
      | [] -> ALL_TAC
      | y::ys ->
        let plus = vsubst [x,`x:num`;y,`y:num`] `y + x DIV 2 EXP 51` in
        let bound n k = mk_binop `(<):num->num->bool` n k in
        ASSUME_TAC (MATCH_MP (SPECL [x;y] DALEK_ENCODE_CARRY_BOUND)
                    (CONJ (ASSUME(bound x `2 EXP 64`)) (ASSUME(bound y `2 EXP 52`)))) THEN
        loop plus ys in
    loop first [`b:num`;`c:num`;`d:num`;`e:num`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a+19 < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `dalek_encode_high (a+19) b c d e < 8192` ASSUME_TAC THENL
   [REWRITE_TAC[dalek_encode_high;LET_DEF;LET_END_DEF] THEN
    MATCH_MP_TAC DALEK_ENCODE_DIV51_BOUND THEN
    REPEAT(MATCH_MP_TAC DALEK_ENCODE_CARRY_BOUND THEN CONJ_TAC THENL [ALL_TAC;FIRST_ASSUM ACCEPT_TAC]) THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `a + dalek_encode_high (a+19) b c d e * 19 < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  bounds `a+19` THEN bounds `a + dalek_encode_high (a+19) b c d e * 19` THEN
  SUBGOAL_THEN `dalek_encode_select (word a) (word b) (word c) (word d) (word e) =
                word(dalek_encode_high (a+19) b c d e)` SUBST1_TAC THENL
   [REWRITE_TAC[dalek_encode_select;GSYM WORD_ADD;dalek_encode_high;LET_DEF;LET_END_DEF] THEN
    ASM_SIMP_TAC[DALEK_ENCODE_CARRY_WORD;DALEK_ENCODE_CARRY_BOUND;word_ushr;VAL_WORD;DIMINDEX_64;MOD_LT];
    REWRITE_TAC[GSYM WORD_MUL;GSYM WORD_ADD;dalek_encode_propagate;LET_DEF;LET_END_DEF] THEN
    MP_TAC(SPECL [`a:num`;`b:num`;`c:num`;`d:num`;`e:num`] DALEK_ENCODE_CORRECTION) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[dalek_encode_low;LET_DEF;LET_END_DEF;ARITH_RULE `19*n=n*19`] THEN
    ASM_SIMP_TAC[DALEK_ENCODE_CARRY_WORD;DALEK_ENCODE_CARRY_BOUND;DALEK_ENCODE_PACK_VALUE;
                 VAL_WORD;DIMINDEX_64;MOD_LT]]);;

let DALEK_ENCODE_FOLD = prove
 (`!(a:int64) (b:int64) (c:int64) (d:int64) (e:int64).
    let u = val a MOD 2 EXP 51 + val e DIV 2 EXP 51 * 19 in
    let v = val b MOD 2 EXP 51 + val a DIV 2 EXP 51 in
    let w = val c MOD 2 EXP 51 + val b DIV 2 EXP 51 in
    let y = val d MOD 2 EXP 51 + val c DIV 2 EXP 51 in
    let z = val e MOD 2 EXP 51 + val d DIV 2 EXP 51 in
    u < 2 EXP 52 /\ v < 2 EXP 52 /\ w < 2 EXP 52 /\ y < 2 EXP 52 /\ z < 2 EXP 52 /\
    dalek_field51_value u v w y z < 2*(2 EXP 255 - 19) /\
    dalek_field51_value (val a) (val b) (val c) (val d) (val e) =
      dalek_field51_value u v w y z + (val e DIV 2 EXP 51)*(2 EXP 255 - 19)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;dalek_field51_value] THEN
  MAP_EVERY (fun n ->
    let x = mk_var(n,`:int64`) in
    MP_TAC(ISPEC x VAL_BOUND_64) THEN MP_TAC (MATCH_MP(SPECL [mk_comb(`val:int64->num`,x);`2 EXP 51`] DIVISION)
        (ARITH_RULE `~(2 EXP 51 = 0)`))) ["a";"b";"c";"d";"e"] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let DALEK_ENCODE_WORD_VALUE = prove
 (`!a b c d e. val(dalek_encode_word a b c d e) =
      dalek_field51_value (val a) (val b) (val c) (val d) (val e) MOD (2 EXP 255 - 19)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC_ALL DALEK_ENCODE_FOLD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  let carry = prove(`!x y. dalek_encode_carry x (dalek_encode_mask y) =
       word(val y MOD 2 EXP 51 + val x DIV 2 EXP 51)`,
    REWRITE_TAC[dalek_encode_carry;dalek_encode_mask;WORD_AND_MASK_WORD;word_ushr;GSYM WORD_ADD]) in
  ASM_SIMP_TAC[dalek_encode_word;LET_DEF;LET_END_DEF;carry;dalek_encode_mask;WORD_AND_MASK_WORD;
    word_ushr;GSYM WORD_MUL;GSYM WORD_ADD;DALEK_ENCODE_FOLDED_WORDS;MOD_MULT_ADD]);;

let DALEK_ENCODE_MEMORY = prove
 (`!out s a b c d e.
     (read (memory :> bytes256 out) s = dalek_encode_word a b c d e <=>
      read (memory :> bytes(out,32)) s =
        dalek_field51_value (val a) (val b) (val c) (val d) (val e) MOD (2 EXP 255 - 19))`,
  let memory_value = prove
    (`!out s. val(read (memory :> bytes256 out) (s:armstate)) = read (memory :> bytes(out,32)) s`,
     REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN
     CONV_TAC NUM_REDUCE_CONV) in
  REWRITE_TAC[GSYM VAL_EQ;memory_value;DALEK_ENCODE_WORD_VALUE]);;

let CANDIDATE_DALEK_AFFINE_ENCODE =
  REWRITE_RULE[DALEK_ENCODE_MEMORY] CANDIDATE_DALEK_AFFINE_ENCODE_MACHINE;;
