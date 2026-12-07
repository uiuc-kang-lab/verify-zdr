(* Linked compute_block with the full-block marker selected by the AEAD caller. *)
let candidate_poly_block_mc = define_word_list "candidate_poly_block_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_POLY_BLOCK_BIN")));;
let CANDIDATE_POLY_BLOCK_EXEC = ARM_MK_EXEC_RULE candidate_poly_block_mc;;
(* The five diagonals of the product in radix 2^26. A coefficient past
   limb four wraps with factor five because 2^130 = 5 modulo 2^130-5. *)
let poly1305_five = new_definition
 `poly1305_five (x:int32) = word_add x (word_shl x 2)`;;
let poly1305_product = new_definition
 `poly1305_product (x:int32) (y:int32) = word_mul (word_zx x:int64) (word_zx y)`;;
let poly1305_lo26 = new_definition
 `poly1305_lo26 (x:int64) = word_and (word_zx x:int32) (word 0x3ffffff)`;;
let poly1305_carry = new_definition
 `poly1305_carry (x:int64) = word_zx(word_ushr x 26):int32`;;
let poly1305_block = new_definition
 `poly1305_block (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) (m:int128) =
    let a0 = word_add h0 (word_subword m (0,26))
    and a1 = word_add h1 (word_subword m (26,26))
    and a2 = word_add h2 (word_subword m (52,26))
    and a3 = word_add h3 (word_subword m (78,26))
    and a4 = word_add (word_add h4 (word 0x1000000)) (word_subword m (104,24)) in
    let s1 = poly1305_five r1 and s2 = poly1305_five r2
    and s3 = poly1305_five r3 and s4 = poly1305_five r4 in
    let d0 = word_add (poly1305_product a0 r0) (word_add (poly1305_product a1 s4)
      (word_add (poly1305_product a2 s3) (word_add (poly1305_product a3 s2) (poly1305_product a4 s1))))
    and d1 = word_add (poly1305_product a0 r1) (word_add (poly1305_product a1 r0)
      (word_add (poly1305_product a2 s4) (word_add (poly1305_product a3 s3) (poly1305_product a4 s2))))
    and d2 = word_add (poly1305_product a0 r2) (word_add (poly1305_product a1 r1)
      (word_add (poly1305_product a2 r0) (word_add (poly1305_product a3 s4) (poly1305_product a4 s3))))
    and d3 = word_add (poly1305_product a0 r3) (word_add (poly1305_product a1 r2)
      (word_add (poly1305_product a2 r1) (word_add (poly1305_product a3 r0) (poly1305_product a4 s4))))
    and d4 = word_add (poly1305_product a0 r4) (word_add (poly1305_product a1 r3)
      (word_add (poly1305_product a2 r2) (word_add (poly1305_product a3 r1) (poly1305_product a4 r0)))) in
    let t1 = word_add d1 (word_zx (poly1305_carry d0)) in
    let t2 = word_add d2 (word_zx (poly1305_carry t1)) in
    let t3 = word_add d3 (word_zx (poly1305_carry t2)) in
    let t4 = word_add d4 (word_zx (poly1305_carry t3)) in
    let t0 = word_add (poly1305_lo26 d0) (poly1305_five (poly1305_carry t4)) in
    (word_and t0 (word 0x3ffffff),word_add (poly1305_lo26 t1) (word_ushr t0 26),
     poly1305_lo26 t2,poly1305_lo26 t3,poly1305_lo26 t4)`;;

let poly1305_block_inputs = end_itlist CONJ (map WORD_BLAST
 [`word_and (word_subword (m:int128) (0,32)) (word 0x3ffffff):int32 = word_subword m (0,26)`;
  `word_subword (word_subword (m:int128) (24,32):int32) (2,26):int32 = word_subword m (26,26)`;
  `word_subword (word_subword (m:int128) (48,32):int32) (4,26):int32 = word_subword m (52,26)`;
  `word_ushr (word_subword (m:int128) (72,32):int32) 6 = word_subword m (78,26)`;
  `word_ushr (word_subword (m:int128) (96,32):int32) 8 = word_subword m (104,24)`]);;
let CANDIDATE_POLY1305_BLOCK = prove
 (`!pc obj data lr (m:int128) r0 r1 r2 r3 r4 h0 h1 h2 h3 h4.
    nonoverlapping (word pc,292) (word_add obj (word 36),20)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_poly_block_mc /\ read PC s = word pc /\
          read X0 s = obj /\ read X1 s = data /\ read X2 s = word 0 /\ read X30 s = lr /\
          read (memory :> bytes(data,16)) s = val m /\
          read (memory :> bytes32(word_add obj (word 16))) s = r0 /\
          read (memory :> bytes32(word_add obj (word 20))) s = r1 /\
          read (memory :> bytes32(word_add obj (word 24))) s = r2 /\
          read (memory :> bytes32(word_add obj (word 28))) s = r3 /\
          read (memory :> bytes32(word_add obj (word 32))) s = r4 /\
          read (memory :> bytes32(word_add obj (word 36))) s = h0 /\
          read (memory :> bytes32(word_add obj (word 40))) s = h1 /\
          read (memory :> bytes32(word_add obj (word 44))) s = h2 /\
          read (memory :> bytes32(word_add obj (word 48))) s = h3 /\
          read (memory :> bytes32(word_add obj (word 52))) s = h4)
     (\s. read PC s = lr /\ (read (memory :> bytes32(word_add obj (word 36))) s,read (memory :> bytes32(word_add obj (word 40))) s,read (memory :> bytes32(word_add obj (word 44))) s,read (memory :> bytes32(word_add obj (word 48))) s,read (memory :> bytes32(word_add obj (word 52))) s) = poly1305_block (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) m)
     (MAYCHANGE [PC;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add obj (word 36),20)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun i -> MP_TAC(SPECL [`data:int64`;`m:int128`;mk_small_numeral i;`s0:armstate`] POLY1305_LOAD32) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC) [0;3;6;9;12] THEN
  ARM_STEPS_TAC CANDIDATE_POLY_BLOCK_EXEC (1--73) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[]
  THEN REWRITE_TAC[poly1305_block;poly1305_lo26;poly1305_carry;poly1305_product;poly1305_five;
                   LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  ASM_SIMP_TAC[WORD_ZX_TRIVIAL;WORD_ZX_ZX;DIMINDEX_32;DIMINDEX_64;ARITH;WORD_ADD;WORD_MUL;WORD_VAL;GSYM word_zx;
               ADD_CLAUSES;WORD_ADD_0;WORD_ZX_0;poly1305_block_inputs] THEN
  CONV_TAC (DEPTH_CONV (CHANGED_CONV (PURE_REWRITE_CONV[WORD_ADD_AC;WORD_MUL_SYM]))) THEN REWRITE_TAC[]);;
