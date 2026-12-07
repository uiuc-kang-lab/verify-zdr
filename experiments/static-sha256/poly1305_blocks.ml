let poly1305_blocks = new_recursive_definition list_RECURSION
 `(poly1305_blocks r [] h = h) /\
  (poly1305_blocks r (CONS m blocks) h = poly1305_blocks r blocks (poly1305_block r h m))`;;

let poly1305_reference = new_recursive_definition list_RECURSION
 `(poly1305_reference r [] h = h) /\
  (poly1305_reference r (CONS (m:int128) blocks) h = poly1305_reference r blocks
      (((h + val m + 2 EXP 128) * r) MOD (2 EXP 130 - 5)))`;;

let POLY1305_BLOCKS_MOD = prove
 (`!r blocks h. poly1305_r_bound(poly1305_limbvals r) /\ poly1305_h_bound(poly1305_limbvals h)
    ==> poly1305_h_bound(poly1305_limbvals(poly1305_blocks r blocks h)) /\
        poly1305_num(poly1305_limbvals(poly1305_blocks r blocks h)) MOD (2 EXP 130 - 5) =
          poly1305_reference (poly1305_num(poly1305_limbvals r)) blocks
                             (poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5))`,
  let previous = prove(`!x y r p. ((x MOD p + y)*r) MOD p = ((x+y)*r) MOD p`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC
     (NUMBER_RULE `(a == b) (mod p) ==> ((a+y)*r == (b+y)*r) (mod p)`) THEN REWRITE_TAC[CONG_LMOD;CONG_REFL]) in
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[poly1305_blocks;poly1305_reference] THEN
  X_GEN_TAC `acc:int32#int32#int32#int32#int32` THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:int32#int32#int32#int32#int32`;`acc:int32#int32#int32#int32#int32`;`h:int128`]
               POLY1305_BLOCK_MOD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[poly1305_blocks;poly1305_reference;GSYM ADD_ASSOC;previous]);;
