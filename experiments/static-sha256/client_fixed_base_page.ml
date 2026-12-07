(* The selected client uses ADRP plus ADD to reach the 160-byte basepoint. *)
let CLIENT_FIXED_BASE_PAGE_TAC loc =
    let rawtable = ASSUME `table:int64=word(pc+18446744073707380916)` in
    let literal=MATCH_MP (prove(`pc=0x517edc /\ table:int64=word(pc+18446744073707380916) ==>
      word_add (word_and (word (pc+16)) (word 18446744073709547520)) (word 18446744073707384720):int64 = table`,
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)))) (CONJ loc rawtable) in
    RULE_ASSUM_TAC(REWRITE_RULE[literal;GSYM rawtable]);;
