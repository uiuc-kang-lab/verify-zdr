(* The caller has separate length-delimited full-block and tail snapshots.
   This rule recovers both from one original memory value, including when
   the full-block prefix or the remainder is empty. *)
let AEAD_POLY_SEGMENT_SPLIT = prove
 (`!src k m value s. read (memory :> bytes(src,k+m)) s = value ==>
       read (memory :> bytes(src,k)) s = value MOD 2 EXP (8*k) /\
       read (memory :> bytes(word_add src (word k),m)) s = value DIV 2 EXP (8*k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_MOD;READ_BYTES_DIV;
     ARITH_RULE `MIN(k+m) k=k`;ARITH_RULE `(k+m)-k=m`]);;

let aead_poly_padded_words = new_definition
 `aead_poly_padded_words len value =
    APPEND (aead_poly_words (len DIV 16) value)
       (if len MOD 16=0 then [] else [word(value DIV 2 EXP (128*(len DIV 16))):int128])`;;

let AEAD_POLY_WORDS_LOW = prove
 (`!n value. aead_poly_words n (value MOD 2 EXP (128*n))=aead_poly_words n value`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[aead_poly_words;CONS_11] THEN X_GEN_TAC `v:num` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [GSYM VAL_EQ] THEN REWRITE_TAC[VAL_WORD;DIMINDEX_128] THEN
    REWRITE_TAC[MOD_MOD_EXP_MIN;ARITH_RULE `MIN (128*SUC n) 128=128`];
    REWRITE_TAC[ARITH_RULE `128*SUC n=128+128*n`;EXP_ADD;GSYM DIV_MOD] THEN FIRST_X_ASSUM MATCH_ACCEPT_TAC]);;

let AEAD_POLY_BLOCKS_APPEND = prove
 (`!first last key state. poly1305_blocks key (APPEND first last) state =
        poly1305_blocks key last (poly1305_blocks key first state)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;poly1305_blocks]);;

let AEAD_POLY_PADDED_VALUE = prove
 (`!len value key state.
     (if len MOD 16=0 then aead_poly_chunks (len DIV 16) (value MOD 2 EXP (128*(len DIV 16))) key state
      else poly1305_block key (aead_poly_chunks (len DIV 16) (value MOD 2 EXP (128*(len DIV 16))) key state)
                                   (word(value DIV 2 EXP (128*(len DIV 16))))) =
     poly1305_blocks key (aead_poly_padded_words len value) state`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aead_poly_padded_words;AEAD_POLY_BLOCKS_APPEND;AEAD_POLY_CHUNKS_BLOCKS;
                                  AEAD_POLY_WORDS_LOW] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[poly1305_blocks]);;
let AEAD_POLY_WORDS_LENGTH = prove
 (`!n value. LENGTH(aead_poly_words n value) = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[aead_poly_words;LENGTH]);;

let AEAD_POLY_WORDS_EL = prove
 (`!n j value. j<n ==> EL j (aead_poly_words n value) = word(value DIV 2 EXP (128*j))`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[LT_SUC;EL;HD;TL;aead_poly_words;MULT_CLAUSES;EXP;DIV_1;DIV_DIV;
               ARITH_RULE `128*SUC j=128+128*j`;EXP_ADD]);;

(* Each reference limb reads at most 16 little-endian bytes from the
   original region. Truncating the final read zero-fills its upper bytes. *)
let AEAD_POLY_PADDED_WORD_BYTES = prove
 (`!len value data s j. read (memory :> bytes(data,len)) s=value /\
       j<LENGTH(aead_poly_padded_words len value) ==>
       val(EL j (aead_poly_padded_words len value)) =
       read (memory :> bytes(word_add data (word(16*j)),MIN (len-16*j) 16)) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) MP_TAC) THEN
  REWRITE_TAC[aead_poly_padded_words;LENGTH_APPEND;EL_APPEND;AEAD_POLY_WORDS_LENGTH] THEN
  ASM_CASES_TAC `j<len DIV 16` THEN ASM_REWRITE_TAC[] THENL
  [REWRITE_TAC[MATCH_MP (SPECL [`len DIV 16`;`j:num`;`read (memory :> bytes(data,len)) (s:armstate)`]
                         AEAD_POLY_WORDS_EL) (ASSUME `j<len DIV 16`)] THEN DISCH_THEN(K ALL_TAC);
   COND_CASES_TAC THEN REWRITE_TAC[LENGTH;ADD_CLAUSES] THENL [ASM_ARITH_TAC;ALL_TAC] THEN
   DISCH_TAC THEN SUBGOAL_THEN `j=len DIV 16` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
   REWRITE_TAC[SUB_REFL;EL;HD]] THEN
  REWRITE_TAC[VAL_WORD;DIMINDEX_128;READ_COMPONENT_COMPOSE;
     GSYM(ARITH_RULE `8*(16*j)=128*j`);READ_BYTES_DIV;
     REWRITE_RULE[ARITH_RULE `8*16=128`] (ISPECL [`x:int64`;`k:num`;`16`;`m:int64->byte`] READ_BYTES_MOD)]);;
