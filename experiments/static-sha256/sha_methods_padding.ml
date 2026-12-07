(* Finite arithmetic of the two bit operations in the linked result padding.
 * These inequalities describe precisely when an additional block is needed. *)
let SHA_PADDING_CURSOR_ARITH = prove
 (`!p. p < 64 ==>
      (word_xor (word p) (word 63):int64) = word(63-p) /\
      (7 < val(word_xor (word p) (word 56):int64) <=> p < 56)`,
  GEN_TAC THEN DISCH_TAC THEN
  let next = ARITH_RULE `p < k + 1 ==> p = k \/ p < k` in
  let rec cases k =
    if k = 0 then ASM_ARITH_TAC else
    let th = CONV_RULE NUM_REDUCE_CONV (INST [mk_small_numeral(k-1),`k:num`] next) in
    FIRST_ASSUM (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC o MATCH_MP th) THENL
      [CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV; cases(k-1)] in
  cases 64);;

let SHA_RESULT_EXEC = ARM_MK_EXEC_RULE sha_result_mc;;

(* The byte at object offset 40+p receives the padding marker. A full final
 * byte selects the extra-block path without calling memset with length zero. *)
let SHA_RESULT_PAD_START = prove
 (`!pc sp obj out p fp lr r23 r22 r21 r20 r19.
    aligned 16 sp /\ p < 64 /\ val obj + 105 < 2 EXP 64 /\
    nonoverlapping (sp,256) (word pc,492) /\ nonoverlapping (sp,256) (obj,105) /\
    nonoverlapping (obj,105) (word pc,492)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word pc /\
          read SP s = word_add sp (word 256) /\ C_ARGUMENTS [obj;out;word 32] s /\
          read (memory :> bytes8(word_add obj (word 104))) s = word p /\
          read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\ read X22 s = r22 /\
          read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19)
     (\s. read PC s = (if p=63 then word(pc+108) else word(pc+80)) /\ read SP s = sp /\
          read X29 s = word_add sp (word 192) /\ read X19 s = out /\ read X20 s = word 32 /\
          read X21 s = obj /\ read X23 s = word p /\ read X8 s = word_add obj (word(40+p)) /\
          read (memory :> bytes8(word_add obj (word(40+p)))) s = word 128 /\
          read (memory :> bytes64(word_add sp (word 192))) s = fp /\
          read (memory :> bytes64(word_add sp (word 200))) s = lr /\
          read (memory :> bytes64(word_add sp (word 208))) s = r23 /\
          read (memory :> bytes64(word_add sp (word 224))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 232))) s = r21 /\
          read (memory :> bytes64(word_add sp (word 240))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 248))) s = r19)
     (MAYCHANGE [PC;SP;X8;X9;X10;X19;X20;X21;X22;X23;X29] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,256);memory :> bytes(obj,105)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(word_zx(word_zx(word p:byte):int32):int64) = word p` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ZX_WORD;DIMINDEX_8;DIMINDEX_32;ARITH] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `p < 64 ==> p < 256 /\ p < 4294967296`]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word p:int32) = p /\ val(word p:int64) = p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32;DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_SIM_TAC SHA_RESULT_EXEC (1--20) THEN
  ASM_REWRITE_TAC[WORD_ZX_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `p < 64 ==> p < 18446744073709551616`]);;

let SHA_RESULT_MEMSET_CALL = prove
 (`!pc obj p. p < 63 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+80) /\
        read X8 s = word_add obj (word(40+p)) /\ read X23 s = word p)
   (\s. read PC s = word(pc+306016) /\ read X30 s = word(pc+96) /\
        C_ARGUMENTS [word_add obj (word(41+p));word 0;word(63-p)] s)
   (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` SHA_PADDING_CURSOR_ARITH) THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC SHA_RESULT_EXEC (1--4) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let SHA_RESULT_PADDING_BRANCH = prove
 (`!pc p. p < 64 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+96) /\ read X23 s = word p)
   (\s. read PC s = if p < 56 then word(pc+152) else word(pc+108))
   (MAYCHANGE [PC;X8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP (SPEC `p:num` SHA_PADDING_CURSOR_ARITH) (ASSUME `p < 64`)) THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC SHA_RESULT_EXEC (1--3) THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[ARITH_RULE `7 <= x /\ ~(x = 7) <=> 7 < x`] THEN ASM_REWRITE_TAC[]);;

let SHA_RESULT_FIRST_COMPRESS_CALL = prove
 (`!pc sp obj. ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+108) /\
        read X21 s = obj /\ read X29 s = word_add sp (word 192))
   (\s. read PC s = word(pc+20524) /\ read X30 s = word(pc+128) /\
        read X23 s = word_add sp (word 128) /\ C_ARGUMENTS [obj;word_add obj (word 40);word 1] s)
   (MAYCHANGE [PC;X0;X1;X2;X23;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC SHA_RESULT_EXEC (1--5) THEN CONV_TAC WORD_RULE);;

let SHA_RESULT_SECOND_BLOCK = prove
 (`!pc sp. aligned 16 sp /\ nonoverlapping (sp,256) (word pc,492) ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+128) /\
        read X23 s = word_add sp (word 128) /\ read X29 s = word_add sp (word 192))
   (\s. read PC s = word(pc+160) /\ read X1 s = word_add sp (word 128))
   (MAYCHANGE [PC;X1] ,, MAYCHANGE [Q0] ,, MAYCHANGE [memory :> bytes(word_add sp (word 128),64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SHA_RESULT_EXEC (1--6) THEN CONV_TAC WORD_RULE);;

let SHA_RESULT_ONE_BLOCK = prove
 (`!pc obj. nonoverlapping (obj,105) (word pc,492) ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+152) /\ read X21 s = obj)
   (\s. read PC s = word(pc+160) /\ read X1 s = word_add obj (word 40))
   (MAYCHANGE [PC;X1] ,, MAYCHANGE [memory :> bytes(word_add obj (word 96),8)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SHA_RESULT_EXEC (1--2));;

let SHA_RESULT_FINAL_COMPRESS_ANY = prove
 (`!pc obj. ensures arm
   (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+160) /\
        read X21 s = obj )
   (\s. read PC s = word(pc+20524) /\ read X30 s = word(pc+172) /\
        read X0 s = obj /\ read X2 s = word 1)
   (MAYCHANGE [PC;X0;X2;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC SHA_RESULT_EXEC (1--3) THEN CONV_TAC WORD_RULE);;
