(* The associated-data mask has 63 live bits; the ciphertext mask has 38. *)
let aead_poly_masks bits =
 let n=mk_small_numeral bits in
 let low=CONV_RULE NUM_REDUCE_CONV (ISPECL[`word len:int64`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) in
 let within=CONV_RULE NUM_REDUCE_CONV(ISPECL[`word len:int64`;n] (CONJUNCT1 WORD_AND_MASK_WORD)) in
 let align=CONV_RULE NUM_REDUCE_CONV(ISPECL[`word len:int64`;`4`] (CONJUNCT1 WORD_AND_NOT_MASK_WORD)) in
 let m=if bits=63 then `0x7ffffffffffffff0` else `0x3ffffffff0` in
 let all=if bits=63 then `0x7fffffffffffffff` else `0x3fffffffff` in
 let width=rhs(concl(NUM_REDUCE_CONV(mk_binop `(EXP):num->num->num` `2` n))) in
 let split=WORD_REDUCE_CONV(vsubst [all,`mask:num`] `word_and (word mask:int64) (word_not (word 15))`) in
 prove(vsubst [m,`mask:num`;width,`width:num`] `!len. len<width ==>
    val(word len:int64)=len /\
    word_and (word len:int64) (word 15)=word(len MOD 16) /\
    word_and (word len:int64) (word mask)=word(16*(len DIV 16))`,
   REPEAT STRIP_TAC THENL
    [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;
          ARITH_RULE(vsubst[width,`width:num`] `len<width ==> len<2 EXP 64`)];
     REWRITE_TAC[low;VAL_WORD;DIMINDEX_64] THEN
     ASM_SIMP_TAC[MOD_LT;ARITH_RULE(vsubst[width,`width:num`] `len<width ==> len<2 EXP 64`)];
     GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM split] THEN REWRITE_TAC[WORD_AND_ASSOC;within] THEN
     SUBGOAL_THEN `val(word len:int64)=len` SUBST1_TAC THENL
       [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE(vsubst[width,`width:num`] `len<width ==> len<2 EXP 64`)];ALL_TAC] THEN
     ASM_SIMP_TAC[MOD_LT;align;VAL_WORD;DIMINDEX_64;
       ARITH_RULE(vsubst[width,`width:num`] `len<width ==> len<2 EXP 64`)]]);;

let aead_poly_section_start encrypt aad =
 let mc,exec=if encrypt then `aead_detached_encrypt_mc:byte list`,AEAD_DETACHED_ENCRYPT_EXEC
             else `aead_detached_decrypt_mc:byte list`,AEAD_DETACHED_DECRYPT_EXEC in
 let entry=if encrypt then (if aad then 188 else 308) else (if aad then 160 else 264) in
 let full=if encrypt then (if aad then `X22` else `X21`) else (if aad then `X23` else `X20`) in
 let size=if aad then `X2` else full in
 let ptr,off,rem,left=if aad then `X24`,`X25`,`X26`,`X27`
                       else (if encrypt then `X23` else `X21`),`X24`,`X25`,`X26` in
 let bits=if aad then 63 else 38 in let width=mk_small_numeral bits in
 let mask=aead_poly_masks bits in
 let fix=vsubst [mc,`mc:byte list`;mk_small_numeral entry,`entry:num`;mk_small_numeral(entry+24),`loop_pc:num`;
    mk_small_numeral(entry+48),`pad_pc:num`;width,`bits:num`;ptr,`ptr:(armstate,int64)component`;off,`off:(armstate,int64)component`;
    rem,`remreg:(armstate,int64)component`;left,`leftreg:(armstate,int64)component`;full,`full:(armstate,int64)component`;size,`size:(armstate,int64)component`] in
 let goal=fix `!pc len data. len<2 EXP bits ==> ensures arm
  (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s=word(pc+entry) /\ read full s=(word len:int64) /\
       read size s=(word len:int64) /\ read ptr s=(data:int64))
  (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s=word(pc+(if len<16 then pad_pc else loop_pc)) /\
       read full s=(word len:int64) /\ read ptr s=(data:int64) /\ read off s=(word(16*(len DIV 16)):int64) /\
       read remreg s=(word(len MOD 16):int64) /\ (16<=len ==> read leftreg s=(word(16*(len DIV 16)):int64) /\ read X1 s=data))
  (MAYCHANGE [PC;X1;off;remreg;leftreg] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])` in
 prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(SPEC `len:num` mask) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_CASES_TAC `len<16` THENL
  [SUBGOAL_THEN `~(16<=len)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC exec (1--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
   SUBGOAL_THEN `16<=len` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC exec (1--6) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
let CANDIDATE_AEAD_ENCRYPT_AAD_START=aead_poly_section_start true true;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_START=aead_poly_section_start true false;;
let CANDIDATE_AEAD_DECRYPT_AAD_START=aead_poly_section_start false true;;
let CANDIDATE_AEAD_DECRYPT_TEXT_START=aead_poly_section_start false false;;
