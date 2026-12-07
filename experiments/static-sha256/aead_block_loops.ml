(* The detached reader and writer use the same six-instruction full-block
   loops for associated data and ciphertext. Each call consumes 16 bytes. *)
let aead_poly_loop_step encrypt aad =
 let mc,exec,base,size=if encrypt then `aead_detached_encrypt_mc:byte list`,AEAD_DETACHED_ENCRYPT_EXEC,0xb44a84,572
                      else `aead_detached_decrypt_mc:byte list`,AEAD_DETACHED_DECRYPT_EXEC,0xb446c0,964 in
 let start=if encrypt then (if aad then 212 else 332) else (if aad then 184 else 288) in
 let left,next=if aad then `X27`,`X28` else `X26`,`X27` in
 let num=mk_small_numeral in
 let fix=vsubst[mc,`mc:byte list`;num size,`size:num`;num start,`entry:num`;num(start+24),`donepc:num`;
   num(start+12),`link:num`;num(0xb45060-base),`block:num`;num(0xb451bc-base),`proc:num`;
   left,`leftreg:(armstate,int64)component`;next,`nextreg:(armstate,int64)component`] in
 let words=map (fun s->mk_var(s,`:int32`)) ["r0";"r1";"r2";"r3";"r4";"h0";"h1";"h2";"h3";"h4"] in
 let callee=SPECL (map fix [`pc+block:num`;`obj:int64`;`data:int64`;`word(pc+link):int64`;`m:int128`] @ words) CANDIDATE_POLY1305_PROC_BLOCK in
 let rules=[SOME_FLAGS;ALLPAIRS;ALL;aead_poly_limbs;PAIR_EQ;AEAD_READ_16_WORD;AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE] in
 let callee=CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE(GSYM ADD_ASSOC::rules) callee) in
 let goal=fix `!pc obj data n m tail r0 r1 r2 r3 r4 h0 h1 h2 h3 h4. 0<n /\ 16*n<2 EXP 64 /\
     ALLPAIRS nonoverlapping [(word_add obj (word 36),20)] [(word_add data (word 16),16*(n-1));(word pc,size);(word(pc+block),292);(word(pc+proc),8)] ==>
     ensures arm
      (\s. aligned_bytes_loaded s (word pc) mc /\ aligned_bytes_loaded s (word(pc+block)) candidate_poly_block_mc /\
           aligned_bytes_loaded s (word(pc+proc)) poly_proc_mc /\ read PC s=word(pc+entry) /\
           read X19 s=obj /\ read X1 s=data /\ read leftreg s=word(16*n) /\ read(memory :> bytes128 data) s=m /\
           read(memory :> bytes(word_add data (word 16),16*(n-1))) s=tail /\
           aead_poly_limbs obj 16 s=(r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s=(h0,h1,h2,h3,h4))
      (\s. aligned_bytes_loaded s (word pc) mc /\ aligned_bytes_loaded s (word(pc+block)) candidate_poly_block_mc /\
           aligned_bytes_loaded s (word(pc+proc)) poly_proc_mc /\
           read(memory :> bytes(word_add data (word 16),16*(n-1))) s=tail /\ read PC s=word(pc+(if n=1 then donepc else entry)) /\ read X19 s=obj /\ read X1 s=word_add data (word 16) /\
           read leftreg s=word(16*(n-1)) /\ aead_poly_limbs obj 16 s=(r0,r1,r2,r3,r4) /\
           aead_poly_limbs obj 36 s=poly1305_block (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) m)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;leftreg;nextreg;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add obj (word 36),20)] ,, MAYCHANGE [events])` in
 prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word(16*n):int64)=16*n /\ (word(16*n):int64=word 16 <=> n=1) /\
                word_sub (word(16*n):int64) (word 16)=word(16*(n-1))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];
      GEN_REWRITE_TAC LAND_CONV [GSYM VAL_EQ] THEN ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `16<2 EXP 64`] THEN ARITH_TAC;
      SUBGOAL_THEN `16*n=16*(n-1)+16` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL [ASM_ARITH_TAC;REWRITE_TAC[GSYM WORD_ADD] THEN CONV_TAC WORD_RULE]];ALL_TAC] THEN
  SUBGOAL_THEN `(val (word(16*(n-1)):int64)=0 <=> n=1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `16*n<k ==> 16*(n-1)<k`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC exec (1--3) THEN MP_TAC callee THEN ANTS_TAC THENL
    [NONOVERLAPPING_TAC;ALL_TAC] THEN ARM_BIGSTEP_TAC exec "s4" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ARM_STEPS_TAC exec (5--7) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let CANDIDATE_AEAD_ENCRYPT_AAD_ITERATION=aead_poly_loop_step true true;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_ITERATION=aead_poly_loop_step true false;;
let CANDIDATE_AEAD_DECRYPT_AAD_ITERATION=aead_poly_loop_step false true;;
let CANDIDATE_AEAD_DECRYPT_TEXT_ITERATION=aead_poly_loop_step false false;;
