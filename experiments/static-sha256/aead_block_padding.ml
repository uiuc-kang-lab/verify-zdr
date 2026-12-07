(* The caller creates exactly one zero-padded block when a nonempty tail
   follows the last complete block, using the candidate's linked libc. *)
let AEAD_POLY_DISJOINT_SUFFIX = prove
 (`!a k m b t. nonoverlapping (a:int64,k+m) (b,t)
    ==> nonoverlapping (word_add a (word k),m) (b,t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  MESON_TAC[ARITH_RULE `i<m ==> k+i<k+m`]);;

let AEAD_PAD_LIBC_STABLE = prove
 (`!dst n p k value. nonoverlapping (dst:int64,n) (p,k) ==>
    !s t. read (memory :> bytes(p,k)) s=value /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)]) s t ==>
     read (memory :> bytes(p,k)) t=value`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check(is_eq o concl)) THEN
  READ_OVER_WRITE_ORTHOGONAL_TAC);;

let aead_poly_pad_tail encrypt aad =
 let mc,exec,base,size=if encrypt then `aead_detached_encrypt_mc:byte list`,AEAD_DETACHED_ENCRYPT_EXEC,0xb44a84,572
                      else `aead_detached_decrypt_mc:byte list`,AEAD_DETACHED_DECRYPT_EXEC,0xb446c0,964 in
 let entry=if encrypt then (if aad then 236 else 356) else (if aad then 208 else 312) in
 let full=if encrypt then (if aad then `X22` else `X21`) else (if aad then `X23` else `X20`) in
 let src,off,rest=if aad then `X24`,`X25`,`X26` else (if encrypt then `X23` else `X21`),`X24`,`X25` in
 let num=mk_small_numeral in
 let fix=vsubst[mc,`mc:byte list`;num size,`size:num`;num entry,`entry:num`;num(entry+56),`finish:num`;
   num(entry+28),`setret:num`;num(entry+44),`copyret:num`;num(0xb45060-base),`bl:num`;num(0xb451bc-base),`pr:num`;
   num(0xb8d3b0-base),`setpc:num`;num(0xb8d220-base),`copypc:num`;full,`fullreg:(armstate,int64)component`;
   src,`srcreg:(armstate,int64)component`;off,`offreg:(armstate,int64)component`;rest,`remainder:(armstate,int64)component`] in
 let key=`(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)` and h=`(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)` in
 let mask=CONV_RULE NUM_REDUCE_CONV (ISPECL [`len:int64`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) in
 let core=SPECL(map fix [`pc+bl:num`;`obj:int64`;`sp:int64`;`word(pc+finish):int64`;`word input:int128`] @
                striplist dest_pair key @ striplist dest_pair h) CANDIDATE_POLY1305_PROC_BLOCK in
 let zero=SPECL(map fix [`16-r`;`pc+setpc:num`;`word_add sp (word r):int64`;`word(pc+setret):int64`]) CANDIDATE_MEMSET_BOUNDED_ZERO in
 let stable=SPECL [`word_add sp (word r):int64`;`16-r`;`word_add (src:int64) off`;`r:num`;`input:num`] AEAD_PAD_LIBC_STABLE in
 let a,b=dest_imp(concl stable),dest_imp(concl zero) in
 let guard=mk_conj(fst a,fst b) in let h1,h2=CONJ_PAIR(ASSUME guard) in
 let action=MP zero h2 in
 let _,args=strip_comb(concl action) in
 let kept=`\s:armstate. read(memory :> bytes(word_add (src:int64) off,r)) s=input` in
 let augment=BETA_RULE(ISPECL(args@[kept]) ENSURES_FRAME_INVARIANT) in
 let zero=DISCH guard (MATCH_MP augment (CONJ(MP stable h1) action)) in
 let copy=SPECL(map fix [`r:num`;`pc+copypc:num`;`sp:int64`;`word_add src off:int64`;`word(pc+copyret):int64`;`input:num`]) CANDIDATE_MEMCPY_BOUNDED_COPY in
 let rules=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS;ALLPAIRS;ALL;aead_poly_limbs;PAIR_EQ;AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE;
    AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC;
    AEAD_FINAL_CODE_IMAGE `candidate_memset_mc:byte list` CANDIDATE_MEMSET_EXEC;C_ARGUMENTS] in
 let call st th = MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE (GSYM ADD_ASSOC::rules) th)) THEN
   ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;ASM_ARITH_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN ARM_BIGSTEP_TAC exec st THEN
   TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 let goal=fix `!pc sp obj src off len r input r0 r1 r2 r3 r4 h0 h1 h2 h3 h4.
   0<r /\ r<16 /\ val(len:int64) MOD 16=r /\ aligned 16 sp /\ nonoverlapping (sp,16) (obj,56) /\
   ALLPAIRS nonoverlapping [(sp,16);(word_add obj (word 36),20)]
     [(word pc,size);(word(pc+bl),292);(word(pc+pr),8);(word(pc+setpc),128);(word(pc+copypc),188);(word_add src off,r)] ==>
   ensures arm
     (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s=word(pc+entry) /\
       aligned_bytes_loaded s (word(pc+bl)) candidate_poly_block_mc /\ aligned_bytes_loaded s (word(pc+pr)) poly_proc_mc /\
       aligned_bytes_loaded s (word(pc+setpc)) candidate_memset_mc /\ aligned_bytes_loaded s (word(pc+copypc)) candidate_memcpy_mc /\
       read SP s=sp /\ read X19 s=obj /\ read srcreg s=src /\ read offreg s=off /\ read fullreg s=len /\ read remainder s=(word r:int64) /\
       read(memory :> bytes(word_add src off,r)) s=input /\ aead_poly_limbs obj 16 s=(r0,r1,r2,r3,r4) /\
       aead_poly_limbs obj 36 s=(h0,h1,h2,h3,h4))
     (\s. read PC s=word(pc+finish) /\ read SP s=sp /\ read X19 s=obj /\
       aead_poly_limbs obj 16 s=(r0,r1,r2,r3,r4) /\
       aead_poly_limbs obj 36 s=poly1305_block (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) (word input))
     (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(sp,16);memory :> bytes(word_add obj (word 36),20)])` in
 prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
   SUBGOAL_THEN `~(word r:int64=word 0) /\ word_sub(word 16:int64)(word r) = word(16-r) /\
      word_and (len:int64) (word 15) = word r /\ r+(16-r)=16` STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THENL
      [GEN_REWRITE_TAC (RAND_CONV) [GSYM VAL_EQ] THEN ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;
          ARITH_RULE `r<16 ==> r<2 EXP 64`;MOD_0] THEN ASM_ARITH_TAC;
       ASM_SIMP_TAC[WORD_SUB;ARITH_RULE `r<16 ==> r<=16`];
       ASM_REWRITE_TAC[mask]; ASM_ARITH_TAC];ALL_TAC] THEN
   SUBGOAL_THEN `val(word r:int64)=r /\ ~(r=0)` STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `r<16 ==> r<2 EXP 64`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
   SUBGOAL_THEN `nonoverlapping (word_add sp (word r):int64,16-r) (word_add (src:int64) off,r)` ASSUME_TAC THENL
    [MATCH_MP_TAC AEAD_POLY_DISJOINT_SUFFIX THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC exec (1--7) THEN call "s8" zero THEN
   ARM_STEPS_TAC exec (9--12) THEN call "s13" copy THEN
   SUBGOAL_THEN `read(memory :> bytes(sp,16)) s13=input` ASSUME_TAC THENL
    [MP_TAC(SPECL [`sp:int64`;`r:num`;`16-r`;`s13:armstate`] SHA256_READ_BYTES_JOIN) THEN
     ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES];ALL_TAC] THEN
   SUBGOAL_THEN `input < 2 EXP 128` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`sp:int64`;`16`;`read memory (s13:armstate)`] READ_BYTES_BOUND) THEN
     ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `8*16=128`];ALL_TAC] THEN
   ARM_STEPS_TAC exec (14--16) THEN call "s17" core THEN
   TRY (ASM_SIMP_TAC[VAL_WORD;DIMINDEX_128;MOD_LT] THEN NO_TAC) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
let CANDIDATE_AEAD_ENCRYPT_AAD_PAD=aead_poly_pad_tail true true;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_PAD=aead_poly_pad_tail true false;;
let CANDIDATE_AEAD_DECRYPT_AAD_PAD=aead_poly_pad_tail false true;;
let CANDIDATE_AEAD_DECRYPT_TEXT_PAD=aead_poly_pad_tail false false;;

(* Zero remainder branches past the three calls and leaves the accumulator
   unchanged. A positive remainder is processed exactly once. *)
let aead_poly_pad_cases exec positive =
 let vars,body=strip_forall(concl positive) in let guard,ens=dest_imp body in
 let op,args=strip_comb ens in let post=el 2 args in let s,p=dest_abs post in
 let fields=conjuncts p in let target=last fields in
 let old=el 1(snd(strip_comb(rhs target))) in
 let conditional=mk_cond(`r=0`,old,rhs target) in
 let post=mk_abs(s,list_mk_conj(butlast fields @ [mk_eq(lhs target,conditional)])) in
 let goal=list_mk_forall(vars,mk_imp(list_mk_conj(tl(conjuncts guard)),
                      list_mk_comb(op,[hd args;el 1 args;post;el 3 args]))) in
 prove(goal,REPEAT GEN_TAC THEN ASM_CASES_TAC `r=0` THENL
   [ASM_REWRITE_TAC[aead_poly_limbs;PAIR_EQ;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] THEN REPEAT DISCH_TAC THEN ARM_SIM_TAC exec [1] THEN
     ASM_REWRITE_TAC[VAL_WORD_0];
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL positive) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
let CANDIDATE_AEAD_ENCRYPT_AAD_PADDING=aead_poly_pad_cases AEAD_DETACHED_ENCRYPT_EXEC CANDIDATE_AEAD_ENCRYPT_AAD_PAD;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_PADDING=aead_poly_pad_cases AEAD_DETACHED_ENCRYPT_EXEC CANDIDATE_AEAD_ENCRYPT_TEXT_PAD;;
let CANDIDATE_AEAD_DECRYPT_AAD_PADDING=aead_poly_pad_cases AEAD_DETACHED_DECRYPT_EXEC CANDIDATE_AEAD_DECRYPT_AAD_PAD;;
let CANDIDATE_AEAD_DECRYPT_TEXT_PADDING=aead_poly_pad_cases AEAD_DETACHED_DECRYPT_EXEC CANDIDATE_AEAD_DECRYPT_TEXT_PAD;;
