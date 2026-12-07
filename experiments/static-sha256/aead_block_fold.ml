(* Blocks are read in increasing address order from a little-endian memory snapshot. *)
let aead_poly_chunks = new_recursive_definition num_RECURSION
 `(!input key h. aead_poly_chunks 0 input key h = h) /\
   (!n input key h. aead_poly_chunks (SUC n) input key h =
       aead_poly_chunks n (input DIV 2 EXP 128) key (poly1305_block key h (word input)))`;;

let AEAD_POLY_HEAD_TAIL = prove
 (`!data n input s. read (memory :> bytes(data,16*SUC n)) s=input
   ==> read(memory :> bytes128 data) s=word input /\
       read(memory :> bytes(word_add data (word 16),16*n)) s=input DIV 2 EXP 128`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [GSYM VAL_EQ] THEN
    REWRITE_TAC[VAL_WORD;DIMINDEX_128;GSYM AEAD_READ_16_WORD;READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[GSYM(ARITH_RULE `8*16=128`);READ_BYTES_MOD;ARITH_RULE `MIN (16*SUC n) 16=16`];
    REWRITE_TAC[READ_COMPONENT_COMPOSE;GSYM(ARITH_RULE `8*16=128`);READ_BYTES_DIV;ARITH_RULE `16*SUC n-16=16*n`]]);;

let aead_poly_loop_blocks single =
 let step=SPEC_ALL single in let _,e=dest_imp(concl step) in let _,args=strip_comb e in
 let frame=el 3 args in let spre=conjuncts(body(el 1 args)) in
 let images=list_mk_conj(map (fun i->el i spre) [0;1;2]) in
 let entry=rand(rand(rand(el 3 spre))) in
 let exit=mk_small_numeral(dest_small_numeral entry+24) in
 let left=rand(rator(lhand(el 6 spre))) in
 let guard=fst(dest_imp(concl step)) in
 let guards=conjuncts guard in
 let _,ls=strip_comb (last guards) in
 let writes=el 1 ls and reads=el 2 ls in
 let areas=mk_cons `data:int64,16*n` (rand reads) in
 let safe=list_mk_comb(fst(strip_comb(last guards)),[hd ls;writes;areas]) in
 let key=`key:int32#int32#int32#int32#int32` and h=`h:int32#int32#int32#int32#int32` in
 let fix=vsubst [mk_abs(`s:armstate`,images),`images:armstate->bool`;entry,`entry:num`;exit,`exit:num`;left,`leftreg:(armstate,int64)component`;safe,`safe:bool`;frame,`frame:armstate->armstate->bool`] in
 let goal=list_mk_forall([`n:num`;`data:int64`;`input:num`;key;h],(fun tm->rhs(concl(REDEPTH_CONV BETA_CONV tm)))(fix `16*n<2 EXP 64 /\ safe ==>
     ensures arm
      (\s. images s /\ read PC s=word(pc+(if n=0 then exit else entry)) /\ read X19 s=obj /\
           read X1 s=data /\ read leftreg s=(word(16*n):int64) /\ read(memory :> bytes(data,16*n)) s=input /\
           aead_poly_limbs obj 16 s=key /\ aead_poly_limbs obj 36 s=h)
      (\s. images s /\ read PC s=word(pc+exit) /\ read X19 s=obj /\ read X1 s=word_add data (word(16*n)) /\
           read leftreg s=(word 0:int64) /\ aead_poly_limbs obj 16 s=key /\ aead_poly_limbs obj 36 s=aead_poly_chunks n input key h)
      frame`)) in
 let step=INST [`SUC n`,`n:num`;`word input:int128`,`m:int128`;`input DIV 2 EXP 128`,`tail:num`] step in
 let rvars=map (fun x->mk_var(x,`:int32`)) ["r0";"r1";"r2";"r3";"r4"]
 and hvars=map (fun x->mk_var(x,`:int32`)) ["h0";"h1";"h2";"h3";"h4"] in
 let rep a vars=zip (striplist dest_pair(rhs(concl(aead_encrypt_expand a)))) vars in
 let step=PURE_REWRITE_RULE[GSYM(aead_encrypt_expand key);GSYM(aead_encrypt_expand h)](INST(rep key rvars @ rep h hvars) step) in
 let rew=[ARITH_RULE `SUC n-1=n`;ARITH_RULE `~(SUC n=0)`;ARITH_RULE `SUC n=1 <=> n=0`;aead_poly_chunks] in
 let step=REWRITE_RULE rew step in
 let mid=el 2(snd(strip_comb(snd(dest_imp(concl step))))) in
 let args=[`word_add data (word 16):int64`;`input DIV 2 EXP 128`;key; `poly1305_block key h (word input)`] in
 let use th=MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN
   FIRST [NONOVERLAPPING_TAC;ASM_ARITH_TAC];ALL_TAC] THEN MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN
   BETA_TAC THEN CONJ_TAC THENL [ALL_TAC;CONJ_TAC THENL [REWRITE_TAC[SUBSUMED_REFL];ALL_TAC]] THEN
   REPEAT STRIP_TAC THEN ASM_REWRITE_TAC rew in
 GEN_ALL(prove(goal,INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ENSURES_ALREADY THEN CONJ_TAC THENL
    [SIMP_TAC[WORD_ADD_0;MULT_CLAUSES;aead_poly_chunks];REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
   POP_ASSUM(fun ih->REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC mid THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
     use step THEN ASM_MESON_TAC[AEAD_POLY_HEAD_TAIL];
     use (SPECL args ih) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `16+16*n=16*SUC n`]])]));;
let CANDIDATE_AEAD_ENCRYPT_AAD_BLOCKS=aead_poly_loop_blocks CANDIDATE_AEAD_ENCRYPT_AAD_ITERATION;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_BLOCKS=aead_poly_loop_blocks CANDIDATE_AEAD_ENCRYPT_TEXT_ITERATION;;
let CANDIDATE_AEAD_DECRYPT_AAD_BLOCKS=aead_poly_loop_blocks CANDIDATE_AEAD_DECRYPT_AAD_ITERATION;;
let CANDIDATE_AEAD_DECRYPT_TEXT_BLOCKS=aead_poly_loop_blocks CANDIDATE_AEAD_DECRYPT_TEXT_ITERATION;;
