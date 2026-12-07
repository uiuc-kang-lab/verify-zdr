let CANDIDATE_SNOW_STREAM_EMPTY_COUNTER =
 let run=CANDIDATE_CHACHA20_STREAM_EMPTY_COUNTER in
 let frame=chacha20_run_frame run in
 let held=`\s:armstate. read X19 s=saved19 /\ read X22 s=saved22` in
 let goal=list_mk_forall([`s:armstate`;`t:armstate`],
   mk_imp(mk_conj(mk_comb(held,`s:armstate`),list_mk_comb(frame,[`s:armstate`;`t:armstate`])),mk_comb(held,`t:armstate`))) in
 let keep=GEN_ALL(DISCH `T` (prove(goal,BETA_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MAP_EVERY(fun r->MP_TAC(chacha20_stream_gpr_stable frame r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
       [`X19`;`X22`] THEN ASM_REWRITE_TAC[]))) in
 chacha20_apply_stable run keep;;
let snow_stream_cases bound emptyrule alignedrule short mixed =
  let pc=`0xb44cd4` and q=`q:num` and r=`r:num` in
  let guard=subst[bound,`limit:num`] `r<limit /\ 64*q+r<2 EXP 63 /\
    ((64*q+r)+63) DIV 64<=2 EXP 32-1-val(chacha20_counter v) /\ chacha20_stream_geometry 0xb44cd4 sp core dst (64*q+r)` in
  let body=`ensures arm
    (\s. aligned_bytes_loaded s (word 0xb44cd4) aead_stream_apply_mc /\ read PC s=word 0xb44cd4 /\
       aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\ aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
       read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word(64*q+r) /\ read X19 s=saved19 /\ read X22 s=saved22 /\ read X30 s=lr /\
       read (memory :> bytes8(word_add core (word 128))) s=word 0 /\ chacha20_words_at core v s /\
       (!j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j) (msg j) s) /\ chacha20_stream_bytes (chacha20_bulk_address dst q) r plain s)
    (\s. read PC s=lr /\ read X19 s=saved19 /\ read X22 s=saved22 /\ read SP s=word_add sp (word 96) /\ read (memory :> bytes8(word_add core (word 128))) s=word r /\
       read (memory :> bytes32(word_add core (word 48))) s=word_add (chacha20_counter v) (word(if r=0 then q else q+1)) /\
       (!j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j) (chacha20_xor (msg j) (chacha20_block (chacha20_advance j v))) s) /\
       chacha20_stream_bytes (chacha20_bulk_address dst q) r (\j. word_xor (plain j) (chacha20_stream_block_byte (chacha20_block (chacha20_advance q v)) j)) s)
    (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X29;X30] ,,
     MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(word_sub sp (word 176),176);memory :> bytes(word_sub sp (word 16),16);
                memory :> bytes(word_add core (word 48),4);memory :> bytes(word_add core (word 64),64);
                memory :> bytes(word_add core (word 128),1);memory :> bytes(dst,64*q);memory :> bytes(chacha20_bulk_address dst q,r)] ,, MAYCHANGE [events])` in
  let zero=INST[pc,`pc:num`;`chacha20_counter v`,`ctr:int32`] (SPEC_ALL emptyrule)
  and aligned=INST[pc,`pc:num`] (SPEC_ALL alignedrule)
  and short=INST[r,`len:num`;r,`n:num`;pc,`pc:num`] (SPEC_ALL short)
  and mixed=INST[pc,`pc:num`] (SPEC_ALL mixed) in
  let addr0=prove(`!p. chacha20_bulk_address p 0=p`,REWRITE_TAC[chacha20_bulk_address;MULT_CLAUSES;WORD_ADD_0]) in
  let simpl=[LT;CHACHA20_STREAM_NO_BYTES;addr0;CHACHA20_ADVANCE_ZERO;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0;ARITH] in
  let case emptyq emptyr src =
    let subs=(if emptyq then [`0`,q] else [])@(if emptyr then [`0`,r] else []) in
    let conditions=(if emptyq then [] else [`0<q`])@(if emptyr then [] else [`0<r`])@[vsubst subs guard] in
    let all=list_mk_conj conditions in let known=ASSUME all in
    let framed(g,tac)=TAC_PROOF((["",known],g),tac) in
    let src=REWRITE_RULE simpl (INST subs src) in
    let limb=if emptyr then prove(`((64*q)+63) DIV 64=q`,SIMP_TAC[DIV_MULT_ADD;ARITH_RULE `~(64=0)`;ARITH_RULE `63 DIV 64=0`;ADD_CLAUSES])
      else prove(`0<r /\ r<64 ==> (r+63) DIV 64=1`,STRIP_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r-1` THEN ASM_ARITH_TAC) in
    let ready=MP src (framed(fst(dest_imp(concl src)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC(chacha20_stream_geometry::ALLPAIRS::ALL::simpl) THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      (if emptyr then RULE_ASSUM_TAC(REWRITE_RULE[limb]) else SUBGOAL_THEN `(r+63) DIV 64=1` (fun th-> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [MATCH_MP_TAC limb THEN ASM_ARITH_TAC;ALL_TAC]) THEN
      REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[] THEN NO_TAC;ASM_ARITH_TAC THEN NO_TAC;NONOVERLAPPING_TAC])) in
    let verdict=framed(vsubst subs body,MP_TAC known THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REWRITE_TAC simpl THEN MP_TAC ready THEN MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN
      CONJ_TAC THENL [GEN_TAC THEN REWRITE_TAC[chacha20_stream_source;chacha20_stream_block_code;chacha20_stream_counter_at] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                       ASM_MESON_TAC[CHACHA20_STREAM_WORDS_COUNTER];ALL_TAC] THEN
      CONJ_TAC THENL [REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC;
        REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_stream_output;chacha20_stream_counter_at] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[ARITH_RULE `0<r ==> ~(r=0)`;WORD_ADD;GSYM WORD_ADD_ASSOC]]) in
    GEN_ALL(DISCH all verdict) in
  let ee=case true true zero and es=case true false short and se=case false true aligned and ss=case false false mixed in
  let use th=MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] in
  let split n yes no = ASM_CASES_TAC (mk_eq(n,`0`)) THENL [FIRST_X_ASSUM SUBST_ALL_TAC THEN yes;
    SUBGOAL_THEN (mk_binop `(<):num->num->bool` `0` n) ASSUME_TAC THENL [ASM_ARITH_TAC;no]] in
  GEN_ALL(prove(mk_imp(guard,body),DISCH_TAC THEN split q (split r (use ee) (use es)) (split r (use se) (use ss))));;


let CANDIDATE_SNOW_STREAM_PARTS = snow_stream_cases (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL)))))
 CANDIDATE_SNOW_STREAM_EMPTY_COUNTER CANDIDATE_SNOW_STREAM_FULL_BLOCKS CANDIDATE_SNOW_STREAM_SHORT CANDIDATE_SNOW_STREAM_MIXED;;

let CANDIDATE_SNOW_STREAM_ANY = chacha20_stream_length_return CANDIDATE_SNOW_STREAM_PARTS;;
