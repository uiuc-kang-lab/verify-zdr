(* Compose the byte-to-nibble expansion with all 63 native carry steps.
   The resulting integer is read back from the actual 64 stack bytes. *)
let CANDIDATE_EDWARDS_SIGNED_SCALAR =
 let pre=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_NIBBLES in let guard,statement=dest_imp(concl pre) in
 let _,args=strip_comb statement in let frame=el 3 args in
 let digits=`word_add sp (word 1280):int64` and a=`edwards_scalar_nibble raw` in
 let image=`\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc` in
 let stable=dalek_framed_read frame [] `[(word_add sp (word 1280):int64,64)]` `memory :> bytes(p:int64,1556)` `1556` in
 let bytes=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_edwards_scalar_mul_mc) in
 let keep=prove(mk_imp(guard,vsubst[frame,`frame:armstate->armstate->bool`;image,`D:armstate->bool`]
   `!s t:armstate. D s /\ frame s t ==> D t`),BETA_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;DALEK_CODE_AS_MEMORY;bytes] THEN
   STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(INST[`word pc:int64`,`p:int64`] stable) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS]) in
 let prefix=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP keep(ASSUME guard))(MP pre(ASSUME guard)))) in
 let whole=INST[digits,`digits:int64`;a,`a:num->num`](SPEC_ALL CANDIDATE_EDWARDS_WINDOW_63) in
 let _,en=dest_imp(concl whole) in let h,r=strip_comb en and _,q=strip_comb(concl prefix) in
 let measured=vsubst[digits,`digits:int64`]
 `\s. read PC s=word(pc+740) /\ edwards_window_head pc digits (edwards_scalar_nibble raw) 63 s /\
       edwards_encoded_digits digits s 63 + (&16:int) pow 63 *
           &(val(read(memory :> bytes8(word_add digits (word 63))) s)) = &(val raw)` in
 let linked=prove(mk_imp(guard,list_mk_comb(h,[hd q;el 2 q;measured;el 3 r])),
   REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
   MAP_EVERY EXISTS_TAC[el 1 r;el 2 r] THEN BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[edwards_window_head;edwards_window_value;edwards_window_carry;ARITH;WORD_ADD_ASSOC_CONSTS] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES;LT;WORD_ADD_0] THEN ASM_SIMP_TAC[ARITH] THEN
    FIRST_ASSUM(fun h->MP_TAC(SPEC `0` h) THEN REWRITE_TAC[ARITH] THEN DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL[FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[edwards_window_head;ARITH]) THEN MESON_TAC[];
     MATCH_MP_TAC(SPEC_ALL EDWARDS_READ_SCALAR) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC whole THEN ASM_REWRITE_TAC[EDWARDS_SCALAR_NIBBLE_BOUND]]) in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ prefix(MP linked(ASSUME guard)))));;
