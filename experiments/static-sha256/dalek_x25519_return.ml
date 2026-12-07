(* At the affine call the outer ladder and clamp wrapper still have live
   frames. Both return addresses come from those frames. *)
let dalek_x25519_return_geometry =
 mk_conj(dalek_ladder_final_geometry,
  `ALLPAIRS nonoverlapping [(asp:int64,208);(work,1040);(out,32)]
                            [(sp,400);(word 0xb45518,68)]`);;

let CANDIDATE_X25519_AFFINE_RETURN =
 let inner=INST [`word_add sp (word 384):int64`,`fp:int64`;`word 0xb45550:int64`,`lr:int64`]
   (SPEC_ALL CANDIDATE_DALEK_AFFINE_QUOTIENT_OUTER_RETURN) in
 let outer=SPEC_ALL(SPEC `0xb45518` CANDIDATE_DALEK_CLAMP_RETURN) in
 let _,ip=strip_comb(snd(dest_imp(concl inner))) and head,op=strip_comb(snd(dest_imp(concl outer))) in
 let s=`s:armstate` in
 let preserved=filter(fun t->is_eq t && not(mem(lhs t) [`read PC (s:armstate)`;`read SP (s:armstate)`;
       `read X29 (s:armstate)`;`read X30 (s:armstate)`])) (conjuncts(snd(dest_abs(el 2 ip)))) in
 let post=mk_abs(s,list_mk_conj(conjuncts(snd(dest_abs(el 2 op))) @ preserved)) in
 let mid=mk_abs(s,list_mk_conj(conjuncts(snd(dest_abs(el 1 op))) @ preserved)) in
 let pre=`\s. read PC s=word 0xb455f0 /\ read SP s=sp /\ read X0 s=word_add sp (word 48) /\
      read X8 s=out /\ read X30 s=word(0xb461b8+664) /\ dalek_inversion_code s /\
      aligned_bytes_loaded s (word 0xb461b8) candidate_dalek_mul_mc /\
      dalek_raw_return_frame sp out fp lr r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 s /\
      dalek_field51_rep (word_add sp (word 48)) x s /\ dalek_field51_rep (word_add sp (word 88)) z s` in
 let ids=[CONJ(fst CANDIDATE_DALEK_CLAMP_EXEC) TRUTH;CONJ(fst CANDIDATE_DALEK_MUL_ENCODE_EXEC) TRUTH] in
 let use th=MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
   REWRITE_TAC(dalek_raw_return_frame::dalek_power_abi) THEN
   ARM_ENSURES_SUBSUBLEMMA_TAC ids "s0" "s1" THEN
   ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN ASM_MESON_TAC[dalek_inversion_code] in
 GEN_ALL(prove(mk_imp(dalek_x25519_return_geometry,list_mk_comb(head,[hd op;pre;post;dalek_ladder_final_frame])),
   DISCH_THEN(fun h->let g,k=CONJ_PAIR h in ASSUME_TAC g THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] g) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] k)) THEN
   MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC mid THEN CONJ_TAC THENL
    [REWRITE_TAC dalek_power_abi THEN MAYCHANGE_IDEMPOT_TAC;CONJ_TAC THENL [use inner;use outer]]));;
