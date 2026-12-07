(* The seven adapter/method images, boxed receiver and linked SHA constants
   stay live for both HMAC calls. Each call supplies its own message bytes. *)
let candidate_hmac_value_programs =
  vsubst [candidate_linked_programs,`methods:(int64#byte list)list`]
    `CONS (word 0xb0ec5c:int64,candidate_hash_mc)
      (CONS (word 0xb4282c:int64,sha256_reset_mc) methods)`;;

let candidate_hmac_value_domain = new_definition
  (vsubst [candidate_hmac_value_programs,`programs:(int64#byte list)list`]
    `candidate_hmac_value_domain receiver obj s <=>
       candidate_hmac_domain receiver obj programs s /\
       read (memory :> bytes128(word 0x200600)) s = word 0xffffffe8fffffff0fffffff800000000`);;

let candidate_hmac_value_members = prove
   (`!P (a:A) (b:B) rest. (!p mc. MEM (p,mc) (CONS (a,b) rest) ==> P p mc) <=>
                           P a b /\ (!p mc. MEM (p,mc) rest ==> P p mc)`,
    REWRITE_TAC[MEM;PAIR_EQ] THEN MESON_TAC[]);;

let CANDIDATE_HMAC_HASH_VALUE_DOMAIN =
  prove
   (`!receiver obj left right len lmsg rmsg s.
       candidate_hash_value_domain receiver obj left right len lmsg rmsg s <=>
       candidate_hmac_value_domain receiver obj s /\
       read (memory :> bytes(left,64)) s = num_of_bytelist lmsg /\
       read (memory :> bytes(right,val len)) s = num_of_bytelist rmsg`,
    REPEAT GEN_TAC THEN REWRITE_TAC[candidate_hash_value_domain;candidate_hmac_value_domain;
                                    candidate_hmac_domain;candidate_hmac_value_members;MEM] THEN CONV_TAC TAUT);;

let candidate_hmac_value_geometry = mk_conj(candidate_linked_layout,
  `ALLPAIRS nonoverlapping [((ms:int64),720);(obj,105);(result,32)] [(word 0x200600,16)]`);;

let candidate_hmac_value_stack =
  [`word_add ms (word 528):int64`,`sp:int64`;
   `word_add ms (word 432):int64`,`asp:int64`; `432`,`mn:num`];;

let CANDIDATE_HMAC_VALUE_DOMAIN_STABLE =
  let static = INST ((candidate_hmac_value_programs,`programs:(int64#byte list)list`)::
                     candidate_hmac_value_stack) (SPEC_ALL CANDIDATE_HMAC_DOMAIN_STABLE) in
  let mask = INST ((`word 0x200600:int64`,`p:int64`)::candidate_hmac_value_stack)
                  (SPEC_ALL CANDIDATE_HMAC_RO128) in
  let lengths = map (fun mc -> CONV_RULE (RAND_CONV LENGTH_CONV)
                          (AP_TERM `LENGTH:byte list->num` mc))
    [candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;candidate_memcpy_mc;
     candidate_memset_mc;candidate_compress_mc] in
  let bounds = REWRITE_TAC(candidate_hmac_value_members::ALLPAIRS::ALL::MEM::lengths) THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC) in
  let conclusion = vsubst [vsubst candidate_hmac_value_stack candidate_hmac_aggregate_frame,
                            `frame:armstate->armstate->bool`]
    `!s t. candidate_hmac_value_domain receiver obj s /\ frame s t
           ==> candidate_hmac_value_domain receiver obj t` in
  GEN_ALL(prove(mk_imp(candidate_hmac_value_geometry,conclusion),
    REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
    SUBGOAL_THEN (fst(dest_imp(concl static))) (LABEL_TAC "code_ranges") THENL [bounds;ALL_TAC] THEN
    SUBGOAL_THEN (fst(dest_conj(fst(dest_imp(concl mask))))) (LABEL_TAC "mask_range") THENL [bounds;ALL_TAC] THEN
    REWRITE_TAC[candidate_hmac_value_domain] THEN MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "code_ranges" (fun geometry -> MATCH_MP_TAC(SPECL [`s:armstate`;`t:armstate`] (MP static geometry))) THEN
      ASM_REWRITE_TAC[];
      MP_TAC mask THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]));;
