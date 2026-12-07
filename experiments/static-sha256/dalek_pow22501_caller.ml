let CANDIDATE_DALEK_POW22501_SUBROUTINE =
  let s = `s:armstate` in
  let rep slot e = dalek_power_rep (dalek_power_address slot) (dalek_power_val e) in
  let rec liveness xs live = match xs with
  | [] -> []
  | (_,dst,src,op)::rest ->
    let before = setify(src::(match op with Square _ -> [] | Multiply b -> [b]) @ subtract live [dst]) in
    (before,live)::liveness rest before in
  let lives = rev(liveness (rev dalek_power_schedule) [Destination;Slot 128]) in
  let leaves = map dalek_power_leaf dalek_power_schedule in
  let guard = list_mk_conj [dalek_power_layout;dalek_power_domain_stable;list_mk_conj leaves] in
  let pre = mk_abs(s,list_mk_conj[`aligned_bytes_loaded s (word pc) candidate_dalek_pow22501_mc /\
       read PC s = word pc /\ (D:armstate->bool) s /\ read SP s = word_add sp (word 816) /\
       read X0 s = dst /\ read X1 s = src /\ read X29 s = fp /\ read X30 s = lr /\
       read X28 s = r28 /\ read X20 s = r20 /\ read X19 s = r19`;rep Source (num 1)]) in
  let last = SPEC_ALL CANDIDATE_DALEK_POW22501_RETURN in
  let _,ex = dest_imp(concl last) in
  let hdens,parts = strip_comb ex in
  let retpost = mk_abs(s,mk_conj(snd(dest_abs(el 2 parts)),`(D:armstate->bool) s`)) in
  let simps = dalek_field51_rep::dalek_field51_read::dalek_power_abi in
  let use th = MP_TAC(REWRITE_RULE simps th) THEN REWRITE_TAC simps THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ (fst CANDIDATE_DALEK_POW_EXEC) TRUTH] "s0" "s1" THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] in
  let local th =
    let fr = rand(concl th) in
    let inc = prove(vsubst [fr,`frame:armstate->armstate->bool`;dalek_power_frame,`G:armstate->armstate->bool`]
                             `(frame:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
    use(BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE (CONJ (ASSUME dalek_power_domain_stable) (CONJ inc th)))) in
  let geometry = REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC) in
  let machine th = MP_TAC th THEN ANTS_TAC THENL [geometry;DISCH_THEN local] in
  let numeric = CONV_RULE(DEPTH_CONV NUM_RED_CONV) in
  let rec run env sites = match sites with
  | [] -> machine last
  | ((offset,dst,src,op as line),live,setup,hyp)::tl ->
    let a = assoc src env in
    let args,output = match op with
    | Square k -> [dalek_power_val a],a */ power_num (num 2) (num k)
    | Multiply q -> let b=assoc q env in [dalek_power_val a;dalek_power_val b],a +/ b in
    let env' = (dst,output)::List.remove_assoc dst env in
    let inv env ls extra = mk_abs(s,list_mk_conj(dalek_power_live::dalek_power_saved::
       `(D:armstate->bool) s`::extra @ map (fun q -> rep q (assoc q env)) ls)) in
    ENSURES_SEQUENCE_TAC (dalek_power_at (dalek_power_target op)) (inv env (fst live) [dalek_power_call line]) THEN
    CONJ_TAC THENL [machine (SPEC_ALL setup);ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC (dalek_power_at(dalek_power_return offset)) (inv env' (snd live) []) THEN
    CONJ_TAC THENL [use(numeric(REWRITE_RULE[DALEK_POWER_MUL;DALEK_POWER_SQR] (SPECL args (ASSUME hyp))));run env' tl] in
  let sites = map2 (fun (x,y) (a,b) -> (x,y,a,b)) (zip dalek_power_schedule lives)
              (zip CANDIDATE_DALEK_POW22501_CALLS leaves) in
  let pre = mk_abs(s,list_mk_conj(conjuncts(snd(dest_abs pre)))) in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(hdens,[hd parts;pre;retpost;dalek_power_frame])),
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ALL;ALLPAIRS]) STRIP_ASSUME_TAC) THEN
    REWRITE_TAC dalek_power_abi THEN run [Source,num 1] sites));;
