(* Assemble the linked schedule from the caller and leaf instruction proofs.
   Work backwards from the returned coordinates: the next stage's input
   values that this stage does not produce must survive its actual frame. *)
let CANDIDATE_DALEK_DIFFERENTIAL_SCHEDULE =
  let number n = mk_small_numeral n in
  let pc = `0xb45adc` and square_pc = `0xb457d4` and mul_pc = `0xb45f20` in
  let low = `low:int64` in
  let offset base n = mk_binop `word_add:int64->int64->int64` base (mk_comb(`word:num->int64`,number n)) in
  let sp = offset low 224 in let slot = offset sp in
  let word n = mk_comb(`word:num->int64`,number n) in
  let return n = word(0xb45adc+n) in
  let add f g = mk_abs(`i:num`,mk_binop `(+):num->num->num` (mk_comb(f,`i:num`)) (mk_comb(g,`i:num`))) in
  let sub = mk_binop `dalek_field51_diff` in
  let square f = mk_binop `dalek_pow2k_limbs` f `1`
  and mul a b = mk_comb(`dalek_square_limbs`,mk_binop `dalek_mul_coeffs` a b) in
  let sq f src dst ret = SPECL [square_pc;offset low 128;src;dst;f;`1`;return ret] CANDIDATE_DALEK_POW2K
  and product a b left right dst ret = SPECL [mul_pc;low;left;right;dst;a;b;return ret] CANDIDATE_DALEK_FIELDMUL in
  let dispatch theorem = INST [pc,`pc:num`;sp,`sp:int64`;`difference:int64`,`u:int64`] (SPEC_ALL theorem) in
  let x = `x:num->num` and z = `z:num->num` and u = `u:num->num` and w = `w:num->num` in
  let a = add x z and b = sub x z and c = add u w and d = sub u w in
  let aa = square a and bb = square b and da = mul a d and cb = mul b c in
  let e = sub aa bb and plus = add da cb and minus = sub da cb in
  let constant = `\i:num. if i=0 then 121666 else 0` and diff = `delta:num->num` in
  let k = mul constant e and px = mul aa bb and qx = square plus in
  let pz = mul e (add bb k) and qz = mul diff (square minus) in
  let regs = [`fp:int64`;`lr:int64`;`r19:int64`;`r20:int64`;`r21:int64`;`r22:int64`;
              `r23:int64`;`r24:int64`;`r25:int64`;`r26:int64`;`r28:int64`] in
  let stages =
    [SPECL ([pc;sp;`p:int64`;`q:int64`;`difference:int64`;x;z;u;w] @ regs) CANDIDATE_DALEK_FIELD_SETUP_LIVE;
     sq a (slot 56) (slot 216) 380;
     dispatch CANDIDATE_DALEK_DIFF_CALL_BB; sq b (slot 96) (slot 256) 396;
     SPECL [pc;sp;aa;bb] CANDIDATE_DALEK_SQUARE_DIFF_LIVE; product a d (slot 56) (slot 176) (slot 336) 536;
     dispatch CANDIDATE_DALEK_DIFF_CALL_CB; product b c (slot 96) (slot 136) (slot 376) 552;
     SPECL [pc;sp;da;cb] CANDIDATE_DALEK_CROSS_MIX_LIVE; sq plus (slot 416) (slot 496) 720;
     dispatch CANDIDATE_DALEK_DIFF_CALL_MINUS_SQUARED; sq minus (slot 456) (slot 536) 736;
     dispatch CANDIDATE_DALEK_DIFF_CALL_A24; product constant e (word 0xad4f98) (slot 296) (slot 576) 756;
     dispatch CANDIDATE_DALEK_DIFF_CALL_PX; product aa bb (slot 216) (slot 256) (slot 616) 772;
     SPECL [pc;sp;bb;k] CANDIDATE_DALEK_DIFF_CALL_PZ; product e (add bb k) (slot 296) (slot 656) (slot 704) 832;
     dispatch CANDIDATE_DALEK_DIFF_CALL_QZ; product diff (square minus) `difference:int64` (slot 536) (slot 744) 848;
     SPECL ([pc;sp;`p:int64`;`q:int64`;px;pz;qx;qz] @ regs) DALEK_DIFF_WRITEBACK] in
  let norm t = (REWRITE_CONV[C_ARGUMENTS;WORD_ADD_ASSOC_CONSTS;SOME_FLAGS;ALLPAIRS;ALL] THENC
                DEPTH_CONV NUM_RED_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV) t in
  let stages = map (CONV_RULE norm) stages in
  let parts th = match splitlist dest_imp (concl th) with guards,tm ->
    let h,args = strip_comb tm in guards,h,conjuncts(snd(dest_abs(el 1 args))),conjuncts(snd(dest_abs(el 2 args))) in
  let predicate xs = mk_abs(`s:armstate`,list_mk_conj xs) in
  let frame = rhs(concl(norm `MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                X19;X20;X21;X22;X23;X24;X25;X26;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4] ,, MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [memory :> bytes(low,1104);memory :> bytes(p,80);memory :> bytes(q,80)] ,, MAYCHANGE [events]`)) in
  let geometry = rhs(concl(norm
    `aligned 16 (low:int64) /\ nonoverlapping (low,1104) ((p:int64),80) /\ nonoverlapping (low,1104) ((q:int64),80) /\
     nonoverlapping (low,1104) ((difference:int64),40) /\ nonoverlapping (p,80) (q,80) /\
     ALLPAIRS nonoverlapping [(low,1104);(p,80);(q,80)]
      [(word 0xb45adc:int64,960);(word 0xb457d4,400);(word 0xb45f20,664);(word 0xad4f98,40)]`)) in
  let image mc = CONJ(CONV_RULE(RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` mc)) TRUTH in
  let images = map image [candidate_dalek_differential_mc;candidate_dalek_pow2k_mc;candidate_dalek_fieldmul_mc] in
  let expand = REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV) in
  let table_ranges = MAP_EVERY (fun (r,j) ->
    let base = word 0xad4f98 and off = number j in
    let address = word(0xad4f98+j) in
    let tm = vsubst[r,`r:int64#num`;address,`a:int64`] `nonoverlapping (r:int64#num) ((a:int64),8)` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
       [GSYM(WORD_ADD_CONV(mk_binop `word_add:int64->int64->int64` base (mk_comb(`word:num->int64`,off))))] THEN
      NONOVERLAPPING_TAC;ALL_TAC])
    (allpairs (fun r j -> r,j) [`(low:int64,1104)`;`(p:int64,80)`;`(q:int64,80)`] [8;16;24;32]) in
  let _,h,_,last_post = parts(last stages) in
  let plan,_ = itlist (fun th (acc,needed) -> let _,_,pre,post = parts th in
    let before=union pre (subtract needed post) in ((th,before,needed)::acc,before)) stages ([],last_post) in
  let guards = itlist (fun th a -> let g,_,_,_ = parts th in union a (flat(map conjuncts g))) stages (conjuncts geometry) in
  let _,first_pre,_ = hd plan in
  let _,_,setup_pre,_ = parts(hd stages) in
  let more = rhs(concl(norm `aligned_bytes_loaded s (word 0xb457d4) candidate_dalek_pow2k_mc /\
      aligned_bytes_loaded s (word 0xb45f20) candidate_dalek_fieldmul_mc /\
      dalek_field51_at (word 0xad4f98) (\i:num. if i=0 then 121666 else 0) s /\
      dalek_field51_at difference delta s`)) in
  let expected = union setup_pre (conjuncts more) in
  if not(set_eq first_pre expected) then
    failwith ("unexpected initial differential read: " ^ String.concat ", " (map string_of_term(subtract first_pre expected))) else
  let goal = list_mk_comb(h,[`arm`;predicate first_pre;predicate last_post;frame]) in
  let stage th = MP_TAC th THEN REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC;ALL_TAC]) THEN
    expand THEN ARM_ENSURES_SUBSUBLEMMA_TAC images "s0" "s1" THEN ASM_REWRITE_TAC[] in
  let rec run = function
    | [] -> failwith "empty differential schedule"
    | [th,_,_] ->
      let _,last_ens=splitlist dest_imp (concl th) in let _,args=strip_comb last_ens in
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (el 3 args) THEN CONJ_TAC THENL
       [SUBSUMED_MAYCHANGE_TAC;MP_TAC th THEN
        REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC;ALL_TAC]) THEN REWRITE_TAC[]]
    | (th,_,post)::tail ->
      MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (predicate post) THEN CONJ_TAC THENL
       [MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL [stage th;run tail] in
  GEN_ALL(prove(mk_imp(list_mk_conj guards,goal),STRIP_TAC THEN table_ranges THEN run plan));;

(* Geometry and five input limb bounds suffice for every linked call. *)
let CANDIDATE_DALEK_DIFFERENTIAL_NATIVE =
  let schedule = SPEC_ALL CANDIDATE_DALEK_DIFFERENTIAL_SCHEDULE in
  let _,ens = dest_imp(concl schedule) in let h,args = strip_comb ens in
  let s,post = dest_abs(el 2 args) in
  let point = `dalek_differential_limbs delta x z u w` in
  let projections = map (vsubst[point,`out:((num->num)#(num->num))#((num->num)#(num->num))`])
    [`FST(FST(out:((num->num)#(num->num))#((num->num)#(num->num))))`;
     `SND(FST(out:((num->num)#(num->num))#((num->num)#(num->num))))`;
     `FST(SND(out:((num->num)#(num->num))#((num->num)#(num->num))))`;
     `SND(SND(out:((num->num)#(num->num))#((num->num)#(num->num))))`] in
  let regs,values = partition (fun t -> fst(strip_comb t) <> `dalek_field51_at`) (conjuncts post) in
  let fields = map2 (fun t f -> let h,a = strip_comb t in list_mk_comb(h,[hd a;f;last a])) values projections in
  let result = list_mk_comb(h,[hd args;el 1 args;mk_abs(s,list_mk_conj(regs @ fields));el 3 args]) in
  let guard =
   `aligned 16 (low:int64) /\ nonoverlapping (low,1104) ((p:int64),80) /\
    nonoverlapping (low,1104) ((q:int64),80) /\ nonoverlapping (low,1104) ((difference:int64),40) /\
    nonoverlapping (p,80) (q,80) /\
    ALLPAIRS nonoverlapping [(low,1104);(p,80);(q,80)]
      [(word 0xb45adc:int64,960);(word 0xb457d4,400);(word 0xb45f20,664);(word 0xad4f98,40)] /\
    (!i. i<5 ==> x i<2 EXP 52 /\ z i<2 EXP 52 /\ u i<2 EXP 52 /\ w i<2 EXP 52 /\ delta i<2 EXP 52)` in
  GEN_ALL(prove(mk_imp(guard,result),REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
    REWRITE_TAC[dalek_differential_limbs;LET_DEF;LET_END_DEF;FST;SND] THEN MATCH_MP_TAC schedule THEN
    REPEAT CONJ_TAC THEN
    W(fun (_,g) -> if is_forall g then
       REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 52`);GSYM(NUM_REDUCE_CONV `2 EXP 53`)] THEN
       DALEK_DIFFERENTIAL_BOUND_TAC
     else FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC)));;
