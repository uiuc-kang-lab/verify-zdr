(* The affine routine computes X Z^(p-2), including its defined zero
   behavior. Its first call returns the two powers of Z used by inversion. *)
let dalek_affine_power_saved =
 `read(memory :> bytes64(word_add sp (word 160))) s = fp /\
  read(memory :> bytes64(word_add sp (word 168))) s = lr /\
  read(memory :> bytes64(word_add sp (word 176))) s = r21 /\
  read(memory :> bytes64(word_add sp (word 192))) s = r20 /\
  read(memory :> bytes64(word_add sp (word 200))) s = r19`;;
let dalek_affine_power_live =
 `read SP s = sp /\ read X29 s = word_add sp (word 160) /\ read X19 s = out /\
  read X20 s = point /\ read X21 s = word_add sp (word 40)`;;
let dalek_affine_stack n = if n=0 then `sp:int64` else
 vsubst [mk_small_numeral n,`i:num`] `word_add sp (word i):int64`;;
let dalek_affine_schedule =
 [(0,44,0xb45384,`sp:int64`,dalek_affine_stack 40,`word_add point (word 40):int64`);
  (44,60,0xb457d4,dalek_affine_stack 120,dalek_affine_stack 40,`word 5:int64`);
  (60,76,0xb45f20,dalek_affine_stack 0,dalek_affine_stack 120,dalek_affine_stack 80);
  (76,92,0xb45f20,dalek_affine_stack 40,`point:int64`,dalek_affine_stack 0)];;
let dalek_affine_call (offset,ret,target,d,a,b) =
   let args = vsubst [a,`a:int64`;b,`b:int64`;mk_small_numeral ret,`r:num`]
     `read X30 s = word(pc+r) /\ read X0 s = a /\ read X1 s = b` in
   if offset=0 then args else mk_conj(args,mk_eq(`read X8 (s:armstate)`,d));;
let dalek_affine_setup (offset,ret,target,d,a,b as call) =
 let s = `s:armstate` in
 let local = if offset=0 then
   `read SP s = word_add sp (word 208) /\ read X0 s = point /\ read X8 s = out /\
    read X29 s = fp /\ read X30 s = lr /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19`
   else dalek_affine_power_live in
 let pre = mk_abs(s,mk_conj(vsubst [mk_small_numeral offset,`i:num`]
   `aligned_bytes_loaded s (word pc) candidate_dalek_affine_mc /\ read PC s = word(pc+i)`,local)) in
 let post = mk_abs(s,list_mk_conj(vsubst [mk_small_numeral target,`n:num`]
   `read PC s = word n` :: dalek_affine_call call ::
     (if offset=0 then [dalek_affine_power_live;dalek_affine_power_saved] else []))) in
 let frame = if offset=0 then
   `MAYCHANGE [PC;SP;X0;X1;X19;X20;X21;X29;X30] ,,
    MAYCHANGE [memory :> bytes(word_add sp (word 160),48)] ,, MAYCHANGE [events]`
   else `MAYCHANGE [PC;X0;X1;X8;X30] ,, MAYCHANGE [events]` in
 GEN_ALL(prove(vsubst [pre,`P:armstate->bool`;post,`Q:armstate->bool`;frame,`frame:armstate->armstate->bool`]
   `pc=0xb455f0 /\ aligned 16 (sp:int64) /\ nonoverlapping (sp,208) (word pc,484)
    ==> ensures arm P Q frame`,
   DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN let fix=CONJUNCT1 h in REWRITE_TAC[ADD_CLAUSES] THEN ARM_SIM_TAC CANDIDATE_DALEK_AFFINE_EXEC (1--((ret-offset)/4)) THEN
   REWRITE_TAC[fix;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV)));;
let CANDIDATE_DALEK_AFFINE_DISPATCHES = map dalek_affine_setup dalek_affine_schedule;;
let CANDIDATE_DALEK_AFFINE_INVERSION_DISPATCH = end_itlist CONJ CANDIDATE_DALEK_AFFINE_DISPATCHES;;

let DALEK_AFFINE_INVERSION_EXPONENT = prove
 (`!z. ((dalek_field_power z (2 EXP 250 - 1) EXP (2 EXP 5) MOD (2 EXP 255-19)) *
          dalek_field_power z 11) MOD (2 EXP 255-19) = dalek_field_power z (2 EXP 255-21)`,
  REWRITE_TAC[DALEK_POWER_SQR;DALEK_POWER_MUL] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

let CANDIDATE_DALEK_AFFINE_ENCODE_REP =
 let th = SPEC_ALL CANDIDATE_DALEK_AFFINE_ENCODE in
 let guard,body = dest_imp(concl th) in let head,parts=strip_comb body in
 let s,p=dest_abs(el 1 parts) and _,q=dest_abs(el 2 parts) in
 let a,b=chop_list 4 (conjuncts p) in let reads,keep=chop_list 5 b in
 let pre=mk_abs(s,list_mk_conj(a @ dalek_power_rep (dalek_affine_stack 40) `v:num` :: keep)) in
 let z,old=chop_list 7 (conjuncts q) in
 let post=mk_abs(s,list_mk_conj(z @ [mk_eq(lhs(hd old),`v:num`)])) in
 let ghost=INST(map (fun t -> vsubst [`s0:armstate`,s] (lhs t),rhs t) reads) th in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[hd parts;pre;post;el 3 parts])),
  REWRITE_TAC[dalek_field51_rep;dalek_field51_read;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  STRIP_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
  MP_TAC ghost THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN ASM_REWRITE_TAC[ARITH]));;
