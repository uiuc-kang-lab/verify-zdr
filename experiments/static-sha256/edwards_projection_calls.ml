let edwards_saved =
 `read (memory :> bytes64(word_add sp (word 240))) s=fp /\ read (memory :> bytes64(word_add sp (word 248))) s=lr /\
  read (memory :> bytes64(word_add sp (word 256))) s=r28 /\ read (memory :> bytes64(word_add sp (word 272))) s=r20 /\
  read (memory :> bytes64(word_add sp (word 280))) s=r19`;;
let edwards_live =
 `read SP s=sp /\ read X19 s=out /\ read X20 s=word_add sp (word 120) /\ read X29 s=word_add sp (word 240)`;;
let edwards_schedule =
 [(208,224,0xb457d4,dalek_affine_stack 200,dalek_affine_stack 120,`word 5:int64`);
  (224,240,0xb45f20,dalek_affine_stack 80,dalek_affine_stack 200,dalek_affine_stack 160);
  (240,256,0xb45f20,dalek_affine_stack 120,`sp:int64`,dalek_affine_stack 80);
  (256,268,0xb45964,`out:int64`,dalek_affine_stack 120,`word 0:int64`)];;
let edwards_args (offset,ret,target,d,a,b as line) =
 if offset<>256 then dalek_affine_call line else
 vsubst [a,`a:int64`;d,`d:int64`;mk_small_numeral ret,`r:num`]
   `read X30 s=word(pc+r) /\ read X0 s=a /\ read X8 s=d`;;
let CANDIDATE_EDWARDS_PROJECTION_DISPATCHES =
 let prove_site (offset,ret,target,d,a,b as line) =
  let s=`s:armstate` in
  let at=vsubst [mk_small_numeral offset,`i:num`]
   `aligned_bytes_loaded s (word pc) candidate_edwards_to_montgomery_mc /\ read PC s=word(pc+i)` in
  let pre=mk_abs(s,mk_conj(at,edwards_live)) and post=mk_abs(s,mk_conj(vsubst [mk_small_numeral target,`n:num`]
   `read PC s=word n`,edwards_args line)) in
  GEN_ALL(prove(vsubst [pre,`P:armstate->bool`;post,`Q:armstate->bool`]
   `pc=0xb469e8 ==> ensures arm P Q (MAYCHANGE [PC;X0;X1;X8;X30] ,, MAYCHANGE [events])`,
   DISCH_THEN(fun phys -> ARM_SIM_TAC CANDIDATE_EDWARDS_TO_MONT_EXEC (1--((ret-offset)/4)) THEN
   REWRITE_TAC[phys;WORD_ADD_ASSOC_CONSTS;GSYM WORD_ADD;GSYM WORD_SUB] THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN TRY(CONV_TAC WORD_RULE)))) in
 map prove_site edwards_schedule;;
let CANDIDATE_EDWARDS_PROJECTION_RET =
 let s=`s:armstate` in let pre=mk_abs(s,mk_conj(
  `aligned_bytes_loaded s (word pc) candidate_edwards_to_montgomery_mc /\ read PC s=word(pc+268) /\ read SP s=sp`,edwards_saved)) in
 GEN_ALL(prove(vsubst [pre,`P:armstate->bool`]
  `aligned 16 sp ==> ensures arm P
   (\s. read PC s=lr /\ read SP s=word_add sp (word 288) /\ read X19 s=r19 /\ read X20 s=r20 /\
        read X28 s=r28 /\ read X29 s=fp /\ read X30 s=lr)
   (MAYCHANGE [PC;SP;X19;X20;X28;X29;X30] ,, MAYCHANGE [events])`,
   DISCH_TAC THEN ARM_SIM_TAC CANDIDATE_EDWARDS_TO_MONT_EXEC (1--5)));;
