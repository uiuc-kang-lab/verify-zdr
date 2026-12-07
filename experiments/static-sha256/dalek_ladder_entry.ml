let DALEK_CLAMPED_ENDPOINTS = prove
 (`!seed. bit 254 (dalek_clamped_scalar seed) /\ ~bit 255 (dalek_clamped_scalar seed) /\
          ~bit 0 (dalek_clamped_scalar seed)`,
  REWRITE_TAC[dalek_clamped_scalar] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* Expose the concrete save slots alongside the original instruction results. *)
let dalek_register_value n =
  if n=29 then `fp:int64` else if n=30 then `lr:int64` else mk_var("r"^string_of_int n,`:int64`);;
let dalek_saved_register n = mk_eq(mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,
  mk_const("X"^string_of_int n,[])),`s:armstate`),dalek_register_value n);;
let dalek_saved_word off v = vsubst[mk_small_numeral off,`off:num`;v,`v:int64`]
  `read (memory :> bytes64(word_add sp (word off))) s = (v:int64)`;;
let dalek_mul_save_slots = [29,256;30,264;28,272;27,280;26,288;25,296;
                            24,304;23,312;22,320;21,328;20,336;19,344];;
let dalek_extend_ensures tm pres posts =
  let vars,body=strip_forall tm in let g,ens=dest_imp body in let h,args=strip_comb ens in
  let extend p cs = let s,q=dest_abs p in mk_abs(s,list_mk_conj(conjuncts q @ cs)) in
  let result=mk_imp(g,list_mk_comb(h,[hd args;extend (el 1 args) pres;extend (el 2 args) posts;el 3 args])) in
  list_mk_forall(vars @ subtract (frees result) vars,result);;

let DALEK_CLAMP_CALL_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY MEMORY_SPLIT_TAC (0--4) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_CLAMP_EXEC (1--10) THEN
  MAP_EVERY (fun tm -> MP_TAC(READ_MEMORY_MERGE_CONV 4 tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`read (memory :> bytes128 seed) s10`;
     `read (memory :> bytes128(word_add seed (word 16))) s10`] THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_CLAMP_EXEC (11--14) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;dalek_clamped_scalar] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST;;

let CANDIDATE_DALEK_CLAMP_CALL_LIVE = prove
 (dalek_extend_ensures (concl CANDIDATE_DALEK_CLAMP_CALL) (map dalek_saved_register [29;30])
    [`read X29 s = word_add sp (word 32)`;dalek_saved_word 32 `fp:int64`;dalek_saved_word 40 `lr:int64`],
  DALEK_CLAMP_CALL_TAC);;
let CANDIDATE_DALEK_LADDER_INIT_LIVE = prove
 (dalek_extend_ensures (concl CANDIDATE_DALEK_LADDER_INIT) (map (dalek_saved_register o fst) dalek_mul_save_slots)
    (map (fun (n,off)->dalek_saved_word off (dalek_register_value n)) dalek_mul_save_slots),
  DALEK_LADDER_INIT_TAC);;

(* The actual clamp wrapper, byte decoder, reverse iterator's first step, and conditional swap reach the first field-arithmetic call. *)
let dalek_ladder_entry_theorem saved =
  let mulpc = `0xb461b8` and scalar = `word_add sp (word 352):int64` in
  let infinity = `\i:num. if i=0 then word 1:int64 else word 0`
  and peerpoint = `\i:num. if i<5 then (word_subword (raw:int256) (51*i,51):int64)
                           else if i=5 then word 1 else word 0` in
  let clamp = `dalek_clamped_scalar (seedvalue:int256)` in
  let sub = vsubst [scalar,`scalar:int64`;clamp,`clamp:int256`;infinity,`P:num->int64`;peerpoint,`Q:num->int64`] in
  let images = [candidate_dalek_clamp_mc;candidate_dalek_mul_mc;candidate_dalek_nth_mc;candidate_dalek_black_box_mc] in
  let loaded = map(fun mc -> CONJ(CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc)) TRUTH) images in
  let compact = REWRITE_RULE[dalek_ladder_point;dalek_peer_limbs;C_ARGUMENTS;SOME_FLAGS;DALEK_CLAMPED_ENDPOINTS;
                  WORD_ADD_ASSOC_CONSTS] in
  let norm = CONV_RULE (ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) o compact in
  let live extra = mk_abs(`s:armstate`,sub(list_mk_conj
    ([`aligned_bytes_loaded s (word 0xb461b8) candidate_dalek_mul_mc`;
      `aligned_bytes_loaded s (word 0xb46484) candidate_dalek_nth_mc`;
      `aligned_bytes_loaded s (word 0xb46528) candidate_dalek_black_box_mc`;
      `read (memory :> bytes256 scalar) s = clamp`] @ extra))) in
  let geometry = REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC)
                                        ORELSE NONOVERLAPPING_TAC) in
  let use th = MP_TAC(norm th) THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC loaded "s0" "s1" THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] in
  let join pc extra = ENSURES_SEQUENCE_TAC pc (live extra) THEN REWRITE_TAC[dalek_ladder_point;dalek_peer_limbs] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC in
  let params = [`bb:int64`;`sp:int64`;`seed:int64`;`peer:int64`;`output:int64`;`seedvalue:int256`;`raw:int256`] in
  let outer_slots = [dalek_saved_word 384 `fp:int64`;dalek_saved_word 392 `lr:int64`] in
  let wrapper_fp = `word_add sp (word 384):int64` and wrapper_lr = `word 0xb45550:int64` in
  let inner_slots = map (fun (n,off) ->
    dalek_saved_word off (if n=29 then wrapper_fp else if n=30 then wrapper_lr else dalek_register_value n)) dalek_mul_save_slots in
  let carried = outer_slots @ inner_slots @ [`read (memory :> bytes64 sp) s = output`;
    `read X22 s = word_add sp (word 128)`] in
  let only xs = if saved then xs else [] in
  let specialize base stronger args extra =
    if saved then INST extra (SPEC_ALL(SPECL args stronger)) else SPECL args base in
  let body = list_mk_forall(params,sub
    `aligned 16 bb /\ aligned 16 sp /\ word_add bb (word 16) = sp /\
     nonoverlapping (bb,16) (sp,400) /\ nonoverlapping (sp,400) (seed,32) /\
     ALLPAIRS nonoverlapping [(sp,400);(bb,16);(seed,32)]
       [(word 0xb45518,68);(word 0xb461b8,716);(word 0xb46484,164);(word 0xb46528,20);
        (word 0xad4f70,32);(word 0x200380,16);(peer,32)]
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0xb45518) candidate_dalek_clamp_mc /\ read PC s = word 0xb45518 /\
            aligned_bytes_loaded s (word 0xb461b8) candidate_dalek_mul_mc /\
            aligned_bytes_loaded s (word 0xb46484) candidate_dalek_nth_mc /\
            aligned_bytes_loaded s (word 0xb46528) candidate_dalek_black_box_mc /\
            read SP s = word_add sp (word 400) /\ read X0 s = peer /\ read X1 s = seed /\ read X8 s = output /\
            read (memory :> bytes256 seed) s = seedvalue /\ read (memory :> bytes(peer,32)) s = val raw /\
            read (memory :> bytes128(word 0xad4f70)) s = word 1 /\
            read (memory :> bytes128(word 0xad4f80)) s = word 0 /\
            read (memory :> bytes128(word 0x200380)) s = word(256*2 EXP 64))
       (\s. read PC s = word 0xb45adc /\ read X30 s = word 0xb463c0 /\ read SP s = sp /\
            C_ARGUMENTS [word_add sp (word 48);word_add sp (word 128);word_add sp (word 8)] s /\
            read (memory :> bytes256 scalar) s = clamp /\ read X23 s = word 1 /\ read X20 s = word 0 /\
            read (memory :> bytes64(word_add sp (word 224))) s = word 254 /\ dalek_peer_limbs sp raw s /\
            dalek_ladder_point sp 48 Q s /\ dalek_ladder_point sp 128 P s)
       (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                  X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,400);memory :> bytes(seed,32);memory :> bytes(bb,16)] ,,
        MAYCHANGE [events])`) in
  let stmt = if not saved then body else dalek_extend_ensures body
    (map (dalek_saved_register o fst) dalek_mul_save_slots)
    (carried @ [`aligned_bytes_loaded s (word 0xb45518) candidate_dalek_clamp_mc`;
     `aligned_bytes_loaded s (word 0xb461b8) candidate_dalek_mul_mc`;
     `aligned_bytes_loaded s (word 0xb46528) candidate_dalek_black_box_mc`; `read X21 s = word 0`;
     `read X29 s = word_add sp (word 256)`;sub `read (memory :> bytes64(word_add sp (word 208))) s = scalar`;
     `read (memory :> bytes64(word_add sp (word 216))) s = word 0`]) in
  prove(stmt,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;SOME_FLAGS;C_ARGUMENTS;dalek_ladder_point;dalek_peer_limbs] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    MAP_EVERY (fun a -> SUBGOAL_THEN
     (vsubst[a,`r:int64#num`] `nonoverlapping r (word 0xad4f80:int64,16)`) ASSUME_TAC THENL
      [GEN_REWRITE_TAC(RAND_CONV o LAND_CONV) [GSYM(WORD_ADD_CONV `word_add (word 0xad4f70:int64) (word 16)`)] THEN
       NONOVERLAPPING_TAC;ALL_TAC]) [`(sp:int64,400)`;`(seed:int64,32)`] THEN
    join mulpc (only (outer_slots @ map dalek_saved_register (19--28) @ [mk_eq(`read X29 s:int64`,wrapper_fp);mk_eq(`read X30 s:int64`,wrapper_lr)]) @ [`read SP s = scalar`;`read X0 s = peer`;`read X1 s = scalar`;`read X8 s = output`;
      `read (memory :> bytes(peer,32)) s = val(raw:int256)`;
      `read (memory :> bytes128(word 0xad4f70)) s = word 1`;`read (memory :> bytes128(word 0xad4f80)) s = word 0`;
      `read (memory :> bytes128(word 0x200380)) s = word(256*2 EXP 64)`]) THENL
     [use(specialize CANDIDATE_DALEK_CLAMP_CALL CANDIDATE_DALEK_CLAMP_CALL_LIVE [`0xb45518`;scalar;`seed:int64`;`peer:int64`;`output:int64`;`seedvalue:int256`]
           []);ALL_TAC] THEN
    join `0xb463c8` (only carried @ [`read SP s = sp`;`read X29 s = word_add sp (word 256)`;`read X0 s = word 0`;
      `read X20 s = word 1`;`read X21 s = word 0`;`read (memory :> bytes64(word_add sp (word 208))) s = scalar`;
      `read (memory :> bytes64(word_add sp (word 216))) s = word 0`;`read (memory :> bytes64(word_add sp (word 224))) s = word 256`;
      `dalek_peer_limbs sp raw s`;`dalek_ladder_point sp 48 P s`;`dalek_ladder_point sp 128 Q s`]) THENL
     [use(specialize CANDIDATE_DALEK_LADDER_INIT CANDIDATE_DALEK_LADDER_INIT_LIVE [mulpc;`sp:int64`;`peer:int64`;scalar;`raw:int256`;`output:int64`] [wrapper_fp,`fp:int64`;wrapper_lr,`lr:int64`]);ALL_TAC] THEN
    use(SPECL [mulpc;`bb:int64`;`sp:int64`;scalar;clamp;infinity;peerpoint] CANDIDATE_DALEK_LADDER_FIRST));;

let CANDIDATE_DALEK_LADDER_FROM_CLAMP = dalek_ladder_entry_theorem false;;
let CANDIDATE_DALEK_LADDER_FROM_CLAMP_LIVE = dalek_ladder_entry_theorem true;;
