(* Run all 255 linked differential calls, retaining their exact pair of
   physical point slots at the final return to the scalar loop. *)
let dalek_x25519_loop_from_contract =
  let seed = `word_add sp (word 352):int64` and clamp = `dalek_clamped_scalar(seedvalue:int256)` in
  let fix = [`0xb461b8`,`pc:num`;seed,`seed:int64`;clamp,`raw:int256`;`low:int64`,`scratch:int64`;
    `1104`,`n:num`;`dalek_differential_code`,`domain:armstate->bool`;
    `dalek_point_pair_valid`,`valid:((num->int64)#(num->int64))->bool`;
    `dalek_native_step peer`,`diff:((num->int64)#(num->int64))->(num->int64)#(num->int64)`;
    `dalek_native_initial peer`,`initial:(num->int64)#(num->int64)`] in
  let th = INST fix (SPEC_ALL CANDIDATE_DALEK_LADDER_255) in
  let norm = CONV_RULE(RAND_CONV(REWRITE_CONV[dalek_ladder_selected;dalek_previous_bit;
     dalek_select_pair;CONJUNCT1 dalek_ladder_trajectory] THENC DEPTH_CONV NUM_RED_CONV THENC
     REWRITE_CONV[DALEK_CLAMPED_ENDPOINTS])) in
  let th = norm th in let assumptions,goal = dest_imp(concl th) in
  let layout = `dalek_native_ladder_layout bb sp low (word_add sp (word 352))` in
  GEN_ALL(prove(mk_imp(mk_conj(layout,el 2 (conjuncts assumptions)),goal),
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[dalek_native_ladder_layout;ALLPAIRS;ALL] th)) ASSUME_TAC) THEN
    MATCH_MP_TAC th THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CANDIDATE_DALEK_INTERCALL_CODE_STABLE THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ALLPAIRS;ALL]) THEN REWRITE_TAC[ALLPAIRS;ALL] THEN
      REPEAT CONJ_TAC THEN ONCE_REWRITE_TAC(map (fun i -> SYM(WORD_REDUCE_CONV
        (list_mk_comb(`word_add:int64->int64->int64`,[
          `word 0xad4f98:int64`;mk_comb(`word:num->int64`,mk_small_numeral(8*i))])))) (1--4)) THEN NONOVERLAPPING_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN ACCEPT_TAC(SPEC `j:num` (MP (SPECL [clamp;`peer:int256`;`dalek_native_initial peer`] DALEK_NATIVE_SELECTED_VALID) (CONJUNCT1(SPEC `peer:int256` DALEK_NATIVE_INITIAL))))]));;

let CANDIDATE_X25519_LADDER_255 =
  let base = SPEC_ALL dalek_x25519_loop_from_contract in
  let guards,result = dest_imp(concl base) in let layout,contract = dest_conj guards in
  GEN_ALL(prove(mk_imp(layout,result),DISCH_TAC THEN MATCH_MP_TAC base THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CANDIDATE_DALEK_NATIVE_DIFFERENTIAL_CONTRACT THEN ASM_REWRITE_TAC[]));;

(* The decoder's sole missing instruction in the final coordinate select is
   the BSL at +640. This premise describes only its zero-mask case. *)
let dalek_x25519_bsl = new_definition
 `dalek_x25519_bsl <=>
   !ip (v:int128). ensures arm
      (\s. aligned_bytes_loaded s (word ip) [word 0xa0;word 0x1c;word 0x64;word 0x6e] /\
           read PC s = word ip /\ read Q0 s = word 0 /\ read Q4 s = v)
      (\s. read PC s = word(ip+4) /\ read Q0 s = v)
      (MAYCHANGE [PC] ,, MAYCHANGE [Q0] ,, MAYCHANGE [events])`;;

let CANDIDATE_X25519_FINAL_SELECT_POINT =
  let raw = `dalek_clamped_scalar(seedvalue:int256)` in
  let ptr = `word_add sp (word 352):int64` in
  let endcall = SPECL [`0xb461b8`;`bb:int64`;`sp:int64`;`seedvalue:int256`] CANDIDATE_DALEK_CLAMPED_EXIT in
  let pair = `pq:(num->int64)#(num->int64)` in
  let word i = mk_comb(mk_comb(`FST:((num->int64)#(num->int64))->(num->int64)`,pair),mk_small_numeral i) in
  let wide i = list_mk_comb(`word_join:int64->int64->int128`,[word(2*i+1);word(2*i)]) in
  let select = SPECL ([`0xb461b8`;`sp:int64`;`out:int64`] @ map wide (0--4)) CANDIDATE_DALEK_FINAL_SELECT in
  let frame = `MAYCHANGE [PC;SP;X0;X8;X10;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(bb,16);memory :> bytes(word_add sp (word 48),80);
                                      memory :> bytes(word_add sp (word 208),1)] ,, MAYCHANGE [events]` in
  let rules = [SOME_FLAGS;C_ARGUMENTS;DALEK_CLAMPED_ENDPOINTS;BITVAL_CLAUSES;WORD_ZX_0] in
  let norm = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let geometry = ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC in
  let pre = vsubst [raw,`raw:int256`;ptr,`ptr:int64`] `\s. dalek_loop_return 0xb461b8 sp ptr raw peer F 0 pq s /\
               read (memory :> bytes64 sp) s = out` in
  let post = `\s. read PC s = word 0xb455f0 /\ read SP s = sp /\ read X0 s = word_add sp (word 48) /\
                  read X8 s = out /\ read X30 s = word(0xb461b8+664) /\
                  dalek_ladder_point sp 48 (FST(pq:(num->int64)#(num->int64))) s` in
  let spec = list_mk_comb(`ensures:(armstate->armstate->bool)->(armstate->bool)->(armstate->bool)->(armstate->armstate->bool)->bool`,
                         [`arm`;pre;post;frame]) in
  GEN_ALL(prove(mk_imp(`dalek_x25519_bsl /\ dalek_loop_geometry 0xb461b8 bb sp (word_add sp (word 352))`,spec),
    REWRITE_TAC[dalek_x25519_bsl;dalek_loop_geometry;ALLPAIRS;ALL;dalek_loop_return;dalek_loop_state;
                dalek_loop_live;dalek_ladder_point;dalek_peer_limbs;SOME_FLAGS;BITVAL_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV THENC NUM_REDUCE_CONV) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(norm endcall) THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN
    ARM_BIGSTEP_TAC DALEK_FINAL_SELECT_HEAD_EXEC "s1" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MAP_EVERY (fun i -> let addr = list_mk_comb(`word_add:int64->int64->int64`,[`sp:int64`;mk_comb(`word:num->int64`,mk_small_numeral(48+16*i))]) in
      let tm = vsubst [addr,`a:int64`] `read (memory :> bytes128 a) s1` in
      MP_TAC(READ_MEMORY_MERGE_CONV 1 tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) (0--4) THEN
    MP_TAC(norm select) THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN
    ARM_BIGSTEP_TAC DALEK_FINAL_SELECT_HEAD_EXEC "s2" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MEMORY_SPLIT_TAC 1 THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]));;

(* Carry the complete nested saved-register frames through the 255 actual
   linked calls. The retained memory slots are those consumed by the real
   affine and clamp epilogues. *)
let CANDIDATE_X25519_RAW_255 =
  let entry = SPEC_ALL CANDIDATE_X25519_RAW_LADDER_ENTRY
  and stable = INST [`low:int64`,`scratch:int64`;`1104`,`n:num`] (SPEC_ALL CANDIDATE_DALEK_RAW_FRAME_STABLE)
  and loop = INST [`raw:int256`,`peer:int256`] (SPEC_ALL CANDIDATE_X25519_LADDER_255) in
  let layout t = fst(dest_imp(concl t)) in
  let guard = list_mk_conj(map layout [entry;stable;loop]) in
  let e,rest = CONJ_PAIR(ASSUME guard) in let k,l = CONJ_PAIR rest in
  let framed = BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ(MP stable k)(MP loop l))) in
  GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ (MP entry e) framed)));;

(* Decode the four actual five-limb coordinates in the two ladder slots. *)
let x25519_stack_residues = new_definition
 `x25519_stack_residues sp s = dalek_native_residues
    ((\i. read (memory :> bytes64(word_add sp (word(48+8*i)))) s),
     (\i. read (memory :> bytes64(word_add sp (word(128+8*i)))) s))`;;

let X25519_STACK_RESIDUES = prove
 (`!sp pq s. dalek_ladder_point sp 48 (FST pq) s /\ dalek_ladder_point sp 128 (SND pq) s
    ==> x25519_stack_residues sp s = dalek_native_residues pq`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_ladder_point;x25519_stack_residues;dalek_native_residues;
    dalek_projective_residues;dalek_field51_residue;dalek_field51_number;dalek_field51_value;
    dalek_point_x;dalek_point_z;FST;SND] THEN
  CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_X25519_RAW_255_RFC =
  let run=SPEC_ALL CANDIDATE_X25519_RAW_255 in let guard,ens=dest_imp(concl run) in
  let head,args=strip_comb ens in let s,arrived=dest_abs(el 2 args) in
  let witness=SPECL [`dalek_clamped_scalar seedvalue`;`raw:int256`] DALEK_NATIVE_RFC255_INITIAL in
  let machine=mk_eq(list_mk_comb(`x25519_stack_residues`,[`sp:int64`;s]),rhs(concl witness)) in
  let post=mk_abs(s,mk_conj(arrived,machine)) in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[hd args;el 1 args;post;el 3 args])),
    DISCH_TAC THEN ENSURES_POSTCONDITION_TAC (el 2 args) THEN BETA_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [GSYM witness] THEN
      MATCH_MP_TAC X25519_STACK_RESIDUES THEN
      RULE_ASSUM_TAC(REWRITE_RULE[dalek_loop_return;dalek_loop_state]) THEN ASM_MESON_TAC[];
      MATCH_MP_TAC run THEN ASM_REWRITE_TAC[]]));;

(* Projective coordinates of the selected X25519 result. The last clamped
   scalar bit is zero, so the RFC final swap retains the left point. *)
let x25519_projective = new_definition
 `x25519_projective (seed:int256) (peer:int256) =
    let u=(val peer MOD 2 EXP 255) MOD (2 EXP 255-19) in
    FST(dalek_ladder_trajectory (dalek_clamped_scalar seed) (dalek_rfc7748_step u) ((1,0),(u,1)) 255)`;;

let dalek_x25519_trajectory =
  `dalek_ladder_trajectory (dalek_clamped_scalar seedvalue) (dalek_native_step raw) (dalek_native_initial raw) 255`;;

let DALEK_X25519_FINAL_VALUES =
  let tr=dalek_x25519_trajectory in
  let prefix=SPEC `255` (MP (SPECL [`dalek_clamped_scalar seedvalue`;`raw:int256`;`dalek_native_initial raw`]
          DALEK_NATIVE_RFC_PREFIX) (CONJUNCT1(SPEC `raw:int256` DALEK_NATIVE_INITIAL))) in
  let rfc=SPECL [`dalek_clamped_scalar seedvalue`;`raw:int256`] DALEK_NATIVE_RFC255_INITIAL in
  GEN_ALL(prove(vsubst[tr,`pq:(num->int64)#(num->int64)`]
   `dalek_point_pair_valid pq /\
     (dalek_field51_residue(dalek_point_x(FST pq)),dalek_field51_residue(dalek_point_z(FST pq))) =
     x25519_projective seedvalue raw`,
    CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1 prefix);MP_TAC(AP_TERM `FST:(num#num)#(num#num)->num#num` rfc) THEN
       REWRITE_TAC[x25519_projective;dalek_native_residues;dalek_projective_residues;FST;LET_DEF;LET_END_DEF]]));;

let CANDIDATE_X25519_RAW_TO_AFFINE =
  let run=SPEC_ALL CANDIDATE_X25519_RAW_255 in let geom,ens=dest_imp(concl run) in
  let _,runargs=strip_comb ens in let state,mid=dest_abs(el 2 runargs) in let _,saved=dest_conj mid in
  let leaf=INST [`raw:int256`,`peer:int256`;dalek_x25519_trajectory,`pq:(num->int64)#(num->int64)`;
                 `output:int64`,`out:int64`] (SPEC_ALL CANDIDATE_X25519_FINAL_SELECT_POINT) in
  let leafguard,body=dest_imp(concl leaf) in let head,parts=strip_comb body in let _,arrived=dest_abs(el 2 parts) in
  let code=mk_comb(`\s. aligned_bytes_loaded s (word 0xb461b8) candidate_dalek_mul_mc`,state) in
  let post=mk_abs(state,list_mk_conj [arrived;saved;rhs(concl(BETA_CONV code))]) in
  let guard=mk_conj(geom,`dalek_x25519_bsl`) in
  let ready,branch=CONJ_PAIR(ASSUME guard) in
  let savecode=GENL [`s:armstate`;`a:int64`] (REWRITE_RULE[fst CANDIDATE_DALEK_CLAMP_EXEC]
     (SPECL [`s:armstate`;`a:int64`;`candidate_dalek_clamp_mc:byte list`] DALEK_CODE_AS_MEMORY)) in
  let continuation=prove(mk_imp(guard,list_mk_comb(head,[hd parts;el 2 runargs;post;el 3 parts])),
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[dalek_native_ladder_layout;dalek_loop_geometry;ALL;ALLPAIRS]) ASSUME_TAC) THEN
    REWRITE_TAC[dalek_loop_return;dalek_loop_state;dalek_loop_live;dalek_raw_return_frame;savecode;SOME_FLAGS] THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC leaf THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[dalek_loop_geometry;ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    REWRITE_TAC[dalek_loop_return;dalek_loop_state;dalek_loop_live;SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC DALEK_FINAL_SELECT_HEAD_EXEC "s1" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) in
  GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ (MP run ready) (MP continuation (ASSUME guard)))));;
