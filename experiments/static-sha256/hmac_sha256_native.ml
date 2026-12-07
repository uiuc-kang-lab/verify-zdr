(* Executable bindings, the IV, and the boxed receiver field are read-only
   throughout both HMAC calls. Prove their invariance from the write frame. *)
let candidate_hmac_aggregate_frame =
  `MAYCHANGE [SP; X18; X19; X20; X21; X22; X23; X24; X29; X30] ,,
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [memory :> bytes(sp,192); memory :> bytes(asp,96);
              memory :> bytes(obj,105); memory :> bytes(ms,mn);
              memory :> bytes(result,32)]`;;

let candidate_hmac_readonly component length =
  let s = `s:armstate` and t = `t:armstate` in
  let read_at x = list_mk_icomb "read" [component;x] in
  let geometry = vsubst [length,`n:num`]
    `ALLPAIRS nonoverlapping [(sp,192);(asp,96);(obj,105);(ms,mn);(result,32)] [(p:int64,n)]` in
  let f = list_mk_comb(candidate_hmac_aggregate_frame,[s;t]) in
  GEN_ALL(prove(mk_imp(mk_conj(geometry,f),mk_eq(read_at t,read_at s)),
    REWRITE_TAC[ALL; ALLPAIRS] THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MAYCHANGE; SEQ_ID] THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC));;

let CANDIDATE_HMAC_RO_CODE = candidate_hmac_readonly `memory :> bytelist(p:int64,n)` `n:num`;;
let CANDIDATE_HMAC_RO64 = candidate_hmac_readonly `memory :> bytes64(p:int64)` `8`;;
let CANDIDATE_HMAC_RO128 = candidate_hmac_readonly `memory :> bytes128(p:int64)` `16`;;

let candidate_hmac_domain = new_definition
 `candidate_hmac_domain receiver obj programs s <=>
    (!p mc. MEM (p,mc) programs ==> aligned_bytes_loaded s p mc) /\
    read (memory :> bytes64(word_add receiver (word 32))) s = obj /\
    read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
    read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f`;;

let CANDIDATE_HMAC_DOMAIN_STABLE =
  let inst = vsubst [candidate_hmac_aggregate_frame,`frame:armstate->armstate->bool`] in
  let ro w = INST [w,`p:int64`] o SPEC_ALL in
  let point th p =
    MP_TAC (ro p th) THEN ANTS_TAC THENL
     [REWRITE_TAC[ALL;ALLPAIRS] THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] in
  prove
   (list_mk_forall ([`sp:int64`;`asp:int64`;`obj:int64`;`ms:int64`;`mn:num`;
                     `result:int64`;`receiver:int64`;`programs:(int64#(byte list))list`], inst
    `(!p mc. MEM (p,mc) programs ==>
       ALLPAIRS nonoverlapping [(sp,192);(asp,96);(obj,105);(ms,mn);(result,32)] [(p,LENGTH mc)]) /\
     ALLPAIRS nonoverlapping [(sp,192);(asp,96);(obj,105);(ms,mn);(result,32)]
       [(word_add receiver (word 32),8);(word 0x202d18,16);(word 0x202d28,16)]
     ==> !s t. candidate_hmac_domain receiver obj programs s /\ frame s t
               ==> candidate_hmac_domain receiver obj programs t`),
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;candidate_hmac_domain] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ranges") STRIP_ASSUME_TAC) THEN
    MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "loaded") STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`p:int64`;`mc:byte list`] THEN DISCH_TAC THEN
      USE_THEN "loaded" (fun th -> FIRST_ASSUM(fun member ->
        MATCH_MP_TAC(SPEC `t:armstate` (MATCH_MP
          (MATCH_MP aligned_bytes_loaded_update (REFL `LENGTH(mc:byte list)`))
          (MP (SPECL [`p:int64`;`mc:byte list`] th) member))))) THEN
      MATCH_MP_TAC(INST [`LENGTH(mc:byte list)`,`n:num`] (SPEC_ALL CANDIDATE_HMAC_RO_CODE)) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ALL;ALLPAIRS] THEN USE_THEN "ranges" (fun ranges ->
          FIRST_ASSUM (ACCEPT_TAC o MP (SPECL [`p:int64`;`mc:byte list`] ranges)));
        FIRST_ASSUM ACCEPT_TAC];
      point CANDIDATE_HMAC_RO64 `word_add receiver (word 32):int64`;
      point CANDIDATE_HMAC_RO128 `word 0x202d18:int64`;
      point CANDIDATE_HMAC_RO128 `word 0x202d28:int64`]);;

(* Bind the persistent domain to read-only machine bytes and two fixed IV
   words. Extra programs supply the directly linked SHA and libc routines. *)
let CANDIDATE_SHA256_HMAC_FIXED_DOMAIN =
  let programs = `CONS (word 0xb0ec5c:int64,candidate_hash_mc)
                   (CONS (word 0xb4282c:int64,sha256_reset_mc) extra)` in
  let domain = vsubst [programs,`programs:(int64#(byte list))list`]
    `candidate_hmac_domain receiver obj programs` in
  let hmac = INST [domain,`D:armstate->bool`] (SPEC_ALL CANDIDATE_SHA256_HMAC_SUBROUTINE) in
  let stable = INST [programs,`programs:(int64#(byte list))list`] (SPEC_ALL CANDIDATE_HMAC_DOMAIN_STABLE) in
  let hypotheses,conclusion = dest_imp(concl hmac) in
  let geometry,after_geometry = dest_conj hypotheses in
  let _,after_bindings = dest_conj after_geometry in
  let _,methods = dest_conj after_bindings in
  let readonly,_ = dest_imp(concl stable) in
  GEN_ALL(prove(mk_imp(list_mk_conj [geometry;readonly;methods],conclusion),
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "readonly") ASSUME_TAC)) THEN
    MATCH_MP_TAC hmac THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[candidate_hmac_domain] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "loaded") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN USE_THEN "loaded" MATCH_MP_TAC THEN REWRITE_TAC[MEM];
      USE_THEN "readonly" (ACCEPT_TAC o MP stable)]));;

(* ms is the bottom of 720 bytes of native stack: 432 bytes for SHA
   methods and compression, then 96 for the adapter and 192 for HMAC. *)
let candidate_linked_programs =
  `[(word 0xb42750:int64,sha_input_mc);(word 0xb42850:int64,sha_result_mc);
    (word 0xb8d220:int64,candidate_memcpy_mc);(word 0xb8d3b0:int64,candidate_memset_mc);
    (word 0xb4787c:int64,candidate_compress_mc)]`;;

let candidate_linked_layout =
  `aligned 16 (ms:int64) /\ val ms + 720 < 2 EXP 64 /\
   val obj + 105 < 2 EXP 64 /\ val (len:int64) < 2 EXP 63 /\ val data + val (len:int64) < 2 EXP 64 /\
   ALLPAIRS nonoverlapping [(ms,720);(obj,105);(result,32)]
    [(word 0xb0740c,284);(word 0xb0ec5c,272);(word 0xb4153c,24);(word 0xb4282c,36);
     (word 0xb42750,220);(word 0xb42850,492);(word 0xb8d220,188);(word 0xb8d3b0,128);
     (word 0xb4787c,7880);(word 0x202d18,16);(word 0x202d28,16)] /\
   ALLPAIRS nonoverlapping [(ms,720)]
    [(obj,105);(result,32);(receiver,56);(key,32);(data,val len)] /\
   ALLPAIRS nonoverlapping [(obj,105)] [(receiver,56);(result,32);(data,val len)] /\
   nonoverlapping (result,32) (receiver,56)`;;

let CANDIDATE_HMAC_LINKED_CALLS =
  let expand = prove
   (`!P (a:A) (b:B) rest.
      (!p mc. MEM (p,mc) (CONS (a,b) rest) ==> P p mc) <=>
      P a b /\ (!p mc. MEM (p,mc) rest ==> P p mc)`,
    REWRITE_TAC[MEM;PAIR_EQ] THEN MESON_TAC[]) in
  let lens = map (fun mc -> CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:(byte list)->num` mc))
    [candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;candidate_memcpy_mc;
     candidate_memset_mc;candidate_compress_mc] in
  let at = CONV_RULE(DEPTH_CONV WORD_ADD_CONV) o REWRITE_RULE[GSYM WORD_ADD_ASSOC] in
  let fixed = at (REWRITE_RULE (candidate_hmac_domain::expand::MEM::lens)
    (INST [candidate_linked_programs,`extra:(int64#(byte list))list`; `432`,`mn:num`;
           `word_add ms (word 432):int64`,`asp:int64`; `word_add ms (word 528):int64`,`sp:int64`]
      (SPEC_ALL CANDIDATE_SHA256_HMAC_FIXED_DOMAIN))) in
  let guard,conclusion = dest_imp(concl fixed) in
  let _,after_geometry = dest_conj guard in
  let _,methods = dest_conj after_geometry in
  let input,result = dest_conj methods in
  GEN_ALL(prove(mk_imp(list_mk_conj[candidate_linked_layout;input;result],conclusion),
    REWRITE_TAC[ALLPAIRS;ALL] THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC fixed THEN REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
     (REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC))));;
(* Instantiate the concrete method contracts on exactly four input slices and
   two result calls. ms+432 is the adapter SP at each such call. *)
let CANDIDATE_SHA256_HMAC_NATIVE =
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let at = CONV_RULE(DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_ADD_CONV)) o REWRITE_RULE[GSYM WORD_ADD_ASSOC] in
  let geometry =
    ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE
     (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV) in
  let call th =
    MP_TAC th THEN ANTS_TAC THENL
     [geometry;
      DISCH_THEN(fun returned ->
        let pre,post,frame = match snd(strip_comb(concl returned)) with
          [_;pre;post;frame] -> pre,post,frame | _ -> failwith "expected SHA method ensures" in
        MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
         [REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC;
          MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN
          BETA_TAC THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ACCEPT_TAC returned]])] in
  let input = at(INST
    [`0xb42750`,`pc:num`; `word_add ms (word 384):int64`,`sp:int64`;
     `word_add ms (word 208):int64`,`area:int64`; `n:int64`,`len:int64`; `ret:int64`,`lr:int64`]
    (SPEC_ALL CANDIDATE_SHA_INPUT_EMPTY_SUBROUTINE)) in
  let result = at(INST
    [`0xb42850`,`pc:num`; `word_add ms (word 176):int64`,`sp:int64`; `ms:int64`,`cs:int64`;
     `word_add ms (word 432):int64`,`out:int64`; `word 0xb0eccc:int64`,`lr:int64`]
    (SPEC_ALL SHA_RESULT_SUBROUTINE)) in
  let linked = SPEC_ALL CANDIDATE_HMAC_LINKED_CALLS in
  let guard,goal = dest_imp(concl linked) in
  let layout,_ = dest_conj guard in
  GEN_ALL(prove(mk_imp(layout,goal),
    DISCH_TAC THEN MATCH_MP_TAC linked THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL;ALLPAIRS]) THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`src:int64`;`n:int64`;`ret:int64`] THEN STRIP_TAC THEN call input;
      call result]));;
