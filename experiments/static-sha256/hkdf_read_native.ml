(* The reader makes exactly these three HMAC calls in this straight-line
   schedule. The contract supplies HMAC's value and frame at each call. *)
let candidate_read_hmac_slot = new_definition
 `candidate_read_hmac_slot (sp:int64) ck dst key data n ret <=>
     (dst = word_add sp (word 424) /\ key = ck /\ data = word_add sp (word 192) /\ n = 32 /\ ret = 232) \/
     (dst = word_add sp (word 464) /\ key = word_add sp (word 424) /\
      data = word_add sp (word 460) /\ n = 1 /\ ret = 264) \/
     (dst = word_add sp (word 384) /\ key = word_add sp (word 424) /\
      data = word_add sp (word 496) /\ n = 33 /\ ret = 308)`;;

let hkdf_read_schedule allowed =
  let local_frame = `MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [Q0;Q1] ,,
                     MAYCHANGE [memory :> bytes(sp,656)] ,, MAYCHANGE [events]` in
  let prk = `word(noise_hmac_sha256 k input):int256` in
  let first = vsubst [prk,`prk:int256`] `word(noise_hmac_sha256 prk [word 1]):int256` in
  let sub tm = vsubst [prk,`prk:int256`;first,`first:int256`] tm in
  let protected = `H s /\ read SP s = sp /\ read X22 s = adapter /\ read X29 s = word_add sp (word 560)` in
  let live extra = mk_abs(`s:armstate`,mk_conj(protected,sub extra)) in
  let val_hmac = prove
   (`!k msg. val(word(noise_hmac_sha256 k msg):int256) = noise_hmac_sha256 k msg`,
    SIMP_TAC[VAL_WORD;DIMINDEX_256;MOD_LT;NOISE_HMAC_SHA256_BOUND]) in
  let eqnum = prove
   (`!a s. read (memory :> bytes(a,32)) (s:armstate) = val(read (memory :> bytes256 a) s)`,
    REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV) in
  let one = CONV_RULE NUM_REDUCE_CONV (REWRITE_CONV[num_of_bytelist;VAL_WORD;DIMINDEX_8] `num_of_bytelist [word 1]`) in
  let finish = ASM_REWRITE_TAC[C_ARGUMENTS;one;WORD_REDUCE_CONV `val(word 1:byte)`;READ_MEMORY_BYTES_BYTES8;val_hmac;CANDIDATE_HKDF_EXPAND2_NUMBER;
                               noise_hkdf_sha256;LET_DEF;LET_END_DEF;FST;SND] THEN
               TRY(CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) in
  let apply th =
    MP_TAC (REWRITE_RULE (C_ARGUMENTS::candidate_compress_abi) th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ (fst CANDIDATE_READ_HKDF_EXEC) TRUTH] "s0" "s1" THEN finish in
  let local th =
    let below = prove(vsubst [rand(concl th),`C:armstate->armstate->bool`;local_frame,`large:armstate->armstate->bool`]
                        `(C:armstate->armstate->bool) subsumed large`, SUBSUMED_MAYCHANGE_TAC) in
    USE_THEN "stable" (fun stable -> apply(BETA_RULE(MATCH_MP CANDIDATE_HMAC_STABLE_FRAME_RULE
      (CONJ stable (CONJ below th))))) in
  let site th extra args = MP_TAC(SPECL args th) THEN
    (if extra then ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN local] else DISCH_THEN local) in
  let hmac args = USE_THEN "hmac" (fun h -> MP_TAC(SPECL (map sub args) h)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[candidate_read_hmac_slot;LENGTH;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;ARITH]; DISCH_THEN apply] in
  let join pc extra = ENSURES_SEQUENCE_TAC pc (live extra) THEN REWRITE_TAC[C_ARGUMENTS] THEN CONJ_TAC in
  prove
   (hkdf_schedule_frame `(sp:int64,656)` allowed (vsubst [mk_abs(`sp:int64`,local_frame),`local:int64->armstate->armstate->bool`]
   `!pc sp adapter ck k input scratch work obj H.
     (LENGTH input = 32 /\ nonoverlapping (word pc,2136) (sp,656) /\
      ALLPAIRS nonoverlapping [(word pc,2136);(sp,656)] [(scratch,work);(obj,105)]) /\
     (!s s'. H s /\ (local:int64->armstate->armstate->bool) sp s s' ==> H s') /\
     (!dst key data n ret h msg. candidate_read_hmac_slot sp ck dst key data n ret /\ LENGTH msg = n ==>
       ensures arm
        (\s. H s /\ read PC s = word(pc+3500) /\ read SP s = sp /\ read X30 s = word(pc+ret) /\
             C_ARGUMENTS [dst;adapter;key;data;word n] s /\
             read (memory :> bytes256 key) s = h /\ read (memory :> bytes(data,n)) s = num_of_bytelist msg)
        (\s. H s /\ read PC s = word(pc+ret) /\ read (memory :> bytes256 dst) s = word(noise_hmac_sha256 h msg))
        (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(dst,32);memory :> bytes(scratch,work);memory :> bytes(obj,105)]))
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_read_handshake_mc /\ read PC s = word(pc+208) /\ H s /\
            read SP s = sp /\ read X29 s = word_add sp (word 560) /\ read X22 s = adapter /\ read X20 s = ck /\
            read (memory :> bytes256 ck) s = k /\ read (memory :> bytes(word_add sp (word 192),32)) s = num_of_bytelist input)
       (\s. H s /\ read PC s = word(pc+308) /\ read SP s = sp /\
            read (memory :> bytes(word_add sp (word 464),32)) s = FST(noise_hkdf_sha256 k input) /\
            read (memory :> bytes(word_add sp (word 384),32)) s = SND(noise_hkdf_sha256 k input))
       (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,656);memory :> bytes(scratch,work);memory :> bytes(obj,105)])`),
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stable") (LABEL_TAC "hmac"))) THEN
    REWRITE_TAC (C_ARGUMENTS::candidate_compress_abi) THEN
    join `pc+3500`
     `read X30 s = word(pc+232) /\ C_ARGUMENTS [word_add sp (word 424);adapter;ck;word_add sp (word 192);word 32] s /\
      read (memory :> bytes256 ck) s = k /\ read (memory :> bytes(word_add sp (word 192),32)) s = num_of_bytelist input` THENL
     [site CANDIDATE_HKDF_READ_EXTRACT_CALL false [`pc:num`;`sp:int64`;`adapter:int64`;`ck:int64`];ALL_TAC] THEN
    join `pc+232` `read (memory :> bytes256(word_add sp (word 424))) s = prk` THENL
     [hmac [`word_add sp (word 424):int64`;`ck:int64`;`word_add sp (word 192):int64`;`32`;`232`;`k:int256`;`input:byte list`];ALL_TAC] THEN
    join `pc+3500`
     `read X30 s = word(pc+264) /\ C_ARGUMENTS [word_add sp (word 464);adapter;word_add sp (word 424);word_add sp (word 460);word 1] s /\
      read (memory :> bytes256(word_add sp (word 424))) s = prk /\ read (memory :> bytes8(word_add sp (word 460))) s = word 1` THENL
     [site CANDIDATE_HKDF_READ_EXPAND1_CALL true [`pc:num`;`sp:int64`;`adapter:int64`;prk];ALL_TAC] THEN
    join `pc+264`
     `read (memory :> bytes256(word_add sp (word 424))) s = prk /\ read (memory :> bytes256(word_add sp (word 464))) s = first` THENL
     [hmac [`word_add sp (word 464):int64`;`word_add sp (word 424):int64`;`word_add sp (word 460):int64`;`1`;`264`;`prk:int256`;`[word 1]:byte list`];ALL_TAC] THEN
    join `pc+3500`
     `read X30 s = word(pc+308) /\ C_ARGUMENTS [word_add sp (word 384);adapter;word_add sp (word 424);word_add sp (word 496);word 33] s /\
      read (memory :> bytes256(word_add sp (word 424))) s = prk /\ read (memory :> bytes256(word_add sp (word 464))) s = first /\
      read (memory :> bytes(word_add sp (word 496),33)) s = val first + 2 EXP 256 * 2` THENL
     [site CANDIDATE_HKDF_READ_EXPAND2_CALL true [`pc:num`;`sp:int64`;`adapter:int64`;prk;first];ALL_TAC] THEN
    hmac [`word_add sp (word 384):int64`;`word_add sp (word 424):int64`;`word_add sp (word 496):int64`;`33`;`308`;`prk:int256`;
          `APPEND (bytelist_of_num 32 (val(first:int256))) [word 2]`] THEN
    ASM_REWRITE_TAC[eqnum;val_hmac;noise_hkdf_sha256;LET_DEF;LET_END_DEF;FST;SND]);;

let CANDIDATE_HKDF_READ_SCHEDULE = hkdf_read_schedule `(sp:int64,656)`;;
(* The HMAC stack occupies the low 720 bytes. The handshake reader's
   656-byte caller frame starts immediately above it. *)
let candidate_hkdf_read_layout = new_definition
 (vsubst [candidate_hkdf_caller_regions,`regions:(int64#num)list`]
  `candidate_hkdf_read_layout (ms:int64) (receiver:int64) (obj:int64) (ck:int64) <=>
     aligned 16 ms /\ val ms + 1376 < 2 EXP 64 /\ val obj + 105 < 2 EXP 64 /\
     nonoverlapping (ms,1376) (obj,105) /\ nonoverlapping (ms,1376) (receiver,56) /\
     nonoverlapping (obj,105) (receiver,56) /\ nonoverlapping (ms,720) (ck,32) /\
     ALLPAIRS nonoverlapping [(ms,1376);(obj,105)] (CONS (word 0xb06660,2136) regions)`);;

let hkdf_read_native schedule_thm =
  let sp = `word_add ms (word 720):int64` in
  let norm = BETA_RULE o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) in
  let schedule = norm(INST
    [`0xb06660`,`pc:num`;sp,`sp:int64`;`receiver:int64`,`adapter:int64`;`ms:int64`,`scratch:int64`;`720`,`work:num`;
     `candidate_hkdf_hmac_domain receiver obj`,`H:armstate->bool`]
    (SPEC_ALL schedule_thm)) in
  let conditions,execution = dest_imp(concl schedule) in
  let stable = fst(dest_conj(snd(dest_conj conditions))) in
  let smaller = rator(rator(snd(dest_conj(fst(dest_imp(snd(strip_forall stable))))))) in
  let stack = [sp,`caller:int64`;`656`,`size:num`] in
  let larger = vsubst stack candidate_hkdf_caller_frame in
  let below = prove(vsubst [smaller,`C:armstate->armstate->bool`;larger,`outer:armstate->armstate->bool`]
                    `(C:armstate->armstate->bool) subsumed outer`,
                    REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC) in
  let persistent = INST stack (SPEC_ALL CANDIDATE_HKDF_CALLER_DOMAIN_STABLE) in
  let call = INST [`dst:int64`,`result:int64`;`h:int256`,`k:int256`;`word n:int64`,`len:int64`;
                   `word(0xb06660+ret):int64`,`lr:int64`] (SPEC_ALL CANDIDATE_HKDF_HMAC_NATIVE_CALL) in
  let values = map (fun n -> WORD_REDUCE_CONV(mk_comb(`val:int64->num`,mk_comb(`word:num->int64`,mk_small_numeral n))))
                   [1;32;33] in
  let geometry =
    ASM_REWRITE_TAC(values @ [ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS]) THEN
    CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
     (CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC) ORELSE
     (REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a+1376<b /\ j<=1376 ==> a+j<b`] THEN ASM_ARITH_TAC)) in
  let one_call = MP_TAC call THEN ANTS_TAC THENL [geometry; ASM_REWRITE_TAC values] in
  GEN_ALL(prove(mk_imp(`candidate_hkdf_read_layout ms receiver obj ck /\ LENGTH(input:byte list) = 32`,execution),
    REWRITE_TAC[candidate_hkdf_read_layout;ALL;ALLPAIRS] THEN STRIP_TAC THEN MATCH_MP_TAC schedule THEN
    CONJ_TAC THENL [geometry;ALL_TAC] THEN CONJ_TAC THENL
     [MP_TAC persistent THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN
      MP_TAC below THEN REWRITE_TAC[subsumed] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`dst:int64`;`key:int64`;`data:int64`;`n:num`;`ret:num`;`h:int256`;`msg:byte list`] THEN
      REWRITE_TAC[candidate_read_hmac_slot] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN2 STRIP_ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
      one_call]));;

let CANDIDATE_HKDF_READ_NATIVE = hkdf_read_native CANDIDATE_HKDF_READ_SCHEDULE;;
