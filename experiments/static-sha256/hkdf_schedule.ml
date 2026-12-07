(* The writer makes exactly these three HMAC calls in this straight-line
   schedule. The contract supplies HMAC's value and frame at each call. *)
let candidate_write_hmac_slot = new_definition
 `candidate_write_hmac_slot (sp:int64) ck dst key data n ret <=>
     (dst = word_add sp (word 224) /\ key = ck /\ data = word_add sp (word 64) /\ n = 32 /\ ret = 228) \/
     (dst = word_add sp (word 256) /\ key = word_add sp (word 224) /\
      data = word_add sp (word 288) /\ n = 1 /\ ret = 260) \/
     (dst = word_add sp (word 128) /\ key = word_add sp (word 224) /\
      data = word_add sp (word 160) /\ n = 33 /\ ret = 308)`;;

let CANDIDATE_HKDF_EXPAND2_NUMBER = prove
 (`!x:int256. num_of_bytelist(APPEND (bytelist_of_num 32 (val x)) [word 2]) = val x + 2 EXP 256 * 2`,
  GEN_TAC THEN REWRITE_TAC[SHA256_BYTELIST_APPEND;NUM_OF_BYTELIST_OF_NUM;LENGTH_BYTELIST_OF_NUM;num_of_bytelist;
     VAL_WORD;DIMINDEX_8;ARITH_RULE `256 EXP 32 = 2 EXP 256`;GSYM DIMINDEX_256;VAL_MOD_REFL] THEN REWRITE_TAC[DIMINDEX_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* Replace only the caller-stack region in the conclusion's write frame.
   All native HMAC preconditions and each intermediate call frame are shared. *)
let hkdf_schedule_frame original allowed statement =
  let vars,body=strip_forall statement in
  let guard,execution=dest_imp body in
  let call,frame=dest_comb execution in
  list_mk_forall(vars,mk_imp(guard,mk_comb(call,subst[allowed,original] frame)));;

let hkdf_write_schedule ?(keep_x24=false) ?(expand2=CANDIDATE_HKDF_WRITE_EXPAND2_CALL) allowed =
  let keep p=if keep_x24 then mk_conj(p,`read X24 s=word_add sp (word 160)`) else p in
  let postcondition st=
    if not keep_x24 then st else
    let vs,b=strip_forall st in let guard,e=dest_imp b in let h,a=strip_comb e in
    let s,p=dest_abs(el 2 a) in
    list_mk_forall(vs,mk_imp(guard,list_mk_comb(h,[hd a;el 1 a;mk_abs(s,keep p);el 3 a]))) in
  let local_frame = `MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X24;X30] ,, MAYCHANGE [Q0;Q1] ,,
                     MAYCHANGE [memory :> bytes(sp,400)] ,, MAYCHANGE [events]` in
  let prk = `word(noise_hmac_sha256 k input):int256` in
  let first = vsubst [prk,`prk:int256`] `word(noise_hmac_sha256 prk [word 1]):int256` in
  let sub tm = vsubst [prk,`prk:int256`;first,`first:int256`] tm in
  let protected = `H s /\ read SP s = sp /\ read X21 s = adapter /\ read X29 s = word_add sp (word 304)` in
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
    ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ (fst CANDIDATE_WRITE_HKDF_EXEC) TRUTH] "s0" "s1" THEN finish in
  let local th =
    let below = prove(vsubst [rand(concl th),`C:armstate->armstate->bool`;local_frame,`large:armstate->armstate->bool`]
                        `(C:armstate->armstate->bool) subsumed large`, SUBSUMED_MAYCHANGE_TAC) in
    USE_THEN "stable" (fun stable -> apply(BETA_RULE(MATCH_MP CANDIDATE_HMAC_STABLE_FRAME_RULE
      (CONJ stable (CONJ below th))))) in
  let site th extra args = MP_TAC(SPECL args th) THEN
    (if extra then ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN local] else DISCH_THEN local) in
  let hmac args = USE_THEN "hmac" (fun h -> MP_TAC(SPECL (map sub args) h)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[candidate_write_hmac_slot;LENGTH;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;ARITH]; DISCH_THEN apply] in
  let join pc extra = ENSURES_SEQUENCE_TAC pc (live extra) THEN REWRITE_TAC[C_ARGUMENTS] THEN CONJ_TAC in
  prove
   (postcondition(hkdf_schedule_frame `(sp:int64,400)` allowed (vsubst [mk_abs(`sp:int64`,local_frame),`local:int64->armstate->armstate->bool`]
   `!pc sp adapter ck k input scratch work obj H.
     (LENGTH input = 32 /\ nonoverlapping (word pc,1364) (sp,400) /\
      ALLPAIRS nonoverlapping [(word pc,1364);(sp,400)] [(scratch,work);(obj,105)]) /\
     (!s s'. H s /\ (local:int64->armstate->armstate->bool) sp s s' ==> H s') /\
     (!dst key data n ret h msg. candidate_write_hmac_slot sp ck dst key data n ret /\ LENGTH msg = n ==>
       ensures arm
        (\s. H s /\ read PC s = word(pc+1364) /\ read SP s = sp /\ read X30 s = word(pc+ret) /\
             C_ARGUMENTS [dst;adapter;key;data;word n] s /\
             read (memory :> bytes256 key) s = h /\ read (memory :> bytes(data,n)) s = num_of_bytelist msg)
        (\s. H s /\ read PC s = word(pc+ret) /\ read (memory :> bytes256 dst) s = word(noise_hmac_sha256 h msg))
        (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(dst,32);memory :> bytes(scratch,work);memory :> bytes(obj,105)]))
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_write_handshake_mc /\ read PC s = word(pc+204) /\ H s /\
            read SP s = sp /\ read X29 s = word_add sp (word 304) /\ read X21 s = adapter /\ read X19 s = ck /\
            read (memory :> bytes256 ck) s = k /\ read (memory :> bytes(word_add sp (word 64),32)) s = num_of_bytelist input)
       (\s. H s /\ read PC s = word(pc+308) /\ read SP s = sp /\
            read (memory :> bytes(word_add sp (word 256),32)) s = FST(noise_hkdf_sha256 k input) /\
            read (memory :> bytes(word_add sp (word 128),32)) s = SND(noise_hkdf_sha256 k input))
       (MAYCHANGE [X18;X24;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,400);memory :> bytes(scratch,work);memory :> bytes(obj,105)])`)),
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stable") (LABEL_TAC "hmac"))) THEN
    REWRITE_TAC (C_ARGUMENTS::candidate_compress_abi) THEN
    join `pc+1364`
     `read X30 s = word(pc+228) /\ C_ARGUMENTS [word_add sp (word 224);adapter;ck;word_add sp (word 64);word 32] s /\
      read (memory :> bytes256 ck) s = k /\ read (memory :> bytes(word_add sp (word 64),32)) s = num_of_bytelist input` THENL
     [site CANDIDATE_HKDF_WRITE_EXTRACT_CALL false [`pc:num`;`sp:int64`;`adapter:int64`;`ck:int64`];ALL_TAC] THEN
    join `pc+228` `read (memory :> bytes256(word_add sp (word 224))) s = prk` THENL
     [hmac [`word_add sp (word 224):int64`;`ck:int64`;`word_add sp (word 64):int64`;`32`;`228`;`k:int256`;`input:byte list`];ALL_TAC] THEN
    join `pc+1364`
     `read X30 s = word(pc+260) /\ C_ARGUMENTS [word_add sp (word 256);adapter;word_add sp (word 224);word_add sp (word 288);word 1] s /\
      read (memory :> bytes256(word_add sp (word 224))) s = prk /\ read (memory :> bytes8(word_add sp (word 288))) s = word 1` THENL
     [site CANDIDATE_HKDF_WRITE_EXPAND1_CALL true [`pc:num`;`sp:int64`;`adapter:int64`;prk];ALL_TAC] THEN
    join `pc+260`
     `read (memory :> bytes256(word_add sp (word 224))) s = prk /\ read (memory :> bytes256(word_add sp (word 256))) s = first` THENL
     [hmac [`word_add sp (word 256):int64`;`word_add sp (word 224):int64`;`word_add sp (word 288):int64`;`1`;`260`;`prk:int256`;`[word 1]:byte list`];ALL_TAC] THEN
    join `pc+1364`
     (keep `read X30 s = word(pc+308) /\ C_ARGUMENTS [word_add sp (word 128);adapter;word_add sp (word 224);word_add sp (word 160);word 33] s /\
      read (memory :> bytes256(word_add sp (word 224))) s = prk /\ read (memory :> bytes256(word_add sp (word 256))) s = first /\
      read (memory :> bytes(word_add sp (word 160),33)) s = val first + 2 EXP 256 * 2`) THENL
     [site expand2 true [`pc:num`;`sp:int64`;`adapter:int64`;prk;first];ALL_TAC] THEN
    hmac [`word_add sp (word 128):int64`;`word_add sp (word 224):int64`;`word_add sp (word 160):int64`;`33`;`308`;`prk:int256`;
          `APPEND (bytelist_of_num 32 (val(first:int256))) [word 2]`] THEN
    ASM_REWRITE_TAC[eqnum;val_hmac;noise_hkdf_sha256;LET_DEF;LET_END_DEF;FST;SND]);;

let CANDIDATE_HKDF_WRITE_SCHEDULE = hkdf_write_schedule `(sp:int64,400)`;;
