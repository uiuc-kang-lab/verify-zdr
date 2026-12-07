(* The fixed-base implementation may read additional linked code and tables.
   Each range names immutable bytes in one reference machine state. The
   setter and its memcpy image are included for every call. *)
let noise_dh_reset_regions = new_definition
 `noise_dh_reset_regions (extra:(int64#num)list) =
    CONS (word 0xb41bd0,256) (CONS (word 0xb8d220,188) extra)`;;

let noise_dh_reset_domain = new_definition
 `noise_dh_reset_domain extra image s <=>
    !p n. MEM (p,n) (noise_dh_reset_regions extra)
          ==> read(memory :> bytes(p,n)) s = read(memory :> bytes(p,n)) image`;;

let noise_dh_reset_dirty = `[(ms:int64,4992);(obj:int64,64)]`;;

let noise_dh_reset_frame =
 `MAYCHANGE [SP;X18;X19;X20;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(ms,4992);memory :> bytes(obj,64)]`;;

let NOISE_DH_RESET_DOMAIN_STABLE =
  let domain=`noise_dh_reset_domain extra image` in
  let same=dalek_framed_read noise_dh_reset_frame [MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] noise_dh_reset_dirty
    `memory :> bytes(p:int64,n)` `n:num` in
  let guard=dalek_region_layout noise_dh_reset_dirty `noise_dh_reset_regions extra` in
  let wanted=vsubst[domain,`D:armstate->bool`;noise_dh_reset_frame,`R:armstate->armstate->bool`]
    `!s t:armstate. D s /\ R s t ==> D t` in
  GEN_ALL(prove(mk_imp(guard,wanted),REWRITE_TAC[noise_dh_reset_domain] THEN DISCH_THEN(fun layout->
    let facts=CONJUNCTS(REWRITE_RULE[ALLPAIRS;GSYM ALL_MEM] layout) in
    MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN DISCH_THEN(fun st->
    let old,action=CONJ_PAIR st in MAP_EVERY X_GEN_TAC [`p:int64`;`n:num`] THEN DISCH_THEN(fun member->
    let pair=`(p:int64,n:num)` in
    let disj th=MP(SPEC pair th) member in
    let stable=MP (REWRITE_RULE[ALL;ALLPAIRS] same) (CONJ (CONJ (disj(hd facts)) (disj(el 1 facts))) action) in
    ACCEPT_TAC(TRANS stable (MP (SPECL[`p:int64`;`n:num`] old) member)))))));;

let NOISE_DH_RESET_DOMAIN_IMAGES = prove
 (`!extra image. aligned_bytes_loaded image (word 0xb41bd0) candidate_snow_set_mc /\
                 aligned_bytes_loaded image (word 0xb8d220) candidate_memcpy_mc
    ==> !s. noise_dh_reset_domain extra image s
            ==> aligned_bytes_loaded s (word 0xb41bd0) candidate_snow_set_mc /\
                aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_dh_reset_domain;noise_dh_reset_regions;SHA_STREAM_CODE_IMAGE;
    fst CANDIDATE_SNOW_SET_EXEC;fst CANDIDATE_MEMCPY_EXEC;MEM] THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_THEN(fun ro->
    MP_TAC(SPECL[`word 0xb41bd0:int64`;`256`] ro) THEN MP_TAC(SPECL[`word 0xb8d220:int64`;`188`] ro) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]));;
