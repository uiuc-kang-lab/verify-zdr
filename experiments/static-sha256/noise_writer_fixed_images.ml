let noise_writer_snapshot name =
  let dir=Filename.dirname(Sys.getenv "ZDR_CAND_PUBLIC_ADAPTER_BIN") in
  define_word_list ("noise_writer_fixed_"^name)
    (term_of_bytes(load_file(Filename.concat dir ("writer_fixed_"^name^".bin"))));;
let noise_writer_fixed_text=noise_writer_snapshot "text";;
let noise_writer_fixed_choice=noise_writer_snapshot "choice";;
let noise_writer_fixed_tables=noise_writer_snapshot "tables";;
let noise_writer_fixed_memcpy_tail=noise_writer_snapshot "memcpy_tail";;

(* The linked setter and memcpy, the contiguous Dalek code region and the
   field-selection and basepoint constants are immutable through the writer.
   Each fixed-base call receives the same concrete code and table values. *)
let noise_writer_fixed_images = new_definition
 `noise_writer_fixed_images s <=>
   aligned_bytes_loaded s (word 0xb41bd0) candidate_snow_set_mc /\
   aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc /\
   read(memory :> bytes(word 0xb45384,9464)) s=num_of_bytelist noise_writer_fixed_text /\
   read(memory :> bytes(word 0x200510,16)) s=num_of_bytelist noise_writer_fixed_choice /\
   read(memory :> bytes(word 0xad4fc0,240)) s=num_of_bytelist noise_writer_fixed_tables /\
   read(memory :> bytes(word 0xb8d2dc,208)) s=num_of_bytelist noise_writer_fixed_memcpy_tail`;;
let noise_writer_fixed_regions =
 `[(word 0xb41bd0:int64,256);(word 0xb8d220,188);(word 0xb45384,9464);
   (word 0x200510,16);(word 0xad4fc0,240);(word 0xb8d2dc,208)]`;;
(* The 1,280-byte table copy reaches the part of memcpy beyond byte 188. *)
let NOISE_FIXED_MEMCPY_LOADED =
  let length mc=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc) in
  let prelen=length candidate_memcpy_mc and taillen=length noise_writer_fixed_memcpy_tail in
  let split=INST [`candidate_memcpy_mc:byte list`,`l1:byte list`] aligned_bytes_loaded_append in
  prove(`!s. noise_writer_fixed_images s
         ==> aligned_bytes_loaded s (word 0xb8d220)
                 (APPEND candidate_memcpy_mc noise_writer_fixed_memcpy_tail)`,
    REWRITE_TAC[noise_writer_fixed_images] THEN GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[MP split (prove(lhand(concl split),REWRITE_TAC[prelen] THEN CONV_TAC DIVIDES_CONV));prelen] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[SHA_STREAM_CODE_IMAGE;taillen] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV));;
let noise_writer_fixed_areas = `[(ms:int64,5504);(obj,64);(shaobj,105)]`;;
let noise_bind_fixed_images areas expected theorem =
  let bind t=vsubst[`noise_writer_fixed_images`,`D:armstate->bool`] t in
  let leaf=SPEC_ALL theorem in
  let antecedent,_=dest_imp(concl leaf) in
  let domain,rest=partition(fun t->is_forall t && vfree_in `D:armstate->bool` t) (conjuncts antecedent) in
  if length domain<>expected then failwith "writer fixed-image obligations" else
  let geometry=dalek_region_layout areas noise_writer_fixed_regions in
  let guard=list_mk_conj(geometry::map bind rest) in
  let facts=CONJUNCTS(ASSUME guard) in
  let stable t=
    let _,body=strip_forall t in
    let pre,_=dest_imp body in
    if not(is_conj pre) then prove(t,REWRITE_TAC[noise_writer_fixed_images] THEN MESON_TAC[]) else
    let frame=rator(rator(snd(dest_conj pre))) in
    let same=dalek_framed_read frame [SOME_FLAGS] areas `memory :> bytes(p:int64,n)` `n:num` in
    let images=[AEAD_FINAL_CODE_IMAGE `candidate_snow_set_mc:byte list` CANDIDATE_SNOW_SET_EXEC;
                AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC] in
    let keep pair=let p,n=dest_pair pair in MP_TAC(INST [p,`p:int64`;n,`n:num`] same) THEN
      ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC in
    let th=prove(mk_imp(geometry,t),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
      REWRITE_TAC(noise_writer_fixed_images::images) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      EVERY(map keep (dest_list noise_writer_fixed_regions)) THEN ASM_REWRITE_TAC[]) in
    MP th (hd facts) in
  let facts=map (stable o bind) domain @ facts in
  let rec rebuild t=if is_conj t then let a,b=dest_conj t in CONJ(rebuild a)(rebuild b)
    else let th=find(fun th->aconv(concl th)t) facts in EQ_MP(ALPHA(concl th)t) th in
  GEN_ALL(DISCH guard (MP (INST [`noise_writer_fixed_images`,`D:armstate->bool`] leaf) (rebuild(bind antecedent))));;
let noise_writer_bind_fixed_images = noise_bind_fixed_images noise_writer_fixed_areas 4;;
let CANDIDATE_NOISE_WRITER_PUBLIC_FIXED_IMAGES =
  noise_writer_bind_fixed_images CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_FIXED_BASE;;

let CANDIDATE_NOISE_WRITER_PRIVATE_FIXED_IMAGES =
  noise_writer_bind_fixed_images CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_FIXED_BASE;;
