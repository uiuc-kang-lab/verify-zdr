(* These are the actual contiguous Dalek instruction image, selection mask
   and Edwards constants loaded by the fixed-base multiplication. *)
let noise_dh_fixed_regions =
 `[(word 0xb45384:int64,9464);(word 0x200510,16);(word 0xad4fc0,240);(word 0xb8d2dc,208)]`;;

let NOISE_DH_RESET_READ_RANGES = prove
 (`!ranges image s. (!p n. MEM (p,n) ranges ==> read(memory :> bytes(p,n)) s =
                                                read(memory :> bytes(p,n)) image)
    <=> ALL (\r. read(memory :> bytes r) s = read(memory :> bytes r) image) ranges`,
  REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM]);;

let NOISE_DH_RESET_LINKED_DOMAIN =
  let q=vsubst[noise_dh_fixed_regions,`ranges:(int64#num)list`]
    `!image. noise_writer_fixed_images image ==> !s.
      (noise_dh_reset_domain ranges image s <=> noise_writer_fixed_images s)` in
  prove(q,REWRITE_TAC[noise_dh_reset_domain;noise_dh_reset_regions;NOISE_DH_RESET_READ_RANGES;
    noise_writer_fixed_images;ALL;SHA_STREAM_CODE_IMAGE;fst CANDIDATE_SNOW_SET_EXEC;fst CANDIDATE_MEMCPY_EXEC] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let noise_dh_reset_linked_images theorem =
  let witness=SELECT_RULE CANDIDATE_NOISE_WRITER_FIXED_IMAGES_INHABITED in
  let image=rand(concl witness) in
  let domain=MP(SPEC image NOISE_DH_RESET_LINKED_DOMAIN) witness in
  let linked=INST[noise_dh_fixed_regions,`extra:(int64#num)list`;image,`image:armstate`] (SPEC_ALL theorem) in
  let images=CONJUNCTS(EQ_MP(SPEC image noise_writer_fixed_images) witness) in
  let actual=REWRITE_RULE(domain::noise_dh_reset_regions::images) linked in
  if can(find_term(aconv image))(concl actual) then failwith "unused reference image" else GEN_ALL actual;;

let CANDIDATE_DH_ADAPTER_RESET_LINKED_IMAGES =
  noise_dh_reset_linked_images CANDIDATE_DH_ADAPTER_RESET_FROM_FIXED_BASE;;

let CANDIDATE_DH_ADAPTER_RESET_SOME_LINKED_IMAGES =
  noise_dh_reset_linked_images CANDIDATE_DH_ADAPTER_RESET_SOME_RETURN;;
