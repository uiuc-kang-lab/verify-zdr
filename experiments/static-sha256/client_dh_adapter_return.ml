(* The adapter still needs its receiver, setter address and frame pointer
   after the variable-base multiplication. Retain the raw wrapper's restored
   callee-saved registers across Snow's output copy and return. *)
let CLIENT_NOISE_SNOW_DH_RETURN_WITH_BANK =
  let guard,run=dest_imp(concl(SPEC_ALL CLIENT_SNOW_DH_COMPLETE_RETURN)) in
  let bank=mk_abs(`s:armstate`,list_mk_conj(map (fun i->parse_term(Printf.sprintf "read X%d s=r%d" i i)) (21--28))) in
  let stable=vsubst[bank,`bank:armstate->bool`;rand run,`action:armstate->armstate->bool`]
    `!s t:armstate. bank s /\ action s t ==> bank t` in
  let carried=prove(stable,BETA_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN ASM_REWRITE_TAC[]) in
  GEN_ALL(DISCH guard (BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT
    (CONJ carried (MP(SPEC_ALL CLIENT_SNOW_DH_COMPLETE_RETURN)(ASSUME guard))))));;

let CLIENT_SNOW_DH_RFC7748_ABI =
  client_noise_dh_join_entry (client_noise_dh_raw_return_with CLIENT_NOISE_SNOW_DH_RETURN_WITH_BANK CLIENT_X25519_RFC7748);;

(* Work is the bottom of the affine inversion scratch. Both ladder stacks
   and Snow's copies lie in the following 1,776 bytes. Only the 32-byte
   contribution is written above the adapter's SP. *)
let client_noise_dh_native_stack =
 [`word_add work (word 1040):int64`,`asp:int64`;
  `word_add work (word 1248):int64`,`sp:int64`;
  `word_add work (word 1232):int64`,`bb:int64`;
  `word_add work (word 144):int64`,`low:int64`;
  `word_add work (word 1648):int64`,`snowsp:int64`;
  `word_add work (word 1808):int64`,`out:int64`;
  `word(0x513550+136):int64`,`caller_lr:int64`];;
let client_noise_dh_native_frame =
 `MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
   MAYCHANGE [memory :> bytes(work,1776);memory :> bytes(word_add work (word 1808),32)]`;;
let CLIENT_SNOW_DH_ADAPTER_ABI =
  let th=INST client_noise_dh_native_stack (SPEC_ALL CLIENT_SNOW_DH_RFC7748_ABI) in
  let guard,g=dest_imp(concl th) in let h,args=strip_comb g in
  let [step;pre;post;frame]=args in
  let saved=["caller_fp",`X29`;"caller_r19",`X19`;"caller_r20",`X20`] @
    map(fun i->"r"^string_of_int i,parse_term("X"^string_of_int i)) (21--28) in
  let hide pred=let s,b=dest_abs pred in
    let reads=map (fun (_,r)->list_mk_icomb "read" [r;s]) saved in
    mk_abs(s,list_mk_conj(filter(fun t->not(is_eq t && mem(lhs t)reads))(conjuncts b))) in
  let abi=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let defs=dalek_full_loop_frame::dalek_loop_caller_frame::abi in
  let goal=mk_imp(guard,list_mk_comb(h,[step;hide pre;hide post;client_noise_dh_native_frame])) in
  GEN_ALL(prove(goal,DISCH_TAC THEN REWRITE_TAC abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,r)->ENSURES_PRESERVED_TAC name r) saved THEN
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN BETA_TAC THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
     [REWRITE_TAC(defs @ [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SUBSUMED_MAYCHANGE_TAC;
      ACCEPT_TAC(MP th (ASSUME guard))]));;

(* The real vtable call leaves the raw RFC 7748 result between the adapter's
   scalar and saved registers. Snow returns 255 for every computed point. *)
let CLIENT_DH_ADAPTER_RFC7748_CONTRIBUTION =
  let asp=`word_add work (word 1776):int64` in
  let first=SPECL[`0x513550`;asp;`obj:int64`;`peerbuf:int64`] CLIENT_DH_ADAPTER_CALL in
  let method_=SPEC_ALL CLIENT_SNOW_DH_ADAPTER_ABI in
  let g1,e=dest_imp(concl first) and g2,_=dest_imp(concl method_) in
  let h,a=strip_comb e in let s,p=dest_abs(el 1 a) in
  let slots=vsubst[asp,`sp:int64`]client_noise_dh_adapter_slots in
  let bank=`read X19 s=tagged /\ read X21 s=obj /\ read X23 s=word 0x514258 /\
           read X29 s=word_add work (word 1840)` in
  let pre=mk_abs(s,list_mk_conj[p;bank;slots;`client_noise_snow_dalek_domain s /\
    read(memory :> bytes256 obj) s=seedvalue /\ read(memory :> bytes256 peerbuf) s=raw`]) in
  let post=mk_abs(s,list_mk_conj[bank;slots;`read PC s=word(0x513550+136) /\
    read SP s=word_add work (word 1776) /\ read X0 s=word 255 /\
    noise_dh_lanes (word_add work (word 1808)) (word(x25519_rfc7748_value seedvalue raw)) s`]) in
  let areas=`[(work:int64,1776);(word_add work (word 1808),32)]` in
  let layout=dalek_region_layout areas
    (mk_cons(mk_pair(`word 0x513550:int64`,`476`)) client_noise_snow_regions) in
  let extra=`ALLPAIRS nonoverlapping [(word_add work (word 1808):int64,32)] [(obj,32);(peerbuf,32)]` in
  let goal=mk_imp(list_mk_conj[g1;g2;layout;extra],list_mk_comb(h,[hd a;pre;post;client_noise_dh_native_frame])) in
  let images=map client_noise_snow_image_read [client_dh_adapter_mc;candidate_dalek_clamp_mc;client_dalek_mul_mc;
    client_dalek_nth_mc;candidate_dalek_black_box_mc;client_dalek_differential_mc;candidate_dalek_pow2k_mc;
    candidate_dalek_fieldmul_mc;candidate_dalek_pow22501_mc;candidate_dalek_affine_mc;client_snow_dh_mc;client_mont_zeroize_mc] in
  let rules=images @ [client_noise_snow_dalek_domain;client_dalek_differential_code;client_dalek_inversion_code;DALEK_FIELD51_AT_COMPONENTS;
    NOISE_DH_LANES;C_ARGUMENTS;ALL;ALLPAIRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC CLIENT_DH_ADAPTER_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x513550) client_dh_adapter_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN invoke "s1" first THEN invoke "s2" method_ THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

(* The fixed-base implementation may read additional linked code and tables.
   Each range names immutable bytes in one reference machine state. The
   setter and its memcpy image are included for every call. *)
let client_noise_dh_reset_regions = new_definition
 `client_noise_dh_reset_regions (extra:(int64#num)list) =
    CONS (word 0x514258,256) (CONS (word 0x56c2f0,188) extra)`;;

let client_noise_dh_reset_domain = new_definition
 `client_noise_dh_reset_domain extra image s <=>
    !p n. MEM (p,n) (client_noise_dh_reset_regions extra)
          ==> read(memory :> bytes(p,n)) s = read(memory :> bytes(p,n)) image`;;

let client_noise_dh_reset_dirty = `[(ms:int64,4992);(obj:int64,64)]`;;

let client_noise_dh_reset_frame =
 `MAYCHANGE [SP;X18;X19;X20;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(ms,4992);memory :> bytes(obj,64)]`;;

let CLIENT_NOISE_DH_RESET_DOMAIN_STABLE =
  let domain=`client_noise_dh_reset_domain extra image` in
  let same=dalek_framed_read client_noise_dh_reset_frame [MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] client_noise_dh_reset_dirty
    `memory :> bytes(p:int64,n)` `n:num` in
  let guard=dalek_region_layout client_noise_dh_reset_dirty `client_noise_dh_reset_regions extra` in
  let wanted=vsubst[domain,`D:armstate->bool`;client_noise_dh_reset_frame,`R:armstate->armstate->bool`]
    `!s t:armstate. D s /\ R s t ==> D t` in
  GEN_ALL(prove(mk_imp(guard,wanted),REWRITE_TAC[client_noise_dh_reset_domain] THEN DISCH_THEN(fun layout->
    let facts=CONJUNCTS(REWRITE_RULE[ALLPAIRS;GSYM ALL_MEM] layout) in
    MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN DISCH_THEN(fun st->
    let old,action=CONJ_PAIR st in MAP_EVERY X_GEN_TAC [`p:int64`;`n:num`] THEN DISCH_THEN(fun member->
    let pair=`(p:int64,n:num)` in
    let disj th=MP(SPEC pair th) member in
    let stable=MP (REWRITE_RULE[ALL;ALLPAIRS] same) (CONJ (CONJ (disj(hd facts)) (disj(el 1 facts))) action) in
    ACCEPT_TAC(TRANS stable (MP (SPECL[`p:int64`;`n:num`] old) member)))))));;

let CLIENT_NOISE_DH_RESET_DOMAIN_IMAGES = prove
 (`!extra image. aligned_bytes_loaded image (word 0x514258) client_snow_set_mc /\
                 aligned_bytes_loaded image (word 0x56c2f0) candidate_memcpy_mc
    ==> !s. client_noise_dh_reset_domain extra image s
            ==> aligned_bytes_loaded s (word 0x514258) client_snow_set_mc /\
                aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[client_noise_dh_reset_domain;client_noise_dh_reset_regions;SHA_STREAM_CODE_IMAGE;
    fst CLIENT_SNOW_SET_EXEC;fst CANDIDATE_MEMCPY_EXEC;MEM] THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_THEN(fun ro->
    MP_TAC(SPECL[`word 0x514258:int64`;`256`] ro) THEN MP_TAC(SPECL[`word 0x56c2f0:int64`;`188`] ro) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]));;

(* Snow returns 255 after writing its 32-byte contribution. The adapter then
   installs the zero private key through the same real fixed-base setter.
   Its two stack temporaries and seven caller-save slots lie above that call. *)
let CLIENT_DH_ADAPTER_RESET_FROM_FIXED_BASE =
  let asp=`word_add ms (word 4992):int64` and source=`word 0x22e340:int64` in
  let domain=`client_noise_dh_reset_domain extra image` in
  let setup=REWRITE_RULE[EQ_REFL](SPECL[`0x513550`;`obj:int64`] CLIENT_DH_ADAPTER_RESET) in
  let set=INST[domain,`D:armstate->bool`;source,`src:int64`;`word 0:int256`,`scalar:int256`;
    `word(0x513550+164):int64`,`ret:int64`] (SPEC_ALL CLIENT_SNOW_SET_FROM_FIXED_BASE) in
  let guards,body=dest_imp(concl set) in
  let _,remaining=dest_conj guards in let _,tail=dest_conj remaining in
  let leaf,layout=dest_conj tail in
  let image_loaded=`aligned_bytes_loaded image (word 0x514258) client_snow_set_mc /\
                    aligned_bytes_loaded image (word 0x56c2f0) candidate_memcpy_mc` in
  let ro=dalek_region_layout client_noise_dh_reset_dirty `client_noise_dh_reset_regions extra` in
  let geometry=`nonoverlapping (ms:int64,5120) (obj:int64,64) /\
     ALLPAIRS nonoverlapping [(ms,4992);(obj,64)] [(word 0x513550,476);(word 0x22e340,32)]` in
  let guard=list_mk_conj[leaf;layout;ro;image_loaded;geometry] in
  let conditions=ASSUME guard in let fx,x=CONJ_PAIR conditions in let lay,x=CONJ_PAIR x in
  let reg,x=CONJ_PAIR x in let images,_=CONJ_PAIR x in
  let stable=MP (SPEC_ALL CLIENT_NOISE_DH_RESET_DOMAIN_STABLE) reg in
  let big=client_noise_dh_reset_frame in
  let subset frame=prove(list_mk_icomb "subsumed" [frame;big],
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
                MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC) in
  let narrow=`MAYCHANGE [SP;X18;X19;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [memory :> bytes(ms,4992);memory :> bytes(obj,64)]` in
  let shrink=prove(`!D F C. (!s t:armstate. D s /\ F s t ==> D t) /\ C subsumed F
               ==> (!s t. D s /\ C s t ==> D t)`,REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  let small= MATCH_MP shrink (CONJ stable (subset narrow)) in
  let imgs=MP(SPECL[`extra:(int64#num)list`;`image:armstate`] CLIENT_NOISE_DH_RESET_DOMAIN_IMAGES) images in
  let native=MP set (CONJ small (CONJ imgs (CONJ fx lay))) in
  let protect th=BETA_RULE(MATCH_MP CANDIDATE_DOMAIN_FRAME_RULE (CONJ stable (CONJ (subset(rand(concl th))) th))) in
  let s=`s:armstate` in
  let saved=vsubst[asp,`sp:int64`] client_noise_dh_adapter_slots in
  let live=vsubst[asp,`asp:int64`] `aligned_bytes_loaded s (word 0x513550) client_dh_adapter_mc /\
     read SP s=asp /\ read X19 s=out /\ read X21 s=obj /\ read X23 s=word 0x514258 /\
     read X29 s=fp /\ noise_dh_lanes (word_add asp (word 32)) shared s` in
  let common=list_mk_conj[live;saved;mk_comb(domain,s)] in
  let pre=list_mk_conj[common;`read PC s=word(0x513550+136) /\ read X0 s=word 255 /\
                                read(memory :> bytes256(word 0x22e340)) s=word 0`] in
  let post=list_mk_conj[common;`read PC s=word(0x513550+164) /\ read X20 s=word 0 /\
                read(memory :> bytes256 obj) s=word 0 /\ read(memory :> bytes256(word_add obj (word 32))) s=point`] in
  let h,a=strip_comb body in let frame=`MAYCHANGE [X18;X20;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(ms,4992);memory :> bytes(obj,64)]` in
  let goal=mk_imp(guard,list_mk_comb(h,[hd a;mk_abs(s,pre);mk_abs(s,post);frame])) in
  let defs=[ALLPAIRS;ALL;C_ARGUMENTS;noise_dh_lanes;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let step name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE defs(protect th))) THEN
    ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC CLIENT_DH_ADAPTER_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,DISCH_TAC THEN REWRITE_TAC defs THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE defs) THEN ENSURES_INIT_TAC "s0" THEN
    step "s1" setup THEN step "s2" native THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

(* The adapter returns its saved caller's registers and 32 contribution
   bytes after clearing the Snow receiver. *)
let CLIENT_DH_ADAPTER_RESET_SOME_RETURN =
  let asp=`word_add ms (word 4992):int64` in
  let reset=SPEC_ALL CLIENT_DH_ADAPTER_RESET_FROM_FIXED_BASE in
  let pack=INST[asp,`sp:int64`;`0x513550`,`pc:num`] (SPEC_ALL CLIENT_DH_ADAPTER_SOME_SAVED) in
  let rg,re=dest_imp(concl reset) and sg,se=dest_imp(concl pack) in
  let h,a=strip_comb re and _,b=strip_comb se in let s,p=dest_abs(el 2 b) in
  let cleared=vsubst[s,`s:armstate`] `read(memory :> bytes256 obj) s=word 0 /\
              read(memory :> bytes256(word_add obj (word 32))) s=point` in
  let guard=list_mk_conj[rg;sg;`nonoverlapping(out:int64,33)(obj:int64,64)`] in
  let conditions=ASSUME guard in let r,rest=CONJ_PAIR conditions in let q,_=CONJ_PAIR rest in
  let goal=mk_imp(guard,list_mk_comb(h,[hd a;el 2 a;mk_abs(s,mk_conj(p,cleared));el 3 b])) in
  let rules=[ALL;ALLPAIRS;C_ARGUMENTS;noise_dh_lanes;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let leave=prove(goal,DISCH_TAC THEN REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules) THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules(MP pack q))) THEN ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC CLIENT_DH_ADAPTER_EXEC "s1" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC) in
  GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ (MP reset r) (MP leave conditions))));;

let client_noise_writer_snapshot name =
  let dir=Filename.dirname(Sys.getenv "ZDR_CAND_CLIENT_PUBLIC_ADAPTER_BIN") in
  define_word_list ("client_noise_writer_fixed_"^name)
    (term_of_bytes(load_file(Filename.concat dir ("writer_fixed_"^name^".bin"))));;
let client_noise_writer_fixed_text=client_noise_writer_snapshot "text";;
let client_noise_writer_fixed_choice=client_noise_writer_snapshot "choice";;
let client_noise_writer_fixed_tables=client_noise_writer_snapshot "tables";;
let client_noise_writer_fixed_memcpy_tail=client_noise_writer_snapshot "memcpy_tail";;

(* The linked setter and memcpy, the contiguous Dalek code region and the
   field-selection and basepoint constants are immutable through the writer.
   Each fixed-base call receives the same concrete code and table values. *)
let client_noise_writer_fixed_images = new_definition
 `client_noise_writer_fixed_images s <=>
   aligned_bytes_loaded s (word 0x514258) client_snow_set_mc /\
   aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc /\
   read(memory :> bytes(word 0x517d04,9464)) s=num_of_bytelist client_noise_writer_fixed_text /\
   read(memory :> bytes(word 0x2015b0,16)) s=num_of_bytelist client_noise_writer_fixed_choice /\
   read(memory :> bytes(word 0x305f40,240)) s=num_of_bytelist client_noise_writer_fixed_tables /\
   read(memory :> bytes(word 0x56c3ac,208)) s=num_of_bytelist client_noise_writer_fixed_memcpy_tail`;;
let client_noise_writer_fixed_regions =
 `[(word 0x514258:int64,256);(word 0x56c2f0,188);(word 0x517d04,9464);
   (word 0x2015b0,16);(word 0x305f40,240);(word 0x56c3ac,208)]`;;
(* The 1,280-byte table copy reaches the part of memcpy beyond byte 188. *)
let CLIENT_NOISE_FIXED_MEMCPY_LOADED =
  let length mc=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc) in
  let prelen=length candidate_memcpy_mc and taillen=length client_noise_writer_fixed_memcpy_tail in
  let split=INST [`candidate_memcpy_mc:byte list`,`l1:byte list`] aligned_bytes_loaded_append in
  prove(`!s. client_noise_writer_fixed_images s
         ==> aligned_bytes_loaded s (word 0x56c2f0)
                 (APPEND candidate_memcpy_mc client_noise_writer_fixed_memcpy_tail)`,
    REWRITE_TAC[client_noise_writer_fixed_images] THEN GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[MP split (prove(lhand(concl split),REWRITE_TAC[prelen] THEN CONV_TAC DIVIDES_CONV));prelen] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[SHA_STREAM_CODE_IMAGE;taillen] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV));;
let client_noise_bind_fixed_images areas expected theorem =
  let bind t=vsubst[`client_noise_writer_fixed_images`,`D:armstate->bool`] t in
  let leaf=SPEC_ALL theorem in
  let antecedent,_=dest_imp(concl leaf) in
  let domain,rest=partition(fun t->is_forall t && vfree_in `D:armstate->bool` t) (conjuncts antecedent) in
  if length domain<>expected then failwith "writer fixed-image obligations" else
  let geometry=dalek_region_layout areas client_noise_writer_fixed_regions in
  let guard=list_mk_conj(geometry::map bind rest) in
  let facts=CONJUNCTS(ASSUME guard) in
  let stable t=
    let _,body=strip_forall t in
    let pre,_=dest_imp body in
    if not(is_conj pre) then prove(t,REWRITE_TAC[client_noise_writer_fixed_images] THEN MESON_TAC[]) else
    let frame=rator(rator(snd(dest_conj pre))) in
    let same=dalek_framed_read frame [SOME_FLAGS] areas `memory :> bytes(p:int64,n)` `n:num` in
    let images=[AEAD_FINAL_CODE_IMAGE `client_snow_set_mc:byte list` CLIENT_SNOW_SET_EXEC;
                AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC] in
    let keep pair=let p,n=dest_pair pair in MP_TAC(INST [p,`p:int64`;n,`n:num`] same) THEN
      ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC in
    let th=prove(mk_imp(geometry,t),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
      REWRITE_TAC(client_noise_writer_fixed_images::images) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      EVERY(map keep (dest_list client_noise_writer_fixed_regions)) THEN ASM_REWRITE_TAC[]) in
    MP th (hd facts) in
  let facts=map (stable o bind) domain @ facts in
  let rec rebuild t=if is_conj t then let a,b=dest_conj t in CONJ(rebuild a)(rebuild b)
    else let th=find(fun th->aconv(concl th)t) facts in EQ_MP(ALPHA(concl th)t) th in
  GEN_ALL(DISCH guard (MP (INST [`client_noise_writer_fixed_images`,`D:armstate->bool`] leaf) (rebuild(bind antecedent))));;

(* All code and data snapshots used by the fixed-base contracts coexist in
   one ARM state. The actual nested writer allocation also clears them. *)
let CLIENT_NOISE_WRITER_FIXED_IMAGES_INHABITED =
  let images=[client_snow_set_mc;candidate_memcpy_mc;client_noise_writer_fixed_text;client_noise_writer_fixed_choice;client_noise_writer_fixed_tables;client_noise_writer_fixed_memcpy_tail] in
  let lens=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc)) images in
  let cells=map2 (fun region mc->let a,n=dest_pair region in a,n,mk_comb(`num_of_bytelist`,lhs(concl mc)))
    (dest_list client_noise_writer_fixed_regions) images in
  let put (a,n,v) s=vsubst[a,`a:int64`;n,`k:num`;v,`v:num`;s,`old:armstate`]
    `write(memory :> bytes(a,k)) v old` in
  let away (a,n,_) (b,k,_) = if aconv a b then [] else
    let th=SPECL[a;n;b;k] candidate_example_other in
    [MP th (prove(lhand(concl th),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV))] in
  let same (a,n,v)=let th=SPEC_ALL (SPECL[a;n;rand v]candidate_example_write_code) in
    GEN_ALL(MP th (prove(lhand(concl th),REWRITE_TAC lens THEN CONV_TAC NUM_REDUCE_CONV))) in
  let code=[AEAD_FINAL_CODE_IMAGE `client_snow_set_mc:byte list` CLIENT_SNOW_SET_EXEC;
            AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC] in
  prove(`?s. client_noise_writer_fixed_images s`,EXISTS_TAC(itlist put cells `@old:armstate. T`) THEN
    REWRITE_TAC(client_noise_writer_fixed_images::code @ flat(allpairs away cells cells) @ map same cells) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;


(* These are the actual contiguous Dalek instruction image, selection mask
   and Edwards constants loaded by the fixed-base multiplication. *)
let client_noise_dh_fixed_regions =
 `[(word 0x517d04:int64,9464);(word 0x2015b0,16);(word 0x305f40,240);(word 0x56c3ac,208)]`;;

let CLIENT_NOISE_DH_RESET_READ_RANGES = prove
 (`!ranges image s. (!p n. MEM (p,n) ranges ==> read(memory :> bytes(p,n)) s =
                                                read(memory :> bytes(p,n)) image)
    <=> ALL (\r. read(memory :> bytes r) s = read(memory :> bytes r) image) ranges`,
  REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM]);;

let CLIENT_NOISE_DH_RESET_LINKED_DOMAIN =
  let q=vsubst[client_noise_dh_fixed_regions,`ranges:(int64#num)list`]
    `!image. client_noise_writer_fixed_images image ==> !s.
      (client_noise_dh_reset_domain ranges image s <=> client_noise_writer_fixed_images s)` in
  prove(q,REWRITE_TAC[client_noise_dh_reset_domain;client_noise_dh_reset_regions;CLIENT_NOISE_DH_RESET_READ_RANGES;
    client_noise_writer_fixed_images;ALL;SHA_STREAM_CODE_IMAGE;fst CLIENT_SNOW_SET_EXEC;fst CANDIDATE_MEMCPY_EXEC] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let client_noise_dh_reset_linked_images theorem =
  let witness=SELECT_RULE CLIENT_NOISE_WRITER_FIXED_IMAGES_INHABITED in
  let image=rand(concl witness) in
  let domain=MP(SPEC image CLIENT_NOISE_DH_RESET_LINKED_DOMAIN) witness in
  let linked=INST[client_noise_dh_fixed_regions,`extra:(int64#num)list`;image,`image:armstate`] (SPEC_ALL theorem) in
  let images=CONJUNCTS(EQ_MP(SPEC image client_noise_writer_fixed_images) witness) in
  let actual=REWRITE_RULE(domain::client_noise_dh_reset_regions::images) linked in
  if can(find_term(aconv image))(concl actual) then failwith "unused reference image" else GEN_ALL actual;;

let CLIENT_DH_ADAPTER_RESET_LINKED_IMAGES =
  client_noise_dh_reset_linked_images CLIENT_DH_ADAPTER_RESET_FROM_FIXED_BASE;;

let CLIENT_DH_ADAPTER_RESET_SOME_LINKED_IMAGES =
  client_noise_dh_reset_linked_images CLIENT_DH_ADAPTER_RESET_SOME_RETURN;;

(* From the first setter's real return, compute the RFC 7748 contribution,
   erase the adapter temporaries and retire the receiver before returning
   Some(shared) to either Noise caller. *)
let CLIENT_DH_ADAPTER_RFC7748_SOME_RETURN =
  let first=INST[`word_add ms (word 3216):int64`,`work:int64`]
    (SPEC_ALL CLIENT_DH_ADAPTER_RFC7748_CONTRIBUTION) in
  let last=INST[`word_add ms (word 5056):int64`,`fp:int64`;`tagged:int64`,`out:int64`;
    `word(x25519_rfc7748_value seedvalue raw):int256`,`shared:int256`] (SPEC_ALL CLIENT_DH_ADAPTER_RESET_SOME_LINKED_IMAGES) in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl last) in
  let h,a=strip_comb e and _,b=strip_comb f in let s,p=dest_abs(el 1 a) in
  let pre=mk_abs(s,mk_conj(p,`client_noise_writer_fixed_images s /\ read(memory :> bytes256(word 0x22e340)) s=word 0`)) in
  let areas=`[(word_add ms (word 3216):int64,1776);(word_add ms (word 5024),32)]` in
  let layout=dalek_region_layout areas (mk_list(dest_list client_noise_writer_fixed_regions @
    dest_list `[(word 0x513550:int64,476);(word 0x22e340,32)]`,`:int64#num`)) in
  let frame=list_mk_icomb ",," [el 3 a;el 3 b] in
  let goal=mk_imp(list_mk_conj[g1;g2;layout],list_mk_comb(h,[hd a;pre;el 2 b;frame])) in
  let code=map client_noise_snow_image_read [client_dh_adapter_mc;client_snow_set_mc;candidate_memcpy_mc] in
  let rules=code @ [client_noise_writer_fixed_images;NOISE_DH_LANES;C_ARGUMENTS;ALL;ALLPAIRS;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
    SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC CLIENT_DH_ADAPTER_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x513550) client_dh_adapter_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC code;ALL_TAC] THEN invoke "s1" first THEN invoke "s2" last THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
