(* Carry the exact second HKDF stack output across the cleanup call, the real
   setter and the final vtable branch into each linked Snow method. *)

let writer_hkdf_install_from after_hkdf handoff =
  let install = SPECL [`pc:num`;`sp:int64`;`holder:int64`;`obj:int64`;`lo:int128`;`hi:int128`] handoff in
  let _,body=dest_imp(concl install) in
  let h,a=strip_comb body in let s,q=dest_abs(el 1 a) in
  let take=conjuncts q in
  let pre=mk_abs(s,list_mk_conj(
    [hd take;el 1 take;`aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc`;
     `read PC s=word(pc+308)`] @ filter (fun t -> not(vfree_in `X1` t)) (snd(chop_list 3 take)))) in
  let geom=`pc=0xb06eb8 /\ aligned 16 (sp:int64) /\ val sp + 400 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(sp,400);(obj,32)]
      [(word pc,1364);(word 0xb4153c,24);(word 0xb41e90,12);(holder,56);(word 0xbae518,8);(word 0xbae520,8)] /\
    nonoverlapping (sp,400) (obj,32)` in
  let frame=`MAYCHANGE [X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(sp,400);memory :> bytes(obj,32)]` in
  let images=[NATIVE_CIPHER_SET_IMAGE;CIPHER_HKDF_CLEAR_IMAGE;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] in
  let geometry=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_REWRITE_TAC[]) in
  let step th n=MP_TAC th THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN REWRITE_TAC images THEN
    ARM_BIGSTEP_TAC CIPHER_WRITER_AFTER_HKDF_EXEC n THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(mk_imp(geom,list_mk_comb(h,[hd a;pre;el 2 a;frame])),
    REWRITE_TAC(ALL::ALLPAIRS::images) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    step (SPECL [`pc:num`;`sp:int64`;`lo:int128`;`hi:int128`] after_hkdf) "s1" THEN
    step install "s2" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_WRITER_HKDF_INSTALL = writer_hkdf_install_from
  CANDIDATE_WRITER_AFTER_HKDF CANDIDATE_NOISE_WRITER_KEY_HANDOFF;;

let reader_hkdf_install_from after_hkdf handoff =
  let install = SPECL [`pc:num`;`sp:int64`;`holder:int64`;`obj:int64`;`msg:int64`;`lo:int128`;`hi:int128`] handoff in
  let _,body=dest_imp(concl install) in
  let h,a=strip_comb body in let s,q=dest_abs(el 1 a) in
  let take=conjuncts q in
  let pre=mk_abs(s,list_mk_conj(
    [hd take;el 1 take;`aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc`;
     `read PC s=word(pc+308)`] @ filter (fun t -> not(vfree_in `X1` t)) (snd(chop_list 3 take)))) in
  let geom=`pc=0xb06660 /\ aligned 16 (sp:int64) /\ val sp + 560 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(sp,560);(obj,32)]
      [(word pc,2136);(word 0xb4153c,24);(word 0xb41e90,12);(holder,56);(word 0xbae518,8);(word 0xbae528,8)] /\
    nonoverlapping (sp,560) (obj,32)` in
  let frame=`MAYCHANGE [X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(sp,560);memory :> bytes(obj,32)]` in
  let images=[NATIVE_CIPHER_SET_IMAGE;CIPHER_HKDF_CLEAR_IMAGE;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] in
  let geometry=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_REWRITE_TAC[]) in
  let step th n=MP_TAC th THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN REWRITE_TAC images THEN
    ARM_BIGSTEP_TAC CIPHER_READER_AFTER_HKDF_EXEC n THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(mk_imp(geom,list_mk_comb(h,[hd a;pre;el 2 a;frame])),
    REWRITE_TAC(ALL::ALLPAIRS::images) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    step (SPECL [`pc:num`;`sp:int64`;`lo:int128`;`hi:int128`] after_hkdf) "s1" THEN
    step install "s2" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_READER_HKDF_INSTALL = reader_hkdf_install_from
  CANDIDATE_READER_AFTER_HKDF CANDIDATE_NOISE_READER_KEY_HANDOFF;;
