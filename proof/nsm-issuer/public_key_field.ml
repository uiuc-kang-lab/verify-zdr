(* Last field of the concrete request. All three writes have room when the
   field begins at length 65/capacity 128. The theorem allows any sufficient
   capacity and arbitrary prior contents. *)
let CANDIDATE_NSM_PUBLIC_KEY_FIELD_COMMITTED =
  let images = [nsm_writer_code_image `nsm_write_all_mc:byte list` NSM_WRITE_ALL_EXEC;
                nsm_writer_code_image `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC;
                nsm_writer_code_image `nsm_wire_u32_mc:byte list` NSM_WIRE_U32_EXEC] in
  let fi = nsm_writer_code_image `nsm_writer_field_mc:byte list` NSM_WRITER_FIELD_EXEC in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS;MODIFIABLE_GPRS;
             MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS] in
  let sizes = [ARITH_RULE `(u+1)+10=u+11`;ARITH_RULE `(u+11)+1=u+12`] in
  let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV)
    (REWRITE_RULE ([GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC;ALLPAIRS;ALL;fi]@images@abi) th) in
  let header = normalize(SPECL [`0xb393c8`;`ms:int64`;`vec:int64`;`buf:int64`;`word_add ms (word 192):int64`;
                     `used:num`;`cap:num`;`initial:num`;`word(0xb33870+140):int64`]
                     CANDIDATE_NSM_PUBLIC_KEY_NAME_HEADER_COMMITTED) in
  let name = normalize(SPECL [`0xb39fc0`;`word_add ms (word 64):int64`;`vec:int64`;`buf:int64`;
              `word_add ms (word 192):int64`;`word 0x5ef6aa:int64`;`10`;`used+1`;`cap:num`;
              `initial+2 EXP(8*used)*106`;`573277202590661022479728`;`word(0xb33870+172):int64`]
              CANDIDATE_CBOR_WRITE_IN_CAPACITY) in
  let absent = normalize(SPECL [`0xb33870`;`word_add ms (word 64):int64`;`serializer:int64`;`vec:int64`;
                 `buf:int64`;`slot:int64`;`used+11`;`cap:num`;
                 `initial+2 EXP(8*used)*106+2 EXP(8*(used+1))*573277202590661022479728`]
                  CANDIDATE_NSM_ABSENT_COMMITTED) in
  let call state th = MP_TAC th THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC sizes THEN REPEAT CONJ_TAC THEN
     ((REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC THEN NO_TAC)
      ORELSE (ASM_ARITH_TAC THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC));
     ASM_REWRITE_TAC sizes THEN ARM_BIGSTEP_TAC NSM_WRITER_FIELD_EXEC state THEN ASM_REWRITE_TAC sizes] in
  (* Expose the offset from the linked function base to the instruction decoder
     after a subroutine has returned to an absolute program counter. *)
  let fixed_steps first last =
    let reposition n = W(fun (assumptions,_) ->
      let state = mk_var("s" ^ string_of_int(n-1),`:armstate`) in
      let pc_read = mk_comb(`read PC:armstate->int64`,state) in
      let pc = find (fun th -> is_eq(concl th) && lhs(concl th) = pc_read) (map snd assumptions) in
      let concrete = CONV_RULE(RAND_CONV(DEPTH_CONV NUM_ADD_CONV)) pc in
      let offset = mk_small_numeral(dest_small_numeral(rand(rhs(concl concrete))) - 0xb33870) in
      let relative = vsubst[offset,`off:num`] `word(0xb33870+off):int64` in
      ASSUME_TAC (TRANS concrete (SYM ((DEPTH_CONV NUM_ADD_CONV) relative)))) in
    MAP_EVERY (fun n -> reposition n THEN ARM_STEPS_TAC NSM_WRITER_FIELD_EXEC [n]) (first--last) in
  let restore state =
    SUBGOAL_THEN (vsubst [mk_var(state,`:armstate`),`st:armstate`]
       `aligned_bytes_loaded st (word 0xb33870) nsm_writer_field_mc`) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[fi] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)
      THEN CONV_TAC DIVIDES_CONV;ALL_TAC] in
  prove
   (`!pc ms serializer fields vec buf slot out used cap initial index lr.
    pc=0xb33870 /\ used+12<=cap /\ cap<2 EXP 63 /\ val buf+cap<2 EXP 64 /\ val ms+288<2 EXP 64 /\ aligned 16 ms /\
    PAIRWISE nonoverlapping [(ms,288);(vec,24);(buf,cap);(fields,12);(out,8)] /\
    ALLPAIRS nonoverlapping [(ms,288);(vec,24);(buf,cap);(fields,12);(out,8)]
      [(word pc,632);(word 0xb393c8,296);(word 0xb39fc0,148);(word 0xb8d220,188);
       (serializer,9);(slot,8);(word 0x5ef6aa,10);(word 0x5ef84d,1)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_writer_field_mc /\ aligned_bytes_loaded s (word 0xb393c8) nsm_wire_u32_mc /\
         aligned_bytes_loaded s (word 0xb39fc0) nsm_write_all_mc /\ aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc /\
         read PC s = word pc /\ read SP s = word_add ms (word 288) /\ read X30 s = lr /\
         read X0 s = out /\ read X1 s = fields /\ read X2 s = word 0x5ef6aa /\ read X3 s = word 10 /\ read X4 s = slot /\
         read (memory :> bytes64 fields) s = serializer /\ read (memory :> bytes32(word_add fields (word 8))) s = index /\
         read (memory :> bytes64 serializer) s = vec /\ read (memory :> bytes8(word_add serializer (word 8))) s = word 0 /\
         read (memory :> bytes64 slot) s = word_not(word 0) /\
         read (memory :> bytes(word 0x5ef6aa,10)) s = 573277202590661022479728 /\
         read (memory :> bytes8(word 0x5ef84d)) s = word 0xf6 /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\ read (memory :> bytes(buf,used)) s = initial)
    (\s. read PC s = lr /\ read SP s = word_add ms (word 288) /\ read (memory :> bytes64 out) s = word_not(word 0) /\
         read (memory :> bytes32(word_add fields (word 8))) s = word_add index (word 1) /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word(used+12) /\
         read (memory :> bytes(buf,used+12)) s =
           initial+2 EXP(8*used)*106+2 EXP(8*(used+1))*573277202590661022479728+2 EXP(8*(used+11))*246)
    (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,288);memory :> bytes(out,8);memory :> bytes(word_add fields (word 8),4);
                memory :> bytes(word_add vec (word 16),8);memory :> bytes(word_add buf (word used),12)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC([PAIRWISE;ALLPAIRS;ALL]@images@abi) THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c) [`X19`;`X20`;`X21`;`X22`;`X23`;`X24`;`X29`] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_WRITER_FIELD_EXEC (1--18) THEN
    MP_TAC(CONJUNCT1 h) THEN DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC normalize THEN
    restore "s18" THEN
    call "s19" header THEN restore "s19" THEN fixed_steps 20 27 THEN RULE_ASSUM_TAC normalize THEN restore "s27" THEN
    call "s28" name THEN RULE_ASSUM_TAC(REWRITE_RULE sizes) THEN restore "s28" THEN fixed_steps 29 31 THEN
    RULE_ASSUM_TAC normalize THEN restore "s31" THEN
    call "s32" absent THEN restore "s32" THEN fixed_steps 33 48 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC sizes THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX;DIMINDEX_32;DIMINDEX_64;ARITH]));;
