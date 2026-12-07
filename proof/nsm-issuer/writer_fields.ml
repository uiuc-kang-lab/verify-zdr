(* Real CBOR encoding calls, composed with the native Vec write and libc copy. *)
let nsm_writer_integer_mc = define_word_list "nsm_writer_integer_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_NSM_CBOR_INTEGER_BIN")));;
let NSM_WRITER_INTEGER_EXEC = ARM_MK_EXEC_RULE nsm_writer_integer_mc;;

let nsm_writer_code_image : term -> (thm * thm option array) -> thm =
  let image = prove
   (`!s pc code. aligned_bytes_loaded s pc code <=>
      4 divides val pc /\ read (memory :> bytes(pc,LENGTH code)) s = num_of_bytelist code`,
    REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
      SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]) in
  fun mc exec -> GENL [`s:armstate`;`a:int64`]
    (REWRITE_RULE[fst exec] (SPECL [`s:armstate`;`a:int64`;mc] image));;


let NSM_HEADER_READ = prove
 (`!m (p:int64) s. read (m :> bytes(p,2)) s = val(read (m :> bytes8 p) s) +
             256*val(read (m :> bytes8 (word_add p (word 1))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)[ARITH_RULE `2=1+1`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE;READ_BYTES_BYTES8] THEN CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_NSM_BINDING_HEADER_APPENDED =
 let cimg = nsm_writer_code_image `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC in
 let wimg = nsm_writer_code_image `nsm_write_all_mc:byte list` NSM_WRITE_ALL_EXEC in
 let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
 let addr = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC] in
 let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE (addr@[ALLPAIRS;ALL;wimg;cimg]@abi) th) in
 let append = normalize(SPECL [`pc+27140`;`ms:int64`;`vec:int64`;`buf:int64`;`word_add ms (word 80):int64`;
                      `word_add ms (word 68):int64`;`2`;`used:num`;`cap:num`;`initial:num`;`8280`;`word(pc+324):int64`]
                  CANDIDATE_CBOR_WRITE_IN_CAPACITY) in
 prove (`!pc ms serializer vec buf out used cap initial lr.
    2+used<=cap /\ cap<2 EXP 63 /\ val buf+cap<2 EXP 64 /\ val ms+144<2 EXP 64 /\ aligned 16 ms /\
    nonoverlapping (ms,144) (buf,cap) /\ nonoverlapping (ms,144) (vec,24) /\ nonoverlapping (ms,144) (out,8) /\
    nonoverlapping (vec,24) (buf,cap) /\ nonoverlapping (out,8) (buf,cap) /\ nonoverlapping (out,8) (vec,24) /\
    ALLPAIRS nonoverlapping [(ms,144);(vec,24);(buf,cap);(out,8)]
      [(word pc,356);(word(pc+27140),148);(word(pc+367716),188);(serializer,8)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_writer_integer_mc /\
         aligned_bytes_loaded s (word(pc+27140)) nsm_write_all_mc /\ aligned_bytes_loaded s (word(pc+367716)) candidate_memcpy_mc /\
         read PC s = word pc /\ read SP s = word_add ms (word 144) /\ read X30 s = lr /\ read X0 s = out /\
         read X1 s = serializer /\ read X2 s = word 2 /\ read X3 s = word 32 /\ read (memory :> bytes64 serializer) s = vec /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\ read (memory :> bytes(buf,used)) s = initial)
    (\s. read PC s = lr /\ read SP s = word_add ms (word 144) /\ read (memory :> bytes64 out) s = word_not(word 0) /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word(used+2) /\
         read (memory :> bytes(buf,used+2)) s = initial+2 EXP(8*used)*8280)
    (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,144);memory :> bytes(out,8);memory :> bytes(word_add vec (word 16),8);
                memory :> bytes(word_add buf (word used),2)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC([ALLPAIRS;ALL;wimg;cimg]@abi) THEN STRIP_TAC THEN
   ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
   MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c) [`X19`;`X29`] THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_WRITER_INTEGER_EXEC (1--22) THEN
   SUBGOAL_THEN `read (memory :> bytes(word_add ms (word 68),2)) s22 = 8280` ASSUME_TAC THENL
    [REWRITE_TAC[NSM_HEADER_READ] THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV);ALL_TAC] THEN
   MP_TAC append THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NSM_WRITER_INTEGER_EXEC "s23" THEN
   TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ARM_STEPS_TAC NSM_WRITER_INTEGER_EXEC (24--31) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let NSM_PAYLOAD_READ = prove
 (`!m (p:int64) s. read (m :> bytes(p,32)) s = val(read (m :> bytes128 p) s) +
            2 EXP 128*val(read (m :> bytes128 (word_add p (word 16))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE;BYTES128_WBYTES;VAL_READ_WBYTES;DIMINDEX_128] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)[ARITH_RULE `32=16+16`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN CONV_TAC NUM_REDUCE_CONV);;
let nsm_writer_field_mc = define_word_list "nsm_writer_field_mc" (term_of_bytes(load_file (Sys.getenv "ZDR_NSM_FIELD_BIN")));;
let NSM_WRITER_FIELD_EXEC = ARM_MK_EXEC_RULE nsm_writer_field_mc;;
let CANDIDATE_NSM_BINDING_PAYLOAD_APPENDED =
 let cimg = nsm_writer_code_image `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC in
 let wimg = nsm_writer_code_image `nsm_write_all_mc:byte list` NSM_WRITE_ALL_EXEC in
 let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
 let addr = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC] in
 let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE (addr@[ALLPAIRS;ALL;wimg;cimg]@abi) th) in
 let append = normalize(SPECL [`pc+26448`;`ms:int64`;`vec:int64`;`buf:int64`;`word_add ms (word 128):int64`;`src:int64`;
                      `32`;`used:num`;`cap:num`;`initial:num`;`val(lo:int128)+2 EXP 128*val(hi:int128)`;`word(pc+572):int64`]
                  CANDIDATE_CBOR_WRITE_IN_CAPACITY) in
 prove (`!pc ms serializer vec buf src used cap initial lo hi.
    used+32<=cap /\ cap<2 EXP 63 /\ val buf+cap<2 EXP 64 /\ val ms+224<2 EXP 64 /\ aligned 16 ms /\
    nonoverlapping (ms,224) (buf,cap) /\ nonoverlapping (ms,224) (vec,24) /\ nonoverlapping (vec,24) (buf,cap) /\
    ALLPAIRS nonoverlapping [(ms,224);(vec,24);(buf,cap)]
      [(word pc,632);(word(pc+26448),148);(word(pc+367024),188);(serializer,8);(src,32)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_writer_field_mc /\ aligned_bytes_loaded s (word(pc+26448)) nsm_write_all_mc /\
         aligned_bytes_loaded s (word(pc+367024)) candidate_memcpy_mc /\ read PC s = word(pc+372) /\
         read SP s = word_add ms (word 64) /\ read X29 s = word_add ms (word 160) /\ read X21 s = serializer /\
         read X23 s = src /\ read X22 s = word 32 /\ read (memory :> bytes64 serializer) s = vec /\
         read (memory :> bytes64(word_add ms (word 128))) s = word_not(word 0) /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\ read (memory :> bytes(buf,used)) s = initial /\
         read (memory :> bytes128 src) s = lo /\ read (memory :> bytes128(word_add src (word 16))) s = hi)
    (\s. read PC s = word(pc+572) /\ read SP s = word_add ms (word 64) /\ read (memory :> bytes64(word_add ms (word 128))) s = word_not(word 0) /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word(used+32) /\
         read (memory :> bytes(buf,used+32)) s = initial+2 EXP(8*used)*(val lo+2 EXP 128*val hi))
    (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,64);memory :> bytes(word_add ms (word 128),8);memory :> bytes(word_add vec (word 16),8);
                memory :> bytes(word_add buf (word used),32)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC([ALLPAIRS;ALL;wimg;cimg]@abi) THEN STRIP_TAC THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_WRITER_FIELD_EXEC (1--8) THEN
   SUBGOAL_THEN `read (memory :> bytes(src,32)) s8 = val(lo:int128)+2 EXP 128*val(hi:int128)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[NSM_PAYLOAD_READ];ALL_TAC] THEN
   MP_TAC append THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NSM_WRITER_FIELD_EXEC "s9" THEN
   TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let CANDIDATE_NSM_ABSENT_COMMITTED =
 let ci = nsm_writer_code_image `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC in
 let wi = nsm_writer_code_image `nsm_write_all_mc:byte list` NSM_WRITE_ALL_EXEC in
 let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS] in
 let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV)
    (REWRITE_RULE ([GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC;ALLPAIRS;ALL;ci;wi]@abi) th) in
 let append = normalize(SPECL [`0xb39fc0`;`ms:int64`;`vec:int64`;`buf:int64`;`word_add ms (word 128):int64`;
                      `word 0x5ef84d:int64`;`1`;`used:num`;`cap:num`;`initial:num`;`246`;`word(0xb33870+428):int64`]
                      CANDIDATE_CBOR_WRITE_IN_CAPACITY) in
 prove (`!pc ms serializer vec buf slot used cap initial.
    pc=0xb33870 /\ used+1<=cap /\ cap<2 EXP 63 /\ val buf+cap<2 EXP 64 /\ val ms+224<2 EXP 64 /\ aligned 16 ms /\
    nonoverlapping (ms,224) (buf,cap) /\ nonoverlapping (ms,224) (vec,24) /\ nonoverlapping (vec,24) (buf,cap) /\
    ALLPAIRS nonoverlapping [(ms,224);(vec,24);(buf,cap)]
      [(word pc,632);(word 0xb39fc0,148);(word 0xb8d220,188);(serializer,8);(slot,8);(word 0x5ef84d,1)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_writer_field_mc /\ aligned_bytes_loaded s (word 0xb39fc0) nsm_write_all_mc /\
         aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc /\ read PC s = word(pc+336) /\
         read SP s = word_add ms (word 64) /\ read X29 s = word_add ms (word 160) /\ read X21 s = serializer /\ read X22 s = slot /\
         read (memory :> bytes64 slot) s = word_not(word 0) /\ read (memory :> bytes8(word 0x5ef84d)) s = word 0xf6 /\
         read (memory :> bytes64 serializer) s = vec /\ read (memory :> bytes64 vec) s = word cap /\
         read (memory :> bytes64(word_add vec (word 8))) s = buf /\ read (memory :> bytes64(word_add vec (word 16))) s = word used /\
         read (memory :> bytes(buf,used)) s = initial)
    (\s. read PC s = word(pc+428) /\ read SP s = word_add ms (word 64) /\ read (memory :> bytes64(word_add ms (word 128))) s = word_not(word 0) /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word(used+1) /\ read (memory :> bytes(buf,used+1)) s = initial+2 EXP(8*used)*246)
    (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,64);memory :> bytes(word_add ms (word 128),8);memory :> bytes(word_add vec (word 16),8);
                memory :> bytes(word_add buf (word used),1)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC([ALLPAIRS;ALL;ci;wi]@abi) THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_WRITER_FIELD_EXEC (1--9) THEN
   MP_TAC(CONJUNCT1 h) THEN DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC normalize THEN
   SUBGOAL_THEN `read (memory :> bytes(word 0x5ef84d,1)) s9 = 246` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[READ_MEMORY_BYTES_BYTES8] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
   MP_TAC append THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NSM_WRITER_FIELD_EXEC "s10" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN
   ASM_REWRITE_TAC[]));;

(* Present user_data from native Option inspection through the length and
   payload appends to the result of the second real Vec::write_all. *)
let CANDIDATE_NSM_USER_DATA_COMMITTED =
 let imgs = [nsm_writer_code_image `nsm_write_all_mc:byte list` NSM_WRITE_ALL_EXEC;
             nsm_writer_code_image `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC;
             nsm_writer_code_image `nsm_writer_integer_mc:byte list` NSM_WRITER_INTEGER_EXEC] in
 let fi = nsm_writer_code_image `nsm_writer_field_mc:byte list` NSM_WRITER_FIELD_EXEC in
 let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS] in
 let addr = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC] in
 let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV)
                       (REWRITE_RULE (addr@[ALLPAIRS;ALL;fi]@imgs@abi) th) in
 let header = normalize(SPECL [`0xb335bc`;`ms:int64`;`serializer:int64`;`vec:int64`;`buf:int64`;
                   `word_add ms (word 208):int64`;`used:num`;`cap:num`;`initial:num`;`word(0xb33870+372):int64`]
                   CANDIDATE_NSM_BINDING_HEADER_APPENDED) in
 let payload = normalize(SPECL [`0xb33870`;`word_add ms (word 80):int64`;`serializer:int64`;`vec:int64`;`buf:int64`;
                 `src:int64`;`used+2`;`cap:num`;`initial+2 EXP(8*used)*8280`;`lo:int128`;`hi:int128`]
                 CANDIDATE_NSM_BINDING_PAYLOAD_APPENDED) in
 let call state th = MP_TAC th THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ((REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC THEN NO_TAC) ORELSE (ASM_ARITH_TAC THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC));
     ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NSM_WRITER_FIELD_EXEC state THEN ASM_REWRITE_TAC[]] in
 prove (`!pc ms serializer vec buf slot src used cap initial lo hi.
    pc=0xb33870 /\ used+34<=cap /\ cap<2 EXP 63 /\ val buf+cap<2 EXP 64 /\ val ms+304<2 EXP 64 /\ aligned 16 ms /\
    nonoverlapping (ms,304) (buf,cap) /\ nonoverlapping (ms,304) (vec,24) /\ nonoverlapping (vec,24) (buf,cap) /\
    ALLPAIRS nonoverlapping [(ms,304);(vec,24);(buf,cap)]
      [(word pc,632);(word 0xb335bc,356);(word 0xb39fc0,148);(word 0xb8d220,188);(serializer,8);(src,32);(slot,24)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_writer_field_mc /\ aligned_bytes_loaded s (word 0xb335bc) nsm_writer_integer_mc /\
         aligned_bytes_loaded s (word 0xb39fc0) nsm_write_all_mc /\ aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc /\
         read PC s = word(pc+336) /\ read SP s = word_add ms (word 144) /\ read X29 s = word_add ms (word 240) /\
         read X21 s = serializer /\ read X22 s = slot /\ read (memory :> bytes64 serializer) s = vec /\
         read (memory :> bytes64 slot) s = word 32 /\ read (memory :> bytes64(word_add slot (word 8))) s = src /\
         read (memory :> bytes64(word_add slot (word 16))) s = word 32 /\
         read (memory :> bytes64 vec) s = word cap /\ read (memory :> bytes64(word_add vec (word 8))) s = buf /\
         read (memory :> bytes64(word_add vec (word 16))) s = word used /\ read (memory :> bytes(buf,used)) s = initial /\
         read (memory :> bytes128 src) s = lo /\ read (memory :> bytes128(word_add src (word 16))) s = hi)
    (\s. read PC s = word(pc+572) /\ read SP s = word_add ms (word 144) /\
         read (memory :> bytes64(word_add ms (word 208))) s = word_not(word 0) /\ read (memory :> bytes64 vec) s = word cap /\
         read (memory :> bytes64(word_add vec (word 8))) s = buf /\ read (memory :> bytes64(word_add vec (word 16))) s = word(used+34) /\
         read (memory :> bytes(buf,used+34)) s = initial+2 EXP(8*used)*8280+2 EXP(8*(used+2))*(val lo+2 EXP 128*val hi))
    (MAYCHANGE [X22;X23;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,144);memory :> bytes(word_add ms (word 208),8);memory :> bytes(word_add vec (word 16),8);
                memory :> bytes(word_add buf (word used),34)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC([ALLPAIRS;ALL]@imgs@abi) THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_WRITER_FIELD_EXEC (1--9) THEN
    MP_TAC(CONJUNCT1 h) THEN DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC normalize THEN
    SUBGOAL_THEN `aligned_bytes_loaded s9 (word 0xb33870) nsm_writer_field_mc` ASSUME_TAC THENL [ASM_REWRITE_TAC[fi] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN CONV_TAC DIVIDES_CONV; ALL_TAC] THEN
    call "s10" header THEN call "s11" payload THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `(u+2)+32=u+34`;GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC[]));;
