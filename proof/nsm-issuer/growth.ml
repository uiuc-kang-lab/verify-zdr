(* Rust reserve and finish_grow, their linked allocator dispatch, the Vec writer
   and memcpy on the 26-used, 32-capacity attestation binding path. *)
needs "arm/proofs/base.ml";;
let nsm_growth_writer_mc = define_word_list "nsm_growth_writer_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_GROW_NSM_WRITE_ALL_BIN")));;
let NSM_GROWTH_WRITER_EXEC = ARM_MK_EXEC_RULE nsm_growth_writer_mc;;
let nsm_growth_copy_mc = define_word_list "nsm_growth_copy_mc"
  (term_of_bytes(Bytes.sub (load_file(Sys.getenv "ZDR_GROW_MEMCPY_BIN")) 0 188));;
let NSM_GROWTH_COPY_EXEC = ARM_MK_EXEC_RULE nsm_growth_copy_mc;;
let nsm_growth_mc = define_word_list "nsm_growth_mc"
 (term_of_bytes(load_file (Sys.getenv "ZDR_GROW_NSM_RESERVE_FINISH_BIN")));;
let NSM_GROWTH_EXEC = ARM_MK_EXEC_RULE nsm_growth_mc;;


let nsm_rust_realloc_mc = define_word_list "nsm_rust_realloc_mc"
 (term_of_bytes(load_file (Sys.getenv "ZDR_GROW_RUST_REALLOC_BIN")));;
let NSM_RUST_REALLOC_EXEC = ARM_MK_EXEC_RULE nsm_rust_realloc_mc;;
let nsm_rust_global_realloc_mc = define_word_list "nsm_rust_global_realloc_mc"
 (term_of_bytes(load_file (Sys.getenv "ZDR_GROW_RUST_GLOBAL_REALLOC_BIN")));;
let NSM_RUST_GLOBAL_REALLOC_EXEC = ARM_MK_EXEC_RULE nsm_rust_global_realloc_mc;;
let nsm_libc_realloc_mc = define_word_list "nsm_libc_realloc_mc"
 (term_of_bytes(load_file (Sys.getenv "ZDR_GROW_LIBC_REALLOC_BIN")));;
let NSM_LIBC_REALLOC_EXEC = ARM_MK_EXEC_RULE nsm_libc_realloc_mc;;
let nsm_growth_code_image : term -> (thm * thm option array) -> thm =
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


let CANDIDATE_NSM_REALLOC_DISPATCH =
 let ri = nsm_growth_code_image `nsm_rust_global_realloc_mc:byte list` NSM_RUST_GLOBAL_REALLOC_EXEC
 and ci = nsm_growth_code_image `nsm_libc_realloc_mc:byte list` NSM_LIBC_REALLOC_EXEC in
 prove (`!pc ptr lr.
    pc=0xb0f1dc ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_rust_realloc_mc /\
         aligned_bytes_loaded s (word(pc+310212)) nsm_rust_global_realloc_mc /\
         aligned_bytes_loaded s (word(pc+498352)) nsm_libc_realloc_mc /\
         read PC s = word pc /\ read X0 s = ptr /\ read X1 s = word 32 /\ read X2 s = word 1 /\ read X3 s = word 64 /\ read X30 s = lr)
    (\s. read PC s = word 0xb88c90 /\ read X0 s = ptr /\ read X1 s = word 64 /\ read X30 s = lr)
    (MAYCHANGE [PC;X1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ri;ci;SOME_FLAGS] THEN DISCH_THEN(fun h ->
     ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_RUST_REALLOC_EXEC [1] THEN
     ABBREV_TAC `rp=pc+310212` THEN SUBGOAL_THEN `aligned_bytes_loaded s1 (word rp) nsm_rust_global_realloc_mc` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[ri];ALL_TAC] THEN ARM_STEPS_TAC NSM_RUST_GLOBAL_REALLOC_EXEC (2--6) THEN
     SUBGOAL_THEN `rp+188140=pc+498352` ASSUME_TAC THENL [EXPAND_TAC "rp" THEN ARITH_TAC;ALL_TAC] THEN
     ABBREV_TAC `cp=pc+498352` THEN SUBGOAL_THEN `aligned_bytes_loaded s6 (word cp) nsm_libc_realloc_mc` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[ci];ALL_TAC] THEN SUBGOAL_THEN `read PC s6 = word cp` ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "cp" THEN EXPAND_TAC "rp" THEN AP_TERM_TAC THEN ARITH_TAC;ALL_TAC] THEN ARM_STEPS_TAC NSM_LIBC_REALLOC_EXEC [7] THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "cp" THEN REWRITE_TAC[h] THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN TRY(CONV_TAC WORD_BLAST)));;


(* The byte-element reserve doubles a capacity of 32 to 64. *)
let CANDIDATE_NSM_PAYLOAD_GROW_REQUEST = prove
 (`!pc ms vec old prefix lr.
    pc=0xb3a23c /\ aligned 16 ms /\
    ALLPAIRS nonoverlapping [(ms,112)] [(word pc,340);(vec,24);(old,26)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_growth_mc /\
         read PC s = word pc /\ read SP s = word_add ms (word 112) /\ read X30 s = lr /\
         read X0 s = vec /\ read X1 s = word 26 /\ read X2 s = word 32 /\ read X3 s = word 1 /\ read X4 s = word 1 /\
         read (memory :> bytes64 vec) s = word 32 /\ read (memory :> bytes64(word_add vec (word 8))) s = old /\
         read (memory :> bytes64(word_add vec (word 16))) s = word 26 /\ read (memory :> bytes(old,26)) s = prefix)
    (\s. read PC s = word 0xb0f1dc /\ read SP s = ms /\
         read X0 s = old /\ read X1 s = word 32 /\ read X2 s = word 1 /\ read X3 s = word 64 /\
         read X30 s = word(pc+256) /\ read X19 s = word 64 /\ read X20 s = word_add ms (word 56) /\ read X21 s = word 1 /\
         read (memory :> bytes64(word_add ms (word 8))) s = word(pc+108) /\
         read (memory :> bytes64(word_add ms (word 32))) s = vec /\ read (memory :> bytes64(word_add ms (word 40))) s = word 64 /\
         read (memory :> bytes64(word_add ms (word 88))) s = lr /\
         read (memory :> bytes(old,26)) s = prefix)
    (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X8;X9;X10;X19;X20;X21;X29;X30] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(ms,112)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN
  DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_GROWTH_EXEC (1--44) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 h;WORD_ADD_ASSOC_CONSTS] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN TRY(CONV_TAC WORD_BLAST)));;


(* The actual writer reaches musl realloc and establishes the saved caller state. *)
let CANDIDATE_NSM_PAYLOAD_GROW_TO_LIBC =
 let gi = nsm_growth_code_image `nsm_growth_mc:byte list` NSM_GROWTH_EXEC
 and si = nsm_growth_code_image `nsm_rust_realloc_mc:byte list` NSM_RUST_REALLOC_EXEC
 and ri = nsm_growth_code_image `nsm_rust_global_realloc_mc:byte list` NSM_RUST_GLOBAL_REALLOC_EXEC
 and ci = nsm_growth_code_image `nsm_libc_realloc_mc:byte list` NSM_LIBC_REALLOC_EXEC in
 prove (`!pc ms vec old src out prefix lr.
    pc=0xb39fc0 /\ aligned 16 ms /\
    ALLPAIRS nonoverlapping [(ms,176)] [(word pc,148);(word(pc+636),340);(word 0xb0f1dc,4);(word 0xb5ada0,152);(word 0xb88c8c,4);(vec,24);(old,26);(src,32)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_growth_writer_mc /\ aligned_bytes_loaded s (word(pc+636)) nsm_growth_mc /\
         aligned_bytes_loaded s (word 0xb0f1dc) nsm_rust_realloc_mc /\ aligned_bytes_loaded s (word 0xb5ada0) nsm_rust_global_realloc_mc /\
         aligned_bytes_loaded s (word 0xb88c8c) nsm_libc_realloc_mc /\ read PC s = word pc /\ read SP s = word_add ms (word 176) /\
         read X0 s = vec /\ read X1 s = src /\ read X2 s = word 32 /\ read X8 s = out /\ read X30 s = lr /\
         read (memory :> bytes64 vec) s = word 32 /\ read (memory :> bytes64(word_add vec (word 8))) s = old /\
         read (memory :> bytes64(word_add vec (word 16))) s = word 26 /\ read (memory :> bytes(old,26)) s = prefix)
    (\s. read PC s = word 0xb88c90 /\ read SP s = ms /\ read X0 s = old /\ read X1 s = word 64 /\ read X30 s = word((pc+636)+256) /\
         read X19 s = word 64 /\ read X20 s = word_add ms (word 56) /\ read X21 s = word 1 /\ read X23 s = src /\
         read (memory :> bytes64(word_add ms (word 8))) s = word((pc+636)+108) /\ read (memory :> bytes64(word_add ms (word 16))) s = out /\
         read (memory :> bytes64(word_add ms (word 32))) s = vec /\ read (memory :> bytes64(word_add ms (word 40))) s = word 64 /\
         read (memory :> bytes64(word_add ms (word 88))) s = word(pc+136) /\ read (memory :> bytes64(word_add ms (word 96))) s = word 32 /\
         read (memory :> bytes64(word_add ms (word 104))) s = vec /\ read (memory :> bytes64(word_add ms (word 120))) s = lr /\
         read (memory :> bytes64(word_add vec (word 16))) s = word 26 /\ read (memory :> bytes(old,26)) s = prefix)
    (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X8;X9;X10;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(ms,176)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;gi;si;ri;ci;SOME_FLAGS] THEN DISCH_THEN(fun h ->
     STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_GROWTH_WRITER_EXEC (1--20) THEN
     ABBREV_TAC `gp=pc+636` THEN SUBGOAL_THEN `aligned_bytes_loaded s20 (word gp) nsm_growth_mc` ASSUME_TAC THENL [ASM_REWRITE_TAC[gi];ALL_TAC] THEN
     ARM_STEPS_TAC NSM_GROWTH_EXEC (21--64) THEN
     SUBGOAL_THEN `read PC s64 = word 0xb0f1dc` ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "gp" THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN TRY(CONV_TAC WORD_BLAST);ALL_TAC] THEN
     MP_TAC(REWRITE_RULE[si;ri;ci;SOME_FLAGS;ARITH] (SPECL [`0xb0f1dc`;`old:int64`;`word(gp+256):int64`] CANDIDATE_NSM_REALLOC_DISPATCH)) THEN
     CONV_TAC(LAND_CONV(DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV)) THEN
     ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NSM_GROWTH_EXEC "s65" THEN TRY(ASM_REWRITE_TAC[] THEN EXPAND_TAC "gp" THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV THENC DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN NO_TAC) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN
     ASM_REWRITE_TAC[]));;


(* Successful return installs the new data pointer and capacity. *)
let CANDIDATE_NSM_GROW_COMMIT = prove
 (`!pc ms vec dst prefix lr r19 r20 r21 fp.
    ~(val(dst:int64)=0) /\ aligned 16 ms /\ nonoverlapping (ms,112) (vec,24) /\
    ALLPAIRS nonoverlapping [(ms,112);(vec,24)] [(word pc,340);(dst,26)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_growth_mc /\ read PC s = word(pc+256) /\ read SP s = ms /\
         read X0 s = dst /\ read X19 s = word 64 /\ read X20 s = word_add ms (word 56) /\
         read (memory :> bytes64(word_add ms (word 8))) s = word(pc+108) /\ read (memory :> bytes64(word_add ms (word 16))) s = r21 /\
         read (memory :> bytes64(word_add ms (word 32))) s = vec /\ read (memory :> bytes64(word_add ms (word 40))) s = word 64 /\
         read (memory :> bytes64(word_add ms (word 80))) s = fp /\ read (memory :> bytes64(word_add ms (word 88))) s = lr /\
         read (memory :> bytes64(word_add ms (word 96))) s = r20 /\ read (memory :> bytes64(word_add ms (word 104))) s = r19 /\
         read (memory :> bytes64(word_add vec (word 16))) s = word 26 /\ read (memory :> bytes(dst,26)) s = prefix)
    (\s. read PC s = lr /\ read SP s = word_add ms (word 112) /\ read X19 s = r19 /\ read X20 s = r20 /\ read X21 s = r21 /\ read X29 s = fp /\ read X30 s = lr /\
         read (memory :> bytes64 vec) s = word 64 /\ read (memory :> bytes64(word_add vec (word 8))) s = dst /\
         read (memory :> bytes64(word_add vec (word 16))) s = word 26 /\ read (memory :> bytes(dst,26)) s = prefix)
    (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X29;X30] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_add ms (word 56),24);memory :> bytes(vec,16)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN ARM_SIM_TAC NSM_GROWTH_EXEC (1--18));;


(* From the allocator return, append all 32 source bytes through the real native copy. *)
let CANDIDATE_NSM_GROWN_PAYLOAD_COMMITTED =
 let wi = nsm_growth_code_image `nsm_growth_writer_mc:byte list` NSM_GROWTH_WRITER_EXEC
 and ci = nsm_growth_code_image `nsm_growth_copy_mc:byte list` NSM_GROWTH_COPY_EXEC in
 prove (`!pc ms vec dst src out prefix a b c d lr.
    ~(val(dst:int64)=0) /\ aligned 16 ms /\
    nonoverlapping (ms,176) (vec,24) /\ nonoverlapping (ms,176) (dst,64) /\ nonoverlapping (ms,176) (out,8) /\
    nonoverlapping (vec,24) (dst,64) /\ nonoverlapping (vec,24) (out,8) /\ nonoverlapping (dst,64) (out,8) /\
    ALLPAIRS nonoverlapping [(ms,176);(vec,24);(dst,64);(out,8)] [(word pc,148);(word(pc+636),340);(word(pc+340576),188);(src,32)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word(pc+636)) nsm_growth_mc /\ aligned_bytes_loaded s (word pc) nsm_growth_writer_mc /\
         aligned_bytes_loaded s (word(pc+340576)) nsm_growth_copy_mc /\ read PC s = word((pc+636)+256) /\ read SP s = ms /\
         read X0 s = dst /\ read X19 s = word 64 /\ read X20 s = word_add ms (word 56) /\ read X23 s = src /\
         read (memory :> bytes64(word_add ms (word 8))) s = word((pc+636)+108) /\ read (memory :> bytes64(word_add ms (word 16))) s = out /\
         read (memory :> bytes64(word_add ms (word 32))) s = vec /\ read (memory :> bytes64(word_add ms (word 40))) s = word 64 /\
         read (memory :> bytes64(word_add ms (word 88))) s = word(pc+136) /\ read (memory :> bytes64(word_add ms (word 96))) s = word 32 /\
         read (memory :> bytes64(word_add ms (word 104))) s = vec /\ read (memory :> bytes64(word_add ms (word 120))) s = lr /\
         read (memory :> bytes64(word_add vec (word 16))) s = word 26 /\ read (memory :> bytes(dst,26)) s = prefix /\
         read (memory :> bytes64 src) s = a /\ read (memory :> bytes64(word_add src (word 8))) s = b /\
         read (memory :> bytes64(word_add src (word 16))) s = c /\ read (memory :> bytes64(word_add src (word 24))) s = d)
    (\s. read PC s = lr /\ read SP s = word_add ms (word 176) /\ read (memory :> bytes64 out) s = word_not(word 0) /\
         read (memory :> bytes64 vec) s = word 64 /\ read (memory :> bytes64(word_add vec (word 8))) s = dst /\
         read (memory :> bytes64(word_add vec (word 16))) s = word 58 /\ read (memory :> bytes(dst,26)) s = prefix /\
         read (memory :> bytes64(word_add dst (word 26))) s = a /\ read (memory :> bytes64(word_add dst (word 34))) s = b /\
         read (memory :> bytes64(word_add dst (word 42))) s = c /\ read (memory :> bytes64(word_add dst (word 50))) s = d)
    (MAYCHANGE [PC;SP;X0;X1;X2;X4;X5;X6;X7;X8;X9;X12;X13;X19;X20;X21;X22;X23;X29;X30] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_add ms (word 56),24);memory :> bytes(vec,24);memory :> bytes(out,8);memory :> bytes(word_add dst (word 26),32)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;wi;ci;SOME_FLAGS] THEN STRIP_TAC THEN
  ABBREV_TAC `gp=pc+636` THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_GROWTH_EXEC (1--18) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s18 (word pc) nsm_growth_writer_mc` ASSUME_TAC THENL [ASM_REWRITE_TAC[wi];ALL_TAC] THEN
  ARM_STEPS_TAC NSM_GROWTH_WRITER_EXEC (19--25) THEN ABBREV_TAC `cp=pc+340576` THEN
  SUBGOAL_THEN `aligned_bytes_loaded s25 (word cp) nsm_growth_copy_mc` ASSUME_TAC THENL [ASM_REWRITE_TAC[ci];ALL_TAC] THEN
  ARM_STEPS_TAC NSM_GROWTH_COPY_EXEC (26--38) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s38 (word pc) nsm_growth_writer_mc` ASSUME_TAC THENL [ASM_REWRITE_TAC[wi];ALL_TAC] THEN
  ARM_STEPS_TAC NSM_GROWTH_WRITER_EXEC (39--47) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC WORD_REDUCE_CONV);;


(* A null return reaches the allocation-error handler. *)
let CANDIDATE_NSM_GROW_FAILURE = prove
 (`!pc ms. pc=0xb3a23c /\ aligned 16 ms /\ nonoverlapping (ms,112) (word pc,340)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_growth_mc /\ read PC s = word(pc+256) /\ read SP s = ms /\
         read X0 s = word 0 /\ read X19 s = word 64 /\ read X20 s = word_add ms (word 56) /\ read X21 s = word 1 /\
         read (memory :> bytes64(word_add ms (word 8))) s = word(pc+108))
    (\s. read PC s = word 0xb905c8 /\ read SP s = word_add ms (word 48) /\ read X0 s = word 1 /\ read X1 s = word 64)
    (MAYCHANGE [PC;SP;X0;X1;X8;X9;X19;X20;X21;X29;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add ms (word 56),24)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC NSM_GROWTH_EXEC (1--16) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 h;WORD_ADD_ASSOC_CONSTS] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN TRY(CONV_TAC WORD_BLAST)));;
