(* The pinned model stops at BLR. Establish the target register and all call
   arguments at each real call instruction. The leaf setter is fully decoded. *)
needs "arm/proofs/base.ml";;
let cipher_write_handshake_mc = define_word_list "cipher_write_handshake_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_WRITE_HANDSHAKE_BIN")));;
let cipher_read_handshake_mc = define_word_list "cipher_read_handshake_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_READ_HANDSHAKE_BIN")));;
let cipher_set_mc = define_word_list "cipher_set_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_CIPHER_SET_BIN")));;
let CIPHER_SET_EXEC = ARM_MK_EXEC_RULE cipher_set_mc;;

(* Decode only the call and return slice, under a full-symbol load premise. *)
let cipher_caller_exec mc name offset length =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:(byte list)->num` mc) in
  let start = mk_small_numeral offset in
  let _,slice,exec = mk_sublist_of_mc name mc (start,mk_small_numeral length) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE mc slice offset)) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  let pc = `pc:num` in
  Array.iteri (fun i -> function None -> () | Some th ->
    let inst = MATCH_MP (SPECL [`s:armstate`;mk_comb(mk_comb(`(+):num->num->num`,pc),start)] th) loaded in
    decoded.(offset+i) <- Some(GENL [`s:armstate`;pc] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL inst))))) (snd exec);
  size,decoded;;

let CIPHER_WRITE_CALL_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "cipher_write_call_mc" 488 40;;
let CIPHER_READ_CALL_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "cipher_read_call_mc" 800 40;;

let CANDIDATE_NOISE_CIPHER_SET = prove
 (`!pc obj key lo hi lr.
    nonoverlapping (word pc,12) (obj,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_set_mc /\ read PC s = word pc /\
           read X0 s = obj /\ read X1 s = key /\ read X30 s = lr /\
           read (memory :> bytes128 key) s = lo /\ read (memory :> bytes128(word_add key (word 16))) s = hi)
      (\s. read PC s = lr /\ read (memory :> bytes128 obj) s = lo /\
           read (memory :> bytes128(word_add obj (word 16))) s = hi)
      (MAYCHANGE [PC] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [memory :> bytes(obj,32)] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC CIPHER_SET_EXEC (1--3));;

let CANDIDATE_NOISE_WRITER_CIPHER_CALL = prove
 (`!pc sp fp obj.
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s = word(pc+488) /\
           read X23 s = word 0xbae4f8 /\ read (memory :> bytes64(word 0xbae520)) s = word 0xb42330 /\
           read SP s = sp /\ read X29 s = fp /\ read X22 s = obj)
      (\s. read PC s = word(pc+528) /\ read X8 s = word 0xb42330 /\
           C_ARGUMENTS [obj;word 0;word_add sp (word 32);word 32;word_sub fp (word 1);
                        word 0;word_sub fp (word 80);word 16] s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X26;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CIPHER_WRITE_CALL_EXEC (1--10) THEN
  CONV_TAC WORD_RULE);;

let CANDIDATE_NOISE_READER_CIPHER_CALL = prove
 (`!pc sp fp obj msg.
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word(pc+800) /\
           read X25 s = word 0xbae4f8 /\ read (memory :> bytes64(word 0xbae528)) s = word 0xb41eac /\
           read SP s = sp /\ read X29 s = fp /\ read X23 s = obj /\ read X21 s = msg)
      (\s. read PC s = word(pc+840) /\ read X9 s = word 0xb41eac /\ read X8 s = word_sub fp (word 208) /\
           C_ARGUMENTS [obj;word 0;word_add sp (word 160);word 32;word_add msg (word 32);
                        word 16;word_sub fp (word 17);word 0] s)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CIPHER_READ_CALL_EXEC (1--10) THEN
  CONV_TAC WORD_RULE);;

let cipher_resolver_mc = define_word_list "cipher_resolver_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_CIPHER_RESOLVER_BIN")));;
let CIPHER_RESOLVER_EXEC = ARM_MK_EXEC_RULE cipher_resolver_mc;;
let cipher_constructor_mc = define_word_list "cipher_constructor_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_CIPHER_CONSTRUCTOR_BIN")));;
let CIPHER_CONSTRUCTOR_COMMIT_EXEC =
  cipher_caller_exec cipher_constructor_mc "cipher_constructor_commit_mc" 556 24;;
let CIPHER_WRITE_RETIRE_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "cipher_write_retire_mc" 540 12;;
let CIPHER_READ_RETIRE_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "cipher_read_retire_mc" 844 12;;

(* The zeroed allocator has returned a non-null pointer. The true success branch
   chooses the deployed table and returns the object and vtable pair to Snow. *)
let CANDIDATE_NOISE_CIPHER_RESOLVE_SUCCESS = prove
 (`!pc sp obj lr fp.
    pc = 0xb432b0 /\ ~(val(obj:int64) = 0) /\ aligned 16 sp
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_resolver_mc /\ read PC s = word(pc+52) /\
          read SP s = sp /\ read X0 s = obj /\ read (memory :> bytes64 sp) s = fp /\
          read (memory :> bytes64(word_add sp (word 8))) s = lr)
     (\s. read PC s = lr /\ read X0 s = obj /\ read X1 s = word 0xbae4f8 /\
          read X29 s = fp /\ read SP s = word_add sp (word 16))
     (MAYCHANGE [PC;X1;SP;X29;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC (CONJUNCT2 th) THEN ARM_SIM_TAC CIPHER_RESOLVER_EXEC (1--5) THEN
    REWRITE_TAC[CONJUNCT1 th] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CANDIDATE_NOISE_CIPHER_INSTALL = prove
 (`!pc out obj.
    nonoverlapping (out,56) (word pc,608)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_constructor_mc /\ read PC s = word(pc+556) /\
          read X25 s = out /\ read X28 s = obj /\ read X27 s = word 0xbae4f8)
     (\s. read PC s = word(pc+580) /\
          read (memory :> bytes64(word_add out (word 40))) s = obj /\
          read (memory :> bytes64(word_add out (word 48))) s = word 0xbae4f8)
     (MAYCHANGE [PC;X0;X1] ,, MAYCHANGE [memory :> bytes(out,56)] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC CIPHER_CONSTRUCTOR_COMMIT_EXEC (1--6));;

(* These prefixes lead to the BLR that resets the same cipher after it returns.
   Both PC-relative literal loads compute the address of 32 linked zero bytes. *)
let CANDIDATE_NOISE_WRITER_RETIRE_TARGET = prove
 (`!pc obj. pc = 0xb06eb8 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s = word(pc+540) /\
         read X22 s = obj /\ read X25 s = word 0xb41e90)
    (\s. read PC s = word(pc+552) /\ read X25 s = word 0xb41e90 /\
         read X0 s = obj /\ read X1 s = word 0x202d38)
    (MAYCHANGE [PC;X0;X1] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun addr -> ARM_SIM_TAC CIPHER_WRITE_RETIRE_EXEC (1--3) THEN
    REWRITE_TAC[addr] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CANDIDATE_NOISE_READER_RETIRE_TARGET = prove
 (`!pc obj. pc = 0xb06660 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word(pc+844) /\
         read X23 s = obj /\ read X28 s = word 0xb41e90)
    (\s. read PC s = word(pc+856) /\ read X28 s = word 0xb41e90 /\
         read X0 s = obj /\ read X1 s = word 0x202d38)
    (MAYCHANGE [PC;X0;X1] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun addr -> ARM_SIM_TAC CIPHER_READ_RETIRE_EXEC (1--3) THEN
    REWRITE_TAC[addr] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let cipher_nsm_mc = define_word_list "cipher_nsm_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_CIPHER_NSM_BIN")));;
let CIPHER_NSM_EXEC = ARM_MK_EXEC_RULE cipher_nsm_mc;;
let CIPHER_CONSTRUCTOR_CHOICE_EXEC =
  cipher_caller_exec cipher_constructor_mc "cipher_constructor_choice_mc" 96 20;;

let CANDIDATE_NOISE_CIPHER_CHOICE = prove
 (`!pc resolver. pc = 0xb41254 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_constructor_mc /\ read PC s = word(pc+96) /\
         read X19 s = word 0xbabc88 /\ read X20 s = resolver /\
         read (memory :> bytes64(word 0xbabcb8)) s = word 0xb13d18)
    (\s. read PC s = word(pc+116) /\ read X8 s = word 0xb13d18 /\
         read X0 s = resolver /\ read X1 s = word 0x2012f9)
    (MAYCHANGE [PC;X0;X1;X8;X26] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun addr -> ARM_SIM_TAC CIPHER_CONSTRUCTOR_CHOICE_EXEC (1--5) THEN
    REWRITE_TAC[addr] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CANDIDATE_NOISE_CIPHER_NSM_DELEGATE = prove
 (`!pc tag lr. ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_nsm_mc /\ read PC s = word pc /\
         read X1 s = tag /\ read X30 s = lr)
    (\s. read PC s = word(pc+193944) /\ read X0 s = word 1 /\ read X1 s = tag /\ read X30 s = lr)
    (MAYCHANGE [PC;X0] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CIPHER_NSM_EXEC (1--2));;

let CANDIDATE_NOISE_CIPHER_ALLOC_REQUEST = prove
 (`!pc sp tag lr fp. aligned 16 sp /\ nonoverlapping (sp,16) (word pc,84) /\
    nonoverlapping (sp,16) (tag,1)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_resolver_mc /\ read PC s = word pc /\
         read SP s = word_add sp (word 16) /\ read X1 s = tag /\ read X29 s = fp /\ read X30 s = lr /\
         read (memory :> bytes8 tag) s = word 0)
    (\s. read PC s = word_sub (word pc) (word 213196) /\ read X30 s = word(pc+40) /\
         read SP s = sp /\ read (memory :> bytes64 sp) s = fp /\
         read (memory :> bytes64(word_add sp (word 8))) s = lr)
    (MAYCHANGE [PC;SP;X8;X29;X30] ,, MAYCHANGE [memory :> bytes(sp,16)] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC CIPHER_RESOLVER_EXEC (1--5) THEN
  REWRITE_TAC[WORD_ADD;GSYM(WORD_REDUCE_CONV `word_neg(word 213196:int64)`)] THEN CONV_TAC WORD_RULE);;

let CANDIDATE_NOISE_CIPHER_ALLOC_ZEROED = prove
 (`!pc. ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_resolver_mc /\ read PC s = word(pc+40))
    (\s. read PC s = word_sub (word pc) (word 213200) /\ read X30 s = word(pc+52) /\
         read X0 s = word 32 /\ read X1 s = word 1)
    (MAYCHANGE [PC;X0;X1;X30] ,, MAYCHANGE [events])`,
  GEN_TAC THEN ARM_SIM_TAC CIPHER_RESOLVER_EXEC (1--3) THEN
  REWRITE_TAC[WORD_ADD;GSYM(WORD_REDUCE_CONV `word_neg(word 213200:int64)`)] THEN CONV_TAC WORD_RULE);;

let CANDIDATE_NOISE_CIPHER_RETIRED = prove
 (`!pc obj lr. nonoverlapping (word pc,12) (obj,32)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_set_mc /\ read PC s = word pc /\
         read X0 s = obj /\ read X1 s = word 0x202d38 /\ read X30 s = lr /\
         read (memory :> bytes128(word 0x202d38)) s = word 0 /\
         read (memory :> bytes128(word 0x202d48)) s = word 0)
    (\s. read PC s = lr /\ read (memory :> bytes256 obj) s = word 0)
    (MAYCHANGE [PC] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [memory :> bytes(obj,32)] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CIPHER_SET_EXEC (1--3) THEN
  MP_TAC(READ_MEMORY_MERGE_CONV 1 `read (memory :> bytes256 obj) s3`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
