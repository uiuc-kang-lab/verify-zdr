(* Compiled Noise Primitives::hash adapter in the default ARM64 service. *)
needs "arm/proofs/base.ml";;

let hash_adapter_mc = define_assert_word_list "hash_adapter_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_HASH_ADAPTER_BIN")))
[
  0xd101c3ff; (* +0 *)
  0xa9027bfd; (* +4 *)
  0xa90367fa; (* +8 *)
  0xa9045ff8; (* +12 *)
  0xa90557f6; (* +16 *)
  0xa9064ff4; (* +20 *)
  0x910083fd; (* +24 *)
  0xa9426417; (* +28 *)
  0xaa0403f3; (* +32 *)
  0xaa0303f4; (* +36 *)
  0xaa0203f5; (* +40 *)
  0xaa0103f6; (* +44 *)
  0xaa0803f8; (* +48 *)
  0xf9401b29; (* +52 *)
  0xaa1703e0; (* +56 *)
  0xd63f0120; (* +60 *)
  0xf9401f3a; (* +64 *)
  0xaa1703e0; (* +68 *)
  0xaa1603e1; (* +72 *)
  0xaa1503e2; (* +76 *)
  0xd63f0340; (* +80 *)
  0xaa1703e0; (* +84 *)
  0xaa1403e1; (* +88 *)
  0xaa1303e2; (* +92 *)
  0xd63f0340; (* +96 *)
  0x6f00e400; (* +100 *)
  0xf9402328; (* +104 *)
  0x910003e1; (* +108 *)
  0xaa1703e0; (* +112 *)
  0x52800402; (* +116 *)
  0xad0003e0; (* +120 *)
  0xd63f0100; (* +124 *)
  0xad4007e0; (* +128 *)
  0xad000700; (* +132 *)
  0xa9464ff4; (* +136 *)
  0xa94557f6; (* +140 *)
  0xa9445ff8; (* +144 *)
  0xa94367fa; (* +148 *)
  0xa9427bfd; (* +152 *)
  0x9101c3ff; (* +156 *)
  0xd65f03c0; (* +160 *)
];;

(* The pinned model has no BLR decoder. Slice the actual instruction
 * prefixes out of the bound adapter. Each result stops at its BLR. *)
let hash_slice name offset length =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:(byte list)->num` hash_adapter_mc) in
  let _,_,exec = mk_sublist_of_mc name hash_adapter_mc
    (mk_small_numeral offset,mk_small_numeral length) size in exec;;

let RESET_EXEC = hash_slice "hash_reset_prefix" 0 60;;
let LEFT_EXEC = hash_slice "hash_left_prefix" 64 16;;
let RIGHT_EXEC = hash_slice "hash_right_prefix" 84 12;;
let RESULT_EXEC = hash_slice "hash_result_prefix" 100 24;;

(* The receiver holds a Rust trait object at offsets 32 and 40. Its
 * construction and lifetime are separate obligations. The linked profile
 * checks the values in the selected table against the concrete method symbols. *)
let HASH_RESET_CALL_SETUP = prove
 (`!pc sp receiver obj table reset left nl right nr out fp lr r26 r25 r24 r23 r22 r21 r20 r19.
     aligned 16 sp /\
     nonoverlapping (sp,112) (word pc,60) /\
     nonoverlapping (sp,112) (receiver,48) /\
     nonoverlapping (sp,112) (table,72)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hash_reset_prefix /\ read PC s = word pc /\
            read SP s = word_add sp (word 112) /\ read X8 s = out /\
            read X29 s = fp /\ read X30 s = lr /\
            read X26 s = r26 /\ read X25 s = r25 /\
            read X24 s = r24 /\ read X23 s = r23 /\
            read X22 s = r22 /\ read X21 s = r21 /\
            read X20 s = r20 /\ read X19 s = r19 /\
            C_ARGUMENTS [receiver;left;nl;right;nr] s /\
            read (memory :> bytes64(word_add receiver (word 32))) s = obj /\
            read (memory :> bytes64(word_add receiver (word 40))) s = table /\
            read (memory :> bytes64(word_add table (word 48))) s = reset)
       (\s. read PC s = word(pc + 60) /\ read X9 s = reset /\
            read X0 s = obj /\ read SP s = sp /\ read X23 s = obj /\
            read X25 s = table /\ read X24 s = out /\ read X22 s = left /\
            read X21 s = nl /\ read X20 s = right /\ read X19 s = nr /\
            read (memory :> bytes64(word_add sp (word 32))) s = fp /\
            read (memory :> bytes64(word_add sp (word 40))) s = lr /\
            read (memory :> bytes64(word_add sp (word 48))) s = r26 /\
            read (memory :> bytes64(word_add sp (word 56))) s = r25 /\
            read (memory :> bytes64(word_add sp (word 64))) s = r24 /\
            read (memory :> bytes64(word_add sp (word 72))) s = r23 /\
            read (memory :> bytes64(word_add sp (word 80))) s = r22 /\
            read (memory :> bytes64(word_add sp (word 88))) s = r21 /\
            read (memory :> bytes64(word_add sp (word 96))) s = r20 /\
            read (memory :> bytes64(word_add sp (word 104))) s = r19)
       (MAYCHANGE [PC; SP; X0; X9; X19; X20; X21; X22; X23; X24; X25; X29] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 32),80)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
  ARM_SIM_TAC RESET_EXEC (1--15) THEN CONV_TAC WORD_RULE);;

let HASH_LEFT_INPUT_CALL_SETUP = prove
 (`!pc obj table input left len.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) hash_left_prefix /\ read PC s = word pc /\
            read X23 s = obj /\ read X25 s = table /\ read X22 s = left /\ read X21 s = len /\
            read (memory :> bytes64(word_add table (word 56))) s = input)
       (\s. read PC s = word(pc + 16) /\ read X26 s = input /\
            C_ARGUMENTS [obj;left;len] s)
       (MAYCHANGE [PC; X0; X1; X2; X26] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC LEFT_EXEC (1--4));;

let HASH_RIGHT_INPUT_CALL_SETUP = prove
 (`!pc obj input right len.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) hash_right_prefix /\ read PC s = word pc /\
            read X23 s = obj /\ read X26 s = input /\ read X20 s = right /\ read X19 s = len)
       (\s. read PC s = word(pc + 12) /\ read X26 s = input /\ C_ARGUMENTS [obj;right;len] s)
       (MAYCHANGE [PC; X0; X1; X2] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC RIGHT_EXEC (1--3));;

let HASH_RESULT_CALL_SETUP = prove
 (`!pc sp obj table resultfn.
     aligned 16 sp /\ nonoverlapping (sp,32) (word pc,24)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hash_result_prefix /\ read PC s = word pc /\
            read SP s = sp /\ read X23 s = obj /\ read X25 s = table /\
            read (memory :> bytes64(word_add table (word 64))) s = resultfn)
       (\s. read PC s = word(pc + 24) /\ read X8 s = resultfn /\
            C_ARGUMENTS [obj;sp;word 32] s)
       (MAYCHANGE [PC; X0; X1; X2; X8] ,, MAYCHANGE [Q0] ,,
        MAYCHANGE [memory :> bytes(sp,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
  ARM_SIM_TAC RESULT_EXEC (1--6));;

let hash_resolver_mc = define_assert_word_list "hash_resolver_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_HASH_RESOLVER_BIN")))
[
  0xa9bf7bfd; (* +0 *)
  0x910003fd; (* +4 *)
  0x39400028; (* +8 *)
  0x7100051f; (* +12 *)
  0x540002c0; (* +16 *)
  0x35000568; (* +20 *)
  0x97ff3432; (* +24 *)
  0x52800e00; (* +28 *)
  0x52800101; (* +32 *)
  0x97ff342b; (* +36 *)
  0xb4000520; (* +40 *)
  0x6f00e400; (* +44 *)
  0xb0ffb608; (* +48 *)
  0x913c4108; (* +52 *)
  0xad400901; (* +56 *)
  0x3901a01f; (* +60 *)
  0xd503201f; (* +64 *)
  0x10364c01; (* +68 *)
  0x3c858000; (* +72 *)
  0x3c848000; (* +76 *)
  0x3c838000; (* +80 *)
  0x3c828000; (* +84 *)
  0xad000801; (* +88 *)
  0xf900101f; (* +92 *)
  0xa8c17bfd; (* +96 *)
  0xd65f03c0; (* +100 *)
  0x97ff341e; (* +104 *)
  0x52801c00; (* +108 *)
  0x52800201; (* +112 *)
  0x97ff3417; (* +116 *)
  0xb4000300; (* +120 *)
  0x6f00e400; (* +124 *)
  0xd503201f; (* +128 *)
  0x10c9d248; (* +132 *)
  0x3903401f; (* +136 *)
  0xa9047c1f; (* +140 *)
  0xad028000; (* +144 *)
  0xad038000; (* +148 *)
  0xad048000; (* +152 *)
  0xad058000; (* +156 *)
  0xad400101; (* +160 *)
  0xad000001; (* +164 *)
  0xad410102; (* +168 *)
  0xad010002; (* +172 *)
  0xd503201f; (* +176 *)
  0x10364b41; (* +180 *)
  0xa8c17bfd; (* +184 *)
  0xd65f03c0; (* +188 *)
  0xaa1f03e0; (* +192 *)
  0xa8c17bfd; (* +196 *)
  0xd65f03c0; (* +200 *)
  0x52800100; (* +204 *)
  0x52800e01; (* +208 *)
  0x94013ad2; (* +212 *)
  0x52800200; (* +216 *)
  0x52801c01; (* +220 *)
  0x94013acf; (* +224 *)
];;

let RESOLVER_EXEC = ARM_MK_EXEC_RULE hash_resolver_mc;;

let SHA256_RESOLVER_SELECT = prove
 (`!pc sp choice lr.
     aligned 16 sp /\ nonoverlapping (sp,16) (word pc,228) /\
     nonoverlapping (sp,16) (choice,1)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hash_resolver_mc /\
            read PC s = word pc /\ read SP s = word_add sp (word 16) /\
            read X1 s = choice /\ read X30 s = lr /\
            read (memory :> bytes8 choice) s = word 0)
       (\s. read PC s = word(pc + 24) /\ read SP s = sp /\
            read (memory :> bytes64(word_add sp (word 8))) s = lr)
       (MAYCHANGE [PC; SP; X8; X29] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [memory :> bytes(sp,16)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC RESOLVER_EXEC (1--6));;

(* Successful allocation branch, through initialization and return of the
 * (data, vtable) pair. The linked image check resolves the ADR destination.
 * An ordinary return by the allocator with fresh writable storage is still
 * required to reach this precondition. *)
let SHA256_RESOLVER_RETURNS_TABLE = prove
 (`!pc sp obj lr fp.
     aligned 16 sp /\ ~(val obj = 0) /\
     nonoverlapping (obj,112) (word pc,228) /\ nonoverlapping (obj,112) (sp,16)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hash_resolver_mc /\
            read PC s = word(pc + 40) /\ read X0 s = obj /\ read SP s = sp /\
            read (memory :> bytes64 sp) s = fp /\
            read (memory :> bytes64(word_add sp (word 8))) s = lr)
       (\s. read PC s = lr /\ read X0 s = obj /\ read X1 s = word(pc + 444868) /\
            read SP s = word_add sp (word 16) /\ read X29 s = fp)
       (MAYCHANGE [PC; SP; X1; X8; X29; X30] ,, MAYCHANGE [Q0; Q1; Q2] ,,
        MAYCHANGE [memory :> bytes(obj,112)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC RESOLVER_EXEC (1--16) THEN
  CONV_TAC WORD_RULE);;

(* After the initializer shim returns, the allocator receives the exact
 * SHA-256 object size and alignment. The BL displacement is PC-relative. *)
let SHA256_ALLOCATOR_CALL = prove
 (`!pc. ensures arm
    (\s. aligned_bytes_loaded s (word pc) hash_resolver_mc /\ read PC s = word(pc + 28))
    (\s. read PC s = word(pc + (2 EXP 64 - 208688)) /\
         read X30 s = word(pc + 40) /\ C_ARGUMENTS [word 112;word 8] s)
    (MAYCHANGE [PC; X0; X1; X30] ,, MAYCHANGE [events])`,
  GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC RESOLVER_EXEC (1--3) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HASH_RETURN_EXEC = hash_slice "hash_return_suffix" 128 36;;

(* Restore the eight live callee-saved registers, FP, SP and the return
 * address. The two digest halves are copied to out and remain in the
 * released adapter frame. *)
let HASH_RETURN_FRAME = prove
 (`!pc sp out lo hi fp lr x19 x20 x21 x22 x23 x24 x25 x26.
     aligned 16 sp /\ nonoverlapping (out,32) (word pc,36) /\
     nonoverlapping (out,32) (sp,112)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hash_return_suffix /\ read PC s = word pc /\
            read SP s = sp /\ read X24 s = out /\
            read (memory :> bytes128 sp) s = lo /\
            read (memory :> bytes128(word_add sp (word 16))) s = hi /\
            read (memory :> bytes64(word_add sp (word 32))) s = fp /\
            read (memory :> bytes64(word_add sp (word 40))) s = lr /\
            read (memory :> bytes64(word_add sp (word 48))) s = x26 /\
            read (memory :> bytes64(word_add sp (word 56))) s = x25 /\
            read (memory :> bytes64(word_add sp (word 64))) s = x24 /\
            read (memory :> bytes64(word_add sp (word 72))) s = x23 /\
            read (memory :> bytes64(word_add sp (word 80))) s = x22 /\
            read (memory :> bytes64(word_add sp (word 88))) s = x21 /\
            read (memory :> bytes64(word_add sp (word 96))) s = x20 /\
            read (memory :> bytes64(word_add sp (word 104))) s = x19)
       (\s. read PC s = lr /\ read X30 s = lr /\ read SP s = word_add sp (word 112) /\
            read X29 s = fp /\ read X19 s = x19 /\ read X20 s = x20 /\
            read X21 s = x21 /\ read X22 s = x22 /\ read X23 s = x23 /\
            read X24 s = x24 /\ read X25 s = x25 /\ read X26 s = x26 /\
            read (memory :> bytes128 out) s = lo /\
            read (memory :> bytes128(word_add out (word 16))) s = hi /\
            read (memory :> bytes128 sp) s = lo /\
            read (memory :> bytes128(word_add sp (word 16))) s = hi)
       (MAYCHANGE [PC; SP; X19; X20; X21; X22; X23; X24; X25; X26; X29; X30] ,,
        MAYCHANGE [Q0; Q1] ,, MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC HASH_RETURN_EXEC (1--9));;

let constructor_bytes = load_file (Sys.getenv "ZDR_HASH_CONSTRUCTOR_BIN");;

let capture_mc = define_assert_word_list "capture_mc"
  (term_of_bytes (Bytes.sub constructor_bytes 116 28))
  [0xb4001280; 0xf9401a68; 0xaa0003fa; 0xaa0103fb; 0x90ffb601; 0x91370021; 0xaa1403e0];;
let CAPTURE_EXEC = ARM_MK_EXEC_RULE capture_mc;;

let commit_mc = define_assert_word_list "commit_mc"
  (term_of_bytes (Bytes.sub constructor_bytes 740 28))
  [0xf94007e8; 0xa9005b35; 0xaa1403e0; 0xa9016337; 0xaa1303e1; 0xa9026f3a; 0xa903233c];;
let COMMIT_EXEC = ARM_MK_EXEC_RULE commit_mc;;

let choice_mc = define_assert_word_list "choice_mc"
  (term_of_bytes (Bytes.sub constructor_bytes 84 28))
  [0xb4001300; 0xf9401668; 0xaa0003f7; 0xaa0103f8; 0x90ffb601; 0x91370021; 0xaa1403e0];;
let CHOICE_EXEC = ARM_MK_EXEC_RULE choice_mc;;

let nsm_bytes = load_file (Sys.getenv "ZDR_HASH_NSM_BIN");;

let delegate_mc = define_assert_word_list "delegate_mc"
  (term_of_bytes (Bytes.sub nsm_bytes 0 8))
  [0x52800020; 0x1400b8fc];;
let DELEGATE_EXEC = ARM_MK_EXEC_RULE delegate_mc;;

let NSM_HASH_DELEGATE = prove
 (`!pc choice. ensures arm
    (\s. aligned_bytes_loaded s (word pc) delegate_mc /\ read PC s = word pc /\ read X1 s = choice)
    (\s. read PC s = word(pc + 189428) /\ read X0 s = word 1 /\ read X1 s = choice)
    (MAYCHANGE [PC; X0] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC DELEGATE_EXEC (1--2));;

let CONSTRUCTOR_CAPTURES_HASH = prove
 (`!pc obj table resolver cipherfn.
    ~(val obj = 0) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) capture_mc /\ read PC s = word pc /\
         read X0 s = obj /\ read X1 s = table /\ read X19 s = resolver /\
         read (memory :> bytes64(word_add resolver (word 48))) s = cipherfn)
    (\s. read PC s = word(pc + 28) /\ read X26 s = obj /\ read X27 s = table)
    (MAYCHANGE [PC; X0; X1; X8; X26; X27] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CAPTURE_EXEC (1--7));;

let CONSTRUCTOR_STORES_HASH = prove
 (`!pc sp dest obj table.
    aligned 16 sp /\ nonoverlapping (dest,64) (word pc,28)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) commit_mc /\ read PC s = word pc /\
          read X25 s = dest /\ read X26 s = obj /\ read X27 s = table /\ read SP s = sp)
     (\s. read PC s = word(pc + 28) /\
          read (memory :> bytes64(word_add dest (word 32))) s = obj /\
          read (memory :> bytes64(word_add dest (word 40))) s = table)
     (MAYCHANGE [PC; X0; X1; X8] ,, MAYCHANGE [memory :> bytes(dest,64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC COMMIT_EXEC (1--7));;

(* Linked address of the constructor's SHA256 request. Resolve the ADRP/add
 * using the actual instruction page. The ELF check also binds the byte at
 * the resulting address and the method slot in the production resolver table. *)
let CONSTRUCTOR_REQUESTS_SHA256 = prove
 (`!pc dh resolver_data.
    pc = 0xb4072c /\ ~(val dh = 0) ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) choice_mc /\ read PC s = word pc /\
           read X0 s = dh /\ read X19 s = word 0xbab860 /\ read X20 s = resolver_data /\
           read (memory :> bytes64(word 0xbab888)) s = word 0xb12e70)
      (\s. read PC s = word(pc + 28) /\ read X8 s = word 0xb12e70 /\
           C_ARGUMENTS [resolver_data;word 0x200dc0] s)
      (MAYCHANGE [PC; X0; X1; X8; X23; X24] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pre ->
    ASSUME_TAC (CONJUNCT2 pre) THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CHOICE_EXEC (1--7) THEN
    REWRITE_TAC[CONJUNCT1 pre] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]));;

let sha256_reset_mc = define_assert_word_list "sha256_reset_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_HASH_RESET_BIN")))
  [0x90ffb608; 0x913c4108; 0x6f00e400; 0xad400901; 0xad000801; 0xad010000; 0xad020000; 0x3c859000; 0xd65f03c0];;
let SHA256_RESET_EXEC = ARM_MK_EXEC_RULE sha256_reset_mc;;

(* Concrete reset method selected by vtable slot 48. The two 128-bit views
 * encode the eight SHA-256 IV words in the linked little-endian layout. *)
let SHA256_RESET_SUBROUTINE = prove
 (`!pc obj lr.
    pc = 0xb420c4 /\ nonoverlapping (obj,105) (word pc,36)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) sha256_reset_mc /\ read PC s = word pc /\
           read X0 s = obj /\ read X30 s = lr /\
           read (memory :> bytes128(word 0x202f10)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
           read (memory :> bytes128(word 0x202f20)) s = word 0x5be0cd191f83d9ab9b05688c510e527f)
      (\s. read PC s = lr /\
           read (memory :> bytes128 obj) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
           read (memory :> bytes128(word_add obj (word 16))) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
           read (memory :> bytes128(word_add obj (word 32))) s = word 0 /\
           read (memory :> bytes128(word_add obj (word 48))) s = word 0 /\
           read (memory :> bytes128(word_add obj (word 64))) s = word 0 /\
           read (memory :> bytes128(word_add obj (word 80))) s = word 0 /\
           read (memory :> bytes128(word_add obj (word 89))) s = word 0)
      (MAYCHANGE [PC; X8] ,, MAYCHANGE [Q0; Q1; Q2] ,,
       MAYCHANGE [memory :> bytes(obj,105)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pre ->
    ASSUME_TAC (CONJUNCT2 pre) THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC SHA256_RESET_EXEC (1--2) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(lhs(concl th)) &&
         rator(lhs(concl th)) = `read X8`
      then ASSUME_TAC(CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
                         (REWRITE_RULE[CONJUNCT1 pre] th))
      else failwith "expected X8 address") THEN
    ARM_STEPS_TAC SHA256_RESET_EXEC (3--7) THEN
    let split th = CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)
      (REWRITE_RULE[READ_MEMORY_BYTESIZED_UNSPLIT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th) in
    FIRST_X_ASSUM(fun th ->
      if concl th = `read (memory :> bytes128(word_add obj (word 80))) s7 = word 0`
      then STRIP_ASSUME_TAC(split th) else failwith "expected zero store") THEN
    ARM_STEPS_TAC SHA256_RESET_EXEC [8;9] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `read (memory :> bytes128(word_add obj (word 89))) s9 = word 0`
      then STRIP_ASSUME_TAC(split th) else failwith "expected final zero store") THEN
    REWRITE_TAC[READ_MEMORY_BYTESIZED_UNSPLIT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]));;
