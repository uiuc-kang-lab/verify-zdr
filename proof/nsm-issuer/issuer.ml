(* AArch64 cutpoints on the selected Nitro evidence, serde and Linux ioctl path. *)
needs "arm/proofs/base.ml";;
(* Complete candidate Nsm::evidence symbol. *)
let nsm_evidence_mc = define_word_list "nsm_evidence_mc" (term_of_bytes (load_file (Sys.getenv "ZDR_NSM_EVIDENCE_BIN")));;
let NSM_EXEC = ARM_MK_EXEC_RULE nsm_evidence_mc;;
let nsm_driver_mc = define_word_list "nsm_driver_mc" (term_of_bytes (load_file (Sys.getenv "ZDR_NSM_DRIVER_BIN")));;
let nsm_slice_exec mc name offset length =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:(byte list)->num` mc) in
  let start = mk_small_numeral offset in
  let _,slice,exec = mk_sublist_of_mc name mc (start,mk_small_numeral length) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE mc slice offset)) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  let pc = `pc:num` in
  Array.iteri (fun i -> function None -> () | Some th ->
    let inst = MATCH_MP (SPECL [`s:armstate`;mk_comb(mk_comb(`(+):num->num->num`,pc),start)] th) loaded in
    decoded.(offset+i) <- Some(GENL [`s:armstate`;pc] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[ADD_CLAUSES;GSYM ADD_ASSOC] (DISCH_ALL inst))))) (snd exec);
  size,decoded;;
let NSM_DRIVER_EXEC = ARM_MK_EXEC_RULE nsm_driver_mc;;
let nsm_ioctl_mc = define_word_list "nsm_ioctl_mc" (term_of_bytes (load_file (Sys.getenv "ZDR_NSM_IOCTL_BIN")));;
let NSM_IOCTL_EXEC = nsm_slice_exec nsm_ioctl_mc "nsm_ioctl_enter_mc" 0 48;;
let nsm_serialize_mc = define_word_list "nsm_serialize_mc" (term_of_bytes (load_file (Sys.getenv "ZDR_NSM_SERIALIZE_BIN")));;
let NSM_SERIALIZE_EXEC = ARM_MK_EXEC_RULE nsm_serialize_mc;;

let CANDIDATE_NSM_REQUEST_ENTRY = prove
 (`!pc sp obj binding out fd lr.
   pc=0xb139a4 /\ aligned 16 sp /\ nonoverlapping (sp,192) (word pc,328) /\ nonoverlapping (sp,192) (obj,5)
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_evidence_mc /\ read PC s = word pc /\ read SP s = word_add sp (word 192) /\
        read X0 s = obj /\ read X1 s = binding /\ read X8 s = out /\ read X30 s = lr /\
        read (memory :> bytes8(word_add obj (word 4))) s = word 0 /\ read (memory :> bytes32 obj) s = fd)
   (\s. read PC s = word 0xb0f1e4 /\ read SP s = sp /\ read X30 s = word(pc+48) /\
        read X20 s = word_zx (fd:int32) /\ read X19 s = out /\ read X21 s = binding /\ read X22 s = obj /\
        read (memory :> bytes64(word_add sp (word 152))) s = lr)
   (MAYCHANGE [PC;SP;X9;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,192)])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
     ARM_SIM_TAC NSM_EXEC (1--12) THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_ALLOC_SIZE = prove
 (`!pc. pc=0xb139a4 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_evidence_mc /\ read PC s = word(pc+48))
   (\s. read PC s = word 0xb0f1d4 /\ read X0 s = word 32 /\ read X1 s = word 1 /\ read X30 s = word(pc+60))
   (MAYCHANGE [PC;X0;X1;X30] ,, MAYCHANGE [events])`,
   GEN_TAC THEN DISCH_THEN(fun eq -> ARM_SIM_TAC NSM_EXEC (1--3) THEN REWRITE_TAC[eq] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

(* The caller has returned from the 32-byte allocator and its pointer is non-null. *)
let CANDIDATE_NSM_REQUEST = prove
 (`!pc sp heap src fd lo hi.
     pc = 0xb139a4 /\ aligned 16 sp /\ ~(val(heap:int64) = 0) /\
     ALLPAIRS nonoverlapping [(heap,32);(sp,192)] [(word pc,328);(word 0x200480,16)] /\
     nonoverlapping (heap,32) (sp,192) /\ nonoverlapping (sp,192) (src,32)
     ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) nsm_evidence_mc /\ read PC s = word(pc+60) /\
             read SP s = sp /\ read X0 s = heap /\ read X21 s = src /\ read X20 s = word_zx (fd:int32) /\
             read (memory :> bytes128 src) s = lo /\ read (memory :> bytes128(word_add src (word 16))) s = hi /\
             read (memory :> bytes128(word 0x200480)) s = word_join (word_not(word 0):int64) (word 32:int64))
        (\s. read PC s = word 0xb13ed0 /\ read X30 s = word(pc+124) /\ read SP s = sp /\
             read X0 s = word_zx (fd:int32) /\ read X1 s = word_add sp (word 64) /\ read X8 s = sp /\
             read X21 s = word 0x8000000000000004 /\
             read (memory :> bytes128 heap) s = lo /\ read (memory :> bytes128(word_add heap (word 16))) s = hi /\
             read (memory :> bytes64(word_add sp (word 64))) s = word 32 /\
             read (memory :> bytes64(word_add sp (word 72))) s = heap /\
             read (memory :> bytes128(word_add sp (word 80))) s = word_join (word_not(word 0):int64) (word 32:int64) /\
             read (memory :> bytes64(word_add sp (word 112))) s = word_not(word 0))
        (MAYCHANGE [PC;X0;X1;X8;X9;X21;X30] ,, MAYCHANGE [Q0;Q1] ,,
         MAYCHANGE [memory :> bytes(heap,32);memory :> bytes(word_add sp (word 64),32);memory :> bytes(word_add sp (word 112),8)] ,,
         MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
   SUBGOAL_THEN `word_add (word_and (word(pc+72)) (word 18446744073709547520)) (word 18446744073700036608):int64 = word 0x200000` ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV);ALL_TAC] THEN
   ARM_SIM_TAC NSM_EXEC (1--16) THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) o REWRITE_RULE[CONJUNCT1 h]) THEN REWRITE_TAC[CONJUNCT1 h] THEN ASM_REWRITE_TAC[] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST)));;

let CANDIDATE_NSM_SERIALIZE_REQUEST = prove
 (`!pc sp req out fd.
   pc=0xb13ed0 /\ aligned 16 sp /\ nonoverlapping (sp,336) (word pc,960)
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ read PC s = word pc /\ read SP s = word_add sp (word 336) /\
        read X0 s = word_zx(fd:int32) /\ read X1 s = req /\ read X8 s = out)
   (\s. read PC s = word 0xb33ae8 /\ read X30 s = word(pc+88) /\ read X0 s = req /\
        read X1 s = word_add sp (word 40) /\ read X8 s = word_add sp (word 160) /\
        read X22 s = req /\ read X21 s = out /\ read X23 s = word_zx fd /\
        read (memory :> bytes64(word_add sp (word 40))) s = word_add sp (word 96) /\
        read (memory :> bytes16(word_add sp (word 48))) s = word 256 /\
        read (memory :> bytes64(word_add sp (word 96))) s = word 0 /\
        read (memory :> bytes64(word_add sp (word 104))) s = word 1 /\
        read (memory :> bytes64(word_add sp (word 112))) s = word 0)
   (MAYCHANGE [PC;SP;X0;X1;X8;X21;X22;X23;X25;X29;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,336)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ARM_SIM_TAC NSM_DRIVER_EXEC (1--22) THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN CONV_TAC WORD_BLAST));;

let CANDIDATE_NSM_RESPONSE_DECODE = prove
 (`!pc sp buf len.
   pc=0xb13ed0 /\ aligned 16 sp /\ nonoverlapping (sp,336) (word pc,960)
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ read PC s = word(pc+372) /\ read SP s = sp /\
        read X29 s = word_add sp (word 240) /\ read X23 s = word 0 /\
        read (memory :> bytes64(word_add sp (word 24))) s = buf /\ read (memory :> bytes64(word_add sp (word 32))) s = len)
   (\s. read PC s = word 0xb33ff8 /\ read X30 s = word(pc+452) /\ read X0 s = word_add sp (word 40) /\
        read X8 s = word_add sp (word 160) /\ read (memory :> bytes64(word_add sp (word 64))) s = buf /\
        read (memory :> bytes64(word_add sp (word 72))) s = len /\ read (memory :> bytes64(word_add sp (word 80))) s = word 0)
   (MAYCHANGE [PC;X0;X8;X9;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 40),56)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ARM_SIM_TAC NSM_DRIVER_EXEC (1--16) THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

(* The 32-byte Vec representation selects the Attestation enum variant. *)
let CANDIDATE_NSM_SERDE_VARIANT = prove
 (`!pc sp req serializer out.
    pc=0xb33ae8 /\ aligned 16 sp /\ nonoverlapping (sp,176) (word pc,1296) /\ nonoverlapping (sp,176) (req,72)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_serialize_mc /\ read PC s = word pc /\ read SP s = word_add sp (word 176) /\
         read X0 s = req /\ read X1 s = serializer /\ read X8 s = out /\ read (memory :> bytes64 req) s = word 32)
    (\s. read PC s = word 0xb39504 /\ read X30 s = word(pc+308) /\ read X0 s = word_add sp (word 96) /\
         read X1 s = serializer /\ read X2 s = word 5 /\ read X3 s = word 0x5ef691 /\ read X4 s = word 11 /\
         read X5 s = word 3 /\ read X20 s = req /\ read X19 s = out)
    (MAYCHANGE [PC;SP;X0;X2;X3;X4;X5;X9;X10;X19;X20;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,176)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
     ARM_SIM_TAC NSM_SERIALIZE_EXEC (1--25) THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

(* A successful preceding serializer result reaches the named field with its actual value address. *)
let nsm_serde_field first =
 let (start,stop,field,offset,len) =
   if first=0 then (308,848,0x5ef69c,0,9)
   else if first=1 then (848,888,0x5ef6a5,24,5) else (888,928,0x5ef6aa,48,10) in
 let t = vsubst [mk_small_numeral start,`start:num`;mk_small_numeral stop,`next:num`;
                 mk_small_numeral field,`field:num`;mk_small_numeral offset,`off:num`;mk_small_numeral len,`n:num`]
 `!pc sp req.
    pc=0xb33ae8 /\ aligned 16 sp /\ nonoverlapping (sp,176) (word pc,1296)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_serialize_mc /\ read PC s = word(pc+start) /\
         read SP s = sp /\ read X29 s = word_add sp (word 128) /\ read X20 s = req /\
         read (memory :> bytes64(word_add sp (word 96))) s = word_not(word 0))
    (\s. read PC s = word 0xb33870 /\ read X30 s = word(pc+next) /\ read X0 s = word_add sp (word 96) /\
         read X1 s = word_add sp (word 48) /\ read X2 s = word field /\ read X3 s = word n /\ read X4 s = word_add req (word off))
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X9;X10;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 48),12)])` in
 prove(t,REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS;WORD_ADD_0] THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
     ARM_SIM_TAC NSM_SERIALIZE_EXEC (1--(if first=0 then 13 else 10)) THEN REWRITE_TAC[CONJUNCT1 h] THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN TRY(CONV_TAC WORD_RULE)));;
let CANDIDATE_NSM_SERDE_USER_DATA = nsm_serde_field 0;;
let CANDIDATE_NSM_SERDE_NONCE = nsm_serde_field 1;;
let CANDIDATE_NSM_SERDE_PUBLIC_KEY = nsm_serde_field 2;;

let nsm_field_mc = define_word_list "nsm_field_mc" (term_of_bytes(load_file (Sys.getenv "ZDR_NSM_FIELD_BIN")));;
let NSM_FIELD_EXEC = ARM_MK_EXEC_RULE nsm_field_mc;;

(* Some(ByteBuf) selects CBOR major type two with precisely the Vec's length. *)
let CANDIDATE_NSM_BINDING_TYPE = prove
 (`!pc sp slot data serializer.
   pc=0xb33870 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_field_mc /\ read PC s = word(pc+336) /\ read X22 s = slot /\
        read X29 s = word_add sp (word 96) /\ read X21 s = serializer /\ read (memory :> bytes64 slot) s = word 32 /\
        read (memory :> bytes64(word_add slot (word 8))) s = data /\ read (memory :> bytes64(word_add slot (word 16))) s = word 32)
   (\s. read PC s = word 0xb335bc /\ read X30 s = word(pc+372) /\ read X0 s = word_add sp (word 64) /\
        read X1 s = serializer /\ read X2 s = word 2 /\ read X3 s = word 32 /\ read X23 s = data /\ read X22 s = word 32)
   (MAYCHANGE [PC;X0;X1;X2;X3;X8;X22;X23;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun eq -> ARM_SIM_TAC NSM_FIELD_EXEC (1--9) THEN
    REWRITE_TAC[eq] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

(* Success from that write passes exactly the 32 source bytes to Vec::write_all. *)
let CANDIDATE_NSM_BINDING_WRITE = prove
 (`!pc sp data serializer writer lo hi.
   pc=0xb33870 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_field_mc /\ read PC s = word(pc+372) /\ read X29 s = word_add sp (word 96) /\
        read X21 s = serializer /\ read X23 s = data /\ read X22 s = word 32 /\
        read (memory :> bytes64 serializer) s = writer /\ read (memory :> bytes64(word_add sp (word 64))) s = word_not(word 0) /\
        read (memory :> bytes128 data) s = lo /\ read (memory :> bytes128(word_add data (word 16))) s = hi)
   (\s. read PC s = word 0xb39fc0 /\ read X30 s = word(pc+572) /\ read X0 s = writer /\ read X1 s = data /\
        read X2 s = word 32 /\ read X8 s = word_add sp (word 64) /\
        read (memory :> bytes128 data) s = lo /\ read (memory :> bytes128(word_add data (word 16))) s = hi)
   (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun eq -> ARM_SIM_TAC NSM_FIELD_EXEC (1--8) THEN
    REWRITE_TAC[eq] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_ABSENT_WRITE = prove
 (`!pc sp slot serializer writer.
   pc=0xb33870 ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_field_mc /\ read PC s = word(pc+336) /\ read X29 s = word_add sp (word 96) /\
        read X22 s = slot /\ read X21 s = serializer /\ read (memory :> bytes64 serializer) s = writer /\
        read (memory :> bytes64 slot) s = word_not(word 0) /\ read (memory :> bytes8(word 0x5ef84d)) s = word 0xf6)
   (\s. read PC s = word 0xb39fc0 /\ read X30 s = word(pc+428) /\ read X0 s = writer /\ read X1 s = word 0x5ef84d /\
        read X2 s = word 1 /\ read X8 s = word_add sp (word 64) /\ read (memory :> bytes8(word 0x5ef84d)) s = word 0xf6)
   (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun eq -> ARM_SIM_TAC NSM_FIELD_EXEC (1--9) THEN
    REWRITE_TAC[eq] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let nsm_cbor_integer_mc = define_word_list "nsm_cbor_integer_mc" (term_of_bytes(load_file (Sys.getenv "ZDR_NSM_CBOR_INTEGER_BIN")));;
let NSM_CBOR_INTEGER_EXEC = ARM_MK_EXEC_RULE nsm_cbor_integer_mc;;
let CANDIDATE_NSM_BINDING_HEADER = prove
 (`!pc sp serializer writer.
   pc=0xb335bc /\ aligned 16 sp /\ nonoverlapping (sp,80) (word pc,356) /\ nonoverlapping (sp,80) (serializer,8)
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_cbor_integer_mc /\ read PC s = word pc /\ read SP s = word_add sp (word 80) /\
        read X1 s = serializer /\ read X2 s = word 2 /\ read X3 s = word 32 /\ read (memory :> bytes64 serializer) s = writer)
   (\s. read PC s = word 0xb39fc0 /\ read X30 s = word(pc+324) /\ read X0 s = writer /\ read X1 s = word_add sp (word 4) /\
        read X2 s = word 2 /\ read (memory :> bytes8(word_add sp (word 4))) s = word 0x58 /\
        read (memory :> bytes8(word_add sp (word 5))) s = word 0x20)
   (MAYCHANGE [PC;SP;X0;X1;X2;X8;X19;X29;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,80)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ARM_SIM_TAC NSM_CBOR_INTEGER_EXEC (1--22) THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

(* The encoded length in X24 decides whether a device buffer is allocated. *)
let CANDIDATE_NSM_REQUEST_LIMIT = prove
 (`!pc n. ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ read PC s = word(pc+236) /\ read X24 s = n)
   (\s. read PC s = if val(n:int64) <= 4096 then word(pc+308) else word(pc+244))
   (MAYCHANGE [PC] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC NSM_DRIVER_EXEC (1--2) THEN
  REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0;GSYM VAL_EQ] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ARITH_TAC);;

(* After allocating the driver response buffer, construct the two Linux iovecs
   and transfer the exact descriptor, request number and stack argument to ioctl. *)
let CANDIDATE_NSM_IOCTL = prove
 (`!pc sp req n resp fd.
    pc = 0xb13ed0 /\ aligned 16 sp /\ ~(val (resp:int64) = 0) /\
    nonoverlapping (sp,336) (word pc,960)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ read PC s = word(pc+324) /\
         read SP s = sp /\ read X0 s = resp /\ read X20 s = req /\ read X24 s = n /\ read X23 s = word_zx(fd:int32))
    (\s. read PC s = word 0xb8917c /\ read X30 s = word(pc+364) /\ read SP s = sp /\
         read X0 s = word_zx fd /\ read X1 s = word 0xc0200a00 /\ read X2 s = word_add sp (word 8) /\
         read (memory :> bytes64(word_add sp (word 8))) s = req /\ read (memory :> bytes64(word_add sp (word 16))) s = n /\
         read (memory :> bytes64(word_add sp (word 24))) s = resp /\ read (memory :> bytes64(word_add sp (word 32))) s = word 12288)
    (MAYCHANGE [PC;X0;X1;X2;X8;X22;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 8),32)])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
   ARM_SIM_TAC NSM_DRIVER_EXEC (1--10) THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST)) );;

let CANDIDATE_NSM_IOCTL_SYSCALL = prove
 (`!pc sp fd msg.
   aligned 16 sp /\ nonoverlapping (sp,64) (word pc,68)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_ioctl_mc /\ read PC s = word pc /\ read SP s = word_add sp (word 64) /\
         read X0 s = word_zx(fd:int32) /\ read X1 s = word 0xc0200a00 /\ read X2 s = msg)
    (\s. read PC s = word(pc+48) /\ read SP s = sp /\ read X8 s = word 29 /\
         read X0 s = word_sx fd /\ read X1 s = word 0xffffffffc0200a00 /\ read X2 s = msg)
    (MAYCHANGE [PC;SP;X0;X1;X3;X4;X5;X8;X29] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,64)])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC NSM_IOCTL_EXEC (1--12) THEN CONV_TAC WORD_BLAST);;

let NSM_IOCTL_IMAGE =
  let image = prove
   (`!s pc code. aligned_bytes_loaded s pc code <=>
      4 divides val pc /\ read (memory :> bytes(pc,LENGTH code)) s = num_of_bytelist code`,
    REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
      SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]) in
  let mc,exec = `nsm_ioctl_mc:byte list`,NSM_IOCTL_EXEC in GENL [`s:armstate`;`a:int64`]
    (REWRITE_RULE[fst exec] (SPECL [`s:armstate`;`a:int64`;mc] image));;

(* From a non-null response allocation to the actual musl SVC instruction. *)
let CANDIDATE_NSM_DEVICE_BOUNDARY = prove
 (`!pc sp req n resp fd.
   pc=0xb13ed0 /\ aligned 16 sp /\ ~(val (resp:int64)=0) /\
   ALLPAIRS nonoverlapping [(word_sub sp (word 64),64);(sp,336)] [(word pc,960);(word(pc+479916),68)]
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ aligned_bytes_loaded s (word(pc+479916)) nsm_ioctl_mc /\
        read PC s = word(pc+324) /\ read SP s = sp /\ read X0 s = resp /\ read X20 s = req /\ read X24 s = n /\
        read X23 s = word_zx(fd:int32))
   (\s. read PC s = word 0xb891ac /\ read SP s = word_sub sp (word 64) /\ read X8 s = word 29 /\
        read X0 s = word_sx fd /\ read X1 s = word 0xffffffffc0200a00 /\ read X2 s = word_add sp (word 8) /\
        read (memory :> bytes64(word_add sp (word 8))) s = req /\ read (memory :> bytes64(word_add sp (word 16))) s = n /\
        read (memory :> bytes64(word_add sp (word 24))) s = resp /\ read (memory :> bytes64(word_add sp (word 32))) s = word 12288)
   (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X8;X22;X29;X30] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes(word_sub sp (word 64),64);memory :> bytes(word_add sp (word 8),32)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NSM_IOCTL_IMAGE] THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_DRIVER_EXEC (1--10) THEN ABBREV_TAC `ip = pc+479916` THEN SUBGOAL_THEN `aligned_bytes_loaded s10 (word ip) nsm_ioctl_mc` ASSUME_TAC THENL [ASM_REWRITE_TAC[NSM_IOCTL_IMAGE];ALL_TAC] THEN ARM_STEPS_TAC NSM_IOCTL_EXEC (11--22) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "ip" THEN REWRITE_TAC[CONJUNCT1 h] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN TRY(CONV_TAC WORD_BLAST)));;

let CANDIDATE_NSM_ATTESTATION_REPLY = prove
 (`!pc sp out descriptor len lr.
    aligned 16 sp /\ nonoverlapping (out,24) (word pc,328) /\ nonoverlapping (out,24) (sp,192)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_evidence_mc /\ read PC s = word(pc+124) /\
         read SP s = sp /\ read X19 s = out /\ read X21 s = word 0x8000000000000004 /\
         read (memory :> bytes64 sp) s = word 0x8000000000000005 /\
         read (memory :> bytes128(word_add sp (word 8))) s = descriptor /\
         read (memory :> bytes64(word_add sp (word 24))) s = len /\
         read (memory :> bytes64(word_add sp (word 152))) s = lr)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
         read (memory :> bytes128 out) s = descriptor /\ read (memory :> bytes64(word_add out (word 16))) s = len)
    (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [Q0] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(out,24)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN ARM_SIM_TAC NSM_EXEC (1--13));;

(* Every decoded response whose top-level tag differs reaches the real poison store. *)
let CANDIDATE_NSM_REJECT = prove
 (`!pc sp obj tag.
   ~(tag = word 0x8000000000000005) /\ aligned 16 sp /\ nonoverlapping (obj,5) (word pc,328)
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_evidence_mc /\ read PC s = word(pc+124) /\
        read SP s = sp /\ read X22 s = obj /\ read X21 s = word 0x8000000000000004 /\
        read (memory :> bytes64 sp) s = tag)
   (\s. read PC s = word(pc+192) /\ read (memory :> bytes8(word_add obj (word 4))) s = word 1)
   (MAYCHANGE [PC;X8;X9;X10] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add obj (word 4),1)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN SUBGOAL_THEN `~(val(word_sub tag (word 0x8000000000000005):int64) = 0)` ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0];ARM_SIM_TAC NSM_EXEC (1--8)]);;

let CANDIDATE_NSM_ERROR_RETURN = prove
 (`!pc sp obj out lr.
   aligned 16 sp /\ nonoverlapping (out,24) (word pc,328) /\ nonoverlapping (out,24) (sp,192) /\
   nonoverlapping (out,24) (obj,5)
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_evidence_mc /\ read PC s = word(pc+280) /\
        read SP s = sp /\ read X19 s = out /\ read (memory :> bytes8(word_add obj (word 4))) s = word 1 /\
        read (memory :> bytes64(word_add sp (word 152))) s = lr)
   (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
        read (memory :> bytes8(word_add obj (word 4))) s = word 1 /\
        read (memory :> bytes64 out) s = word_not(word 0) /\ read (memory :> bytes8(word_add out (word 8))) s = word 19)
   (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(out,24)])`,
   REPEAT STRIP_TAC THEN ARM_SIM_TAC NSM_EXEC (1--9) THEN CONV_TAC WORD_REDUCE_CONV);;

(* The low bit of the stored Rust boolean is set. The actual branch bypasses the driver. *)
let CANDIDATE_NSM_POISONED = prove
 (`!pc sp obj out lr.
   aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,192);(out,24)] [(word pc,328);(obj,5)] /\
   nonoverlapping (sp,192)(out,24)
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_evidence_mc /\ read PC s = word pc /\
        read SP s = word_add sp (word 192) /\ read X0 s = obj /\ read X8 s = out /\ read X30 s = lr /\
        read (memory :> bytes8(word_add obj (word 4))) s = word 1)
   (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
        read (memory :> bytes64 out) s = word_not(word 0) /\ read (memory :> bytes8(word_add out (word 8))) s = word 19)
   (MAYCHANGE [PC;SP;X8;X9;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,192);memory :> bytes(out,24)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN ARM_SIM_TAC NSM_EXEC (1--17) THEN CONV_TAC WORD_REDUCE_CONV);;
