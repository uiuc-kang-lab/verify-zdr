(* The canonical Nitro request with a byte-string binding and the two absent fields. *)
let nsm_request_wire = new_definition
 `nsm_request_wire (binding:byte list) =
    APPEND [word 161;word 107;word 65;word 116;word 116;word 101;word 115;word 116;word 97;word 116;word 105;word 111;word 110;word 163;word 105;word 117;word 115;word 101;word 114;word 95;word 100;word 97;word 116;word 97;word 88;word 32]
      (APPEND binding [word 101;word 110;word 111;word 110;word 99;word 101;word 246;word 106;word 112;word 117;word 98;word 108;word 105;word 99;word 95;word 107;word 101;word 121;word 246])`;;
let NSM_REQUEST_WIRE_LENGTH = prove
 (`!binding. LENGTH binding = 32 ==> LENGTH (nsm_request_wire binding) = 77`,
  SIMP_TAC[nsm_request_wire;LENGTH_APPEND;LENGTH] THEN ARITH_TAC);;

let NSM_REQUEST_WIRE_INJECTIVE = prove
 (`!a b. nsm_request_wire a = nsm_request_wire b <=> a = b`,
  REWRITE_TAC[nsm_request_wire;APPEND_LCANCEL;APPEND_RCANCEL]);;

(* At the successful return from Request::serialize, take the actual Rust drop
   edge for Some(32-byte Vec). The encoded Vec descriptor is a different object. *)
let CANDIDATE_NSM_SERIALIZED_BINDING_DROP = prove
 (`!pc sp orig binding req cap fd.
    pc = 0xb13ed0 /\ aligned 16 sp
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ read PC s = word(pc+88) /\
         read SP s = sp /\ read X29 s = word_add sp (word 240) /\ read X22 s = orig /\
         read X23 s = word_zx(fd:int32) /\
         read (memory :> bytes64(word_add sp (word 160))) s = word_not(word 0) /\
         read (memory :> bytes64(word_add sp (word 96))) s = cap /\
         read (memory :> bytes64(word_add sp (word 104))) s = req /\
         read (memory :> bytes64(word_add sp (word 112))) s = word 77 /\
         read (memory :> bytes64 orig) s = word 32 /\
         read (memory :> bytes64(word_add orig (word 8))) s = binding)
    (\s. read PC s = word 0xb0f1d8 /\ read X30 s = word(pc+168) /\
         read X0 s = binding /\ read X1 s = word 32 /\ read X2 s = word 1 /\
         read SP s = sp /\ read X19 s = cap /\ read X20 s = req /\
         read X22 s = orig /\ read X23 s = word_zx fd /\ read X24 s = word 77)
    (MAYCHANGE [PC;X0;X1;X2;X8;X9;X19;X20;X24;X30] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
   STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ARM_SIM_TAC NSM_DRIVER_EXEC (1--20) THEN
   REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN
   TRY(CONV_TAC WORD_BLAST)));;

(* The nonce and public-key Vecs are both absent. After releasing the original
   binding, the 77-byte encoded Vec survives the driver's 4096-byte limit. *)
let CANDIDATE_NSM_WIRE_RESPONSE_SHIM = prove
 (`!pc sp orig req cap fd.
    pc = 0xb13ed0 /\ aligned 16 sp
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ read PC s = word(pc+168) /\
         read SP s = sp /\ read X19 s = cap /\ read X20 s = req /\ read X22 s = orig /\
         read X23 s = word_zx(fd:int32) /\ read X24 s = word 77 /\
         read (memory :> bytes64(word_add orig (word 24))) s = word_not(word 0) /\
         read (memory :> bytes64(word_add orig (word 48))) s = word_not(word 0))
    (\s. read PC s = word 0xb0f1e4 /\ read X30 s = word(pc+312) /\ read SP s = sp /\
         read X19 s = cap /\ read X20 s = req /\ read X23 s = word_zx fd /\ read X24 s = word 77)
    (MAYCHANGE [PC;X1;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
   STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ARM_SIM_TAC NSM_DRIVER_EXEC (1--9) THEN
   REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_WIRE_ALLOC_ZEROED = prove
 (`!pc sp req fd. pc = 0xb13ed0
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ read PC s = word(pc+312) /\
         read SP s = sp /\ read X20 s = req /\ read X23 s = word_zx(fd:int32) /\ read X24 s = word 77)
    (\s. read PC s = word 0xb0f1e0 /\ read X0 s = word 12288 /\ read X1 s = word 1 /\
         read X30 s = word(pc+324) /\ read SP s = sp /\ read X20 s = req /\
         read X23 s = word_zx fd /\ read X24 s = word 77)
    (MAYCHANGE [PC;X0;X1;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h -> ARM_SIM_TAC NSM_DRIVER_EXEC (1--3) THEN
   REWRITE_TAC[h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_WIRE_AT_SVC = prove
 (`!pc sp req resp fd binding.
   pc=0xb13ed0 /\ aligned 16 sp /\ ~(val (resp:int64)=0) /\
   LENGTH binding = 32 /\
   ALLPAIRS nonoverlapping [(word_sub sp (word 64),64);(sp,336)] [(word pc,960);(word(pc+479916),68);(req,77)]
   ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) nsm_driver_mc /\ aligned_bytes_loaded s (word(pc+479916)) nsm_ioctl_mc /\
        read PC s = word(pc+324) /\ read SP s = sp /\ read X0 s = resp /\ read X20 s = req /\ read X24 s = word 77 /\
        read X23 s = word_zx(fd:int32) /\
        read (memory :> bytelist(req,77)) s = nsm_request_wire binding)
   (\s. read PC s = word 0xb891ac /\ read SP s = word_sub sp (word 64) /\ read X8 s = word 29 /\
        read X0 s = word_sx fd /\ read X1 s = word 0xffffffffc0200a00 /\ read X2 s = word_add sp (word 8) /\
        read (memory :> bytes64(word_add sp (word 8))) s = req /\ read (memory :> bytes64(word_add sp (word 16))) s = word 77 /\
        read (memory :> bytes64(word_add sp (word 24))) s = resp /\ read (memory :> bytes64(word_add sp (word 32))) s = word 12288 /\
        read (memory :> bytelist(req,77)) s = nsm_request_wire binding /\
        (!other. read (memory :> bytelist(req,77)) s = nsm_request_wire other <=> binding = other))
   (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X8;X22;X29;X30] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes(word_sub sp (word 64),64);memory :> bytes(word_add sp (word 8),32)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NSM_IOCTL_IMAGE] THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_DRIVER_EXEC (1--10) THEN ABBREV_TAC `ip = pc+479916` THEN SUBGOAL_THEN `aligned_bytes_loaded s10 (word ip) nsm_ioctl_mc` ASSUME_TAC THENL [ASM_REWRITE_TAC[NSM_IOCTL_IMAGE];ALL_TAC] THEN ARM_STEPS_TAC NSM_IOCTL_EXEC (11--22) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[NSM_REQUEST_WIRE_INJECTIVE] THEN EXPAND_TAC "ip" THEN REWRITE_TAC[CONJUNCT1 h] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN TRY(CONV_TAC WORD_BLAST)));;
