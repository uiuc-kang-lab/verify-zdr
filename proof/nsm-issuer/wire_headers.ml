(* Native serde struct-variant and compact CBOR major-type encoder. *)
let nsm_wire_variant_mc = define_word_list "nsm_wire_variant_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_NSM_VARIANT_BIN")));;
let NSM_WIRE_VARIANT_EXEC = ARM_MK_EXEC_RULE nsm_wire_variant_mc;;
let nsm_wire_u32_mc = define_word_list "nsm_wire_u32_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_NSM_U32_BIN")));;
let NSM_WIRE_U32_EXEC = ARM_MK_EXEC_RULE nsm_wire_u32_mc;;

let CANDIDATE_NSM_WIRE_OUTER_MAP = prove
 (`!pc sp serializer vec result name.
    pc = 0xb39504 /\ aligned 16 sp /\
    nonoverlapping (sp,144) (word pc,424) /\ nonoverlapping (sp,144) (serializer,10)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_wire_variant_mc /\ read PC s = word pc /\
         read SP s = word_add sp (word 144) /\ read X0 s = result /\ read X1 s = serializer /\
         read X2 s = word 5 /\ read X3 s = name /\ read X4 s = word 11 /\ read X5 s = word 3 /\
         read (memory :> bytes64 serializer) s = vec /\
         read (memory :> bytes8(word_add serializer (word 9))) s = word 1)
    (\s. read PC s = word 0xb39fc0 /\ read X0 s = vec /\ read X1 s = sp /\ read X2 s = word 1 /\
         read (memory :> bytes8 sp) s = word 0xa1 /\ read X30 s = word(pc+92) /\
         read X8 s = word_add sp (word 32) /\ read X19 s = result /\ read X20 s = serializer /\
         read X21 s = word 3 /\ read X22 s = vec /\ read X23 s = word 11 /\ read X24 s = name)
    (MAYCHANGE [PC;SP;X0;X1;X2;X8;X19;X20;X21;X22;X23;X24;X25;X29;X30] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,144)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ARM_SIM_TAC NSM_WIRE_VARIANT_EXEC (1--23) THEN REWRITE_TAC[CONJUNCT1 h] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_WIRE_VARIANT_NAME_HEADER = prove
 (`!pc sp serializer vec name.
    pc = 0xb39504 /\ aligned 16 sp ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_wire_variant_mc /\ read PC s = word(pc+92) /\
         read SP s = sp /\ read X20 s = serializer /\ read X22 s = vec /\
         read X23 s = word 11 /\ read X24 s = name /\
         read (memory :> bytes64(word_add sp (word 32))) s = word_not(word 0) /\
         read (memory :> bytes8(word_add serializer (word 8))) s = word 0)
    (\s. read PC s = word 0xb393c8 /\ read X0 s = word_add sp (word 32) /\
         read X1 s = vec /\ read X2 s = word 3 /\ read X3 s = word 11 /\
         read X24 s = name /\ read X30 s = word(pc+312))
    (MAYCHANGE [PC;X0;X1;X2;X3;X8;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
    STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ARM_SIM_TAC NSM_WIRE_VARIANT_EXEC (1--10) THEN
    REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_WIRE_VARIANT_NAME_BYTES = prove
 (`!pc sp vec name.
    pc = 0xb39504 /\ aligned 16 sp ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_wire_variant_mc /\ read PC s = word(pc+312) /\
         read SP s = sp /\ read X22 s = vec /\ read X23 s = word 11 /\ read X24 s = name /\
         read (memory :> bytes64(word_add sp (word 32))) s = word_not(word 0))
    (\s. read PC s = word 0xb39fc0 /\ read X0 s = vec /\ read X1 s = name /\
         read X2 s = word 11 /\ read X8 s = word_add sp (word 32) /\ read X30 s = word(pc+408))
    (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
    STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ARM_SIM_TAC NSM_WIRE_VARIANT_EXEC (1--8) THEN
    REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_WIRE_INNER_MAP = prove
 (`!pc sp vec. pc = 0xb39504 /\ aligned 16 sp ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_wire_variant_mc /\ read PC s = word(pc+408) /\
         read SP s = sp /\ read X21 s = word 3 /\ read X22 s = vec /\
         read (memory :> bytes64(word_add sp (word 32))) s = word_not(word 0))
    (\s. read PC s = word 0xb393c8 /\ read X0 s = word_add sp (word 32) /\
         read X1 s = vec /\ read X2 s = word 5 /\ read X3 s = word 3 /\ read X30 s = word(pc+268))
    (MAYCHANGE [PC;X0;X1;X2;X3;X8;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
    STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ARM_SIM_TAC NSM_WIRE_VARIANT_EXEC (1--11) THEN
    REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_WIRE_FIELD_HEADER = prove
 (`!pc sp fields serializer vec result name count value.
    pc = 0xb33870 /\ aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,160)]
      [(word pc,632);(fields,8);(serializer,9)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_field_mc /\ read PC s = word pc /\
         read SP s = word_add sp (word 160) /\ read X0 s = result /\ read X1 s = fields /\
         read X2 s = name /\ read X3 s = count /\ read X4 s = value /\
         read (memory :> bytes64 fields) s = serializer /\ read (memory :> bytes64 serializer) s = vec /\
         read (memory :> bytes8(word_add serializer (word 8))) s = word 0)
    (\s. read PC s = word 0xb393c8 /\ read X0 s = word_add sp (word 64) /\
         read X1 s = vec /\ read X2 s = word 3 /\ read X3 s = count /\ read X30 s = word(pc+140) /\
         read X19 s = result /\ read X20 s = fields /\ read X21 s = serializer /\
         read X22 s = value /\ read X23 s = name /\ read X24 s = count)
    (MAYCHANGE [PC;SP;X0;X1;X2;X8;X19;X20;X21;X22;X23;X24;X29;X30] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,160)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN DISCH_THEN(fun h ->
    STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ARM_SIM_TAC NSM_FIELD_EXEC (1--18) THEN
    REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

let CANDIDATE_NSM_WIRE_FIELD_NAME_BYTES = prove
 (`!pc sp serializer vec name count.
    pc = 0xb33870 /\ aligned 16 sp ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_field_mc /\ read PC s = word(pc+140) /\
         read SP s = sp /\ read X29 s = word_add sp (word 96) /\ read X21 s = serializer /\
         read X23 s = name /\ read X24 s = count /\ read (memory :> bytes64 serializer) s = vec /\
         read (memory :> bytes64(word_add sp (word 64))) s = word_not(word 0))
    (\s. read PC s = word 0xb39fc0 /\ read X0 s = vec /\ read X1 s = name /\
         read X2 s = count /\ read X8 s = word_add sp (word 64) /\ read X30 s = word(pc+172))
    (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
    STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ARM_SIM_TAC NSM_FIELD_EXEC (1--8) THEN
    REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;

(* Each pair below is a concrete call made by this serializer. *)
let nsm_wire_compact_header major count octet =
  let args = [mk_small_numeral major,`kind:num`;mk_small_numeral count,`count:num`;
              mk_small_numeral octet,`octet:num`] in
  prove(vsubst args
   `!pc sp vec result. pc = 0xb393c8 /\ aligned 16 sp /\ nonoverlapping (sp,64) (word pc,296)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_wire_u32_mc /\ read PC s = word pc /\
         read SP s = word_add sp (word 64) /\ read X0 s = result /\ read X1 s = vec /\
         read X2 s = word kind /\ read X3 s = word count)
    (\s. read PC s = word 0xb39fc0 /\ read X0 s = vec /\ read X1 s = word_add sp (word 56) /\
         read X2 s = word 1 /\ read (memory :> bytes8(word_add sp (word 56))) s = word octet /\
         read X8 s = sp /\ read X19 s = result /\ read X30 s = word(pc+80))
    (MAYCHANGE [PC;SP;X0;X1;X2;X8;X9;X19;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,64)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
      STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ARM_SIM_TAC NSM_WIRE_U32_EXEC (1--20) THEN
      REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;
let CANDIDATE_NSM_WIRE_ATTESTATION_HEADER = nsm_wire_compact_header 3 11 0x6b;;
let CANDIDATE_NSM_WIRE_THREE_FIELDS = nsm_wire_compact_header 5 3 0xa3;;
let CANDIDATE_NSM_WIRE_USER_DATA_HEADER = nsm_wire_compact_header 3 9 0x69;;
let CANDIDATE_NSM_WIRE_NONCE_HEADER = nsm_wire_compact_header 3 5 0x65;;
let CANDIDATE_NSM_WIRE_PUBLIC_KEY_HEADER = nsm_wire_compact_header 3 10 0x6a;;
