(* The public-key method returns a slice of the live Snow object. The adapter
   snapshots this slice before invoking the setter a second time to retire the key. *)
let candidate_public_adapter_mc = define_word_list "candidate_public_adapter_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_PUBLIC_ADAPTER_BIN")));;
let CANDIDATE_PUBLIC_ADAPTER_EXEC = ARM_MK_EXEC_RULE candidate_public_adapter_mc;;
let candidate_snow_pubkey_mc = define_word_list "candidate_snow_pubkey_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_SNOW_PUBKEY_BIN")));;
let CANDIDATE_SNOW_PUBKEY_EXEC = ARM_MK_EXEC_RULE candidate_snow_pubkey_mc;;

let CANDIDATE_SNOW_PUBKEY = prove
 (`!pc obj lr. ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_pubkey_mc /\ read PC s=word pc /\
         read X0 s=obj /\ read X30 s=lr)
    (\s. read PC s=lr /\ read X0 s=word_add obj (word 32) /\ read X1 s=word 32)
    (MAYCHANGE [PC;X0;X1] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CANDIDATE_SNOW_PUBKEY_EXEC (1--3));;

let CANDIDATE_PUBLIC_GETTER_CALL = prove
 (`!pc obj. ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_public_adapter_mc /\ read PC s=word(pc+92) /\
         read X20 s=obj /\ read X22 s=word 0xbae3e8 /\
         read(memory :> bytes64(word 0xbae428)) s=word 0xb41ce0)
    (\s. read PC s=word 0xb41ce0 /\ read X0 s=obj /\ read X30 s=word(pc+104))
    (MAYCHANGE [PC;X0;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC (1--3));;

let CANDIDATE_PUBLIC_SNAPSHOT_RESET = prove
 (`!pc sp obj public. pc=0xb0ed6c /\ aligned 16 sp /\
     nonoverlapping (sp,112) (word pc,312)
  ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_public_adapter_mc /\ read PC s=word(pc+104) /\
         read SP s=sp /\ read X0 s=word_add obj (word 32) /\ read X1 s=word 32 /\
         read X20 s=obj /\ read X21 s=word 0xb41bd0 /\
         read(memory :> bytes256(word_add obj (word 32))) s=public)
    (\s. read PC s=word 0xb41bd0 /\ read X30 s=word(pc+140) /\
         C_ARGUMENTS [obj;word 0x202d38;word 32] s /\
         read(memory :> bytes256(word_add sp (word 32))) s=public)
    (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 32),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  UNDISCH_THEN `pc=0xb0ed6c` (fun physical ->
  FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=`public:int256` then noise_writer_split256 th else failwith "public") THEN
  ARM_STEPS_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC (1--9) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REWRITE_TAC[physical] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_BLAST)));;

let CANDIDATE_PUBLIC_RETURN = prove
 (`!pc sp out public fp lr r19 r20 r21 r22. aligned 16 sp /\
   ALLPAIRS nonoverlapping [(sp,112);(out,32)] [(word pc,312)] /\ nonoverlapping (sp,112) (out,32)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_public_adapter_mc /\ read PC s=word(pc+140) /\
         read SP s=sp /\ read X19 s=out /\ read(memory :> bytes256(word_add sp (word 32))) s=public /\
         read(memory :> bytes64(word_add sp (word 64))) s=fp /\ read(memory :> bytes64(word_add sp (word 72))) s=lr /\
         read(memory :> bytes64(word_add sp (word 80))) s=r22 /\ read(memory :> bytes64(word_add sp (word 88))) s=r21 /\
         read(memory :> bytes64(word_add sp (word 96))) s=r20 /\ read(memory :> bytes64(word_add sp (word 104))) s=r19)
    (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp (word 112) /\ read X29 s=fp /\
         read X19 s=r19 /\ read X20 s=r20 /\ read X21 s=r21 /\ read X22 s=r22 /\
         read(memory :> bytes256 out) s=public /\ read(memory :> bytes256 sp) s=word 0)
    (MAYCHANGE [PC;SP;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
      MAYCHANGE [memory :> bytes(sp,32);memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=`public:int256` then noise_writer_split256 th else failwith "public") THEN
  ARM_STEPS_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC (1--39) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT] THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    CONV_TAC(LAND_CONV(READ_MEMORY_MERGE_CONV 5)) THEN ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV]);;
