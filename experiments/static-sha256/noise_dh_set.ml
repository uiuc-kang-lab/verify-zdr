(* The Snow setter recomputes its public key for both the install and reset.
   Its private field is overwritten before that fixed-base multiplication. *)
let candidate_snow_set_mc = define_word_list "candidate_snow_set_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_SNOW_SET_BIN")));;
let CANDIDATE_SNOW_SET_EXEC = ARM_MK_EXEC_RULE candidate_snow_set_mc;;
let CANDIDATE_SNOW_SET_COPY_CALL = prove
 (`!pc sp obj src fp lr r19. aligned 16 sp /\ nonoverlapping (sp,128) (word pc,256)
  ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_set_mc /\ read PC s=word pc /\
         read SP s=word_add sp (word 128) /\ C_ARGUMENTS [obj;src;word 32] s /\
         read X19 s=r19 /\ read X29 s=fp /\ read X30 s=lr)
    (\s. read PC s=word(pc+308816) /\ read X30 s=word(pc+44) /\
         read SP s=sp /\ read X19 s=obj /\ read X29 s=word_add sp (word 96) /\
         C_ARGUMENTS [sp;src;word 32] s /\
         read (memory :> bytes64(word_add sp (word 96))) s=fp /\
         read (memory :> bytes64(word_add sp (word 104))) s=lr /\
         read (memory :> bytes64(word_add sp (word 112))) s=r19)
    (MAYCHANGE [PC;SP;X0;X19;X29;X30] ,, MAYCHANGE [Q0] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(sp,128)] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN ARM_SIM_TAC CANDIDATE_SNOW_SET_EXEC (1--11));;
let CANDIDATE_SNOW_SET_PRIVATE = prove
 (`!pc sp obj sk. aligned 16 sp /\ nonoverlapping (sp,128) (obj,64) /\
   ALLPAIRS nonoverlapping [(sp,128);(obj,64)] [(word pc,256)] ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_set_mc /\ read PC s=word(pc+44) /\
         read SP s=sp /\ read X29 s=word_add sp (word 96) /\ read X19 s=obj /\ noise_dh_lanes sp sk s)
    (\s. read PC s=word(pc+14732) /\ read X30 s=word(pc+208) /\ read SP s=sp /\
         read X0 s=word_add sp (word 32) /\ read X8 s=word_add sp (word 64) /\
         noise_dh_lanes obj sk s /\ noise_dh_lanes (word_add sp (word 32)) sk s)
    (MAYCHANGE [PC;X0;X8;X30] ,, MAYCHANGE [Q0;Q1] ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 32),64);memory :> bytes(obj,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;noise_dh_lanes;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_SNOW_SET_EXEC (1--41));;
let CANDIDATE_SNOW_SET_RET = prove
 (`!pc sp obj public fp lr r19. aligned 16 sp /\ nonoverlapping (obj,64) (sp,128) /\
   nonoverlapping (obj,64) (word pc,256) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_set_mc /\ read PC s=word(pc+208) /\
         read SP s=sp /\ read X29 s=word_add sp (word 96) /\ read X19 s=obj /\
         noise_dh_lanes (word_add sp (word 64)) public s /\
         read (memory :> bytes64(word_add sp (word 96))) s=fp /\
         read (memory :> bytes64(word_add sp (word 104))) s=lr /\
         read (memory :> bytes64(word_add sp (word 112))) s=r19)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 128) /\ read X30 s=lr /\ read X29 s=fp /\ read X19 s=r19 /\
         noise_dh_lanes (word_add obj (word 32)) public s)
    (MAYCHANGE [PC;SP;X19;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
     MAYCHANGE [memory :> bytes(word_add obj (word 32),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_dh_lanes;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_SNOW_SET_EXEC (1--6));;
