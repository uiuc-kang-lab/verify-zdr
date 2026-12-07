(* The fixed-width selected client specializes the reader and has different gates and branch offsets. *)
let client_read_second_mc = define_word_list "client_read_second_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_SECOND_READ_BIN")));;
let CLIENT_SECOND_READ_EXEC = ARM_MK_EXEC_RULE client_read_second_mc;;
let CANDIDATE_CLIENT_SECOND_LOW_ORDER = prove
 (`!pc sp lo hi. aligned 16 sp /\ nonoverlapping (word_add sp (word 192),32) (word pc,1548)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_read_second_mc /\ read PC s=word(pc+136) /\
         read SP s=sp /\ read Q0 s=lo /\ read Q1 s=hi /\ read Q4 s=noise_dh_mask)
    (\s. read PC s=(if lo=word 0 /\ hi=word 0 then word(pc+992) else word(pc+200)) /\
         read (memory :> bytes128(word_add sp (word 192))) s=lo /\
         read (memory :> bytes128(word_add sp (word 208))) s=hi)
    (MAYCHANGE [PC;X8;X9] ,, MAYCHANGE [Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 192),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ARM_SIM_TAC CLIENT_SECOND_READ_EXEC (1--16) THEN
  NOISE_DH_GATE_BRANCH_TAC);;
