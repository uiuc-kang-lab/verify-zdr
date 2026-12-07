let client_connect_mc = define_word_list "client_connect_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_CONNECT_BIN")));;
let CLIENT_SECOND_CALL_EXEC = cipher_caller_exec client_connect_mc "client_second_call_mc" 3500 80;;
let CANDIDATE_CLIENT_AUTHENTICATED_SPLIT_CALL = prove
 (`!pc sp v0 v1 v2 v3 p0 p1 p2. aligned 16 sp /\ nonoverlapping (sp,4464)(word pc,5300) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_connect_mc /\ read PC s=word(pc+3500) /\
         read SP s=sp /\
         read X27 s=word_add sp(word 2528) /\
         read(memory :> bytes8(word_add sp(word 3952))) s=word 1 /\
         read(memory :> bytes128(word_add sp(word 2592))) s=v0 /\
         read(memory :> bytes128(word_add sp(word 2608))) s=v1 /\
         read(memory :> bytes128(word_add sp(word 2624))) s=v2 /\
         read(memory :> bytes128(word_add sp(word 2640))) s=v3 /\
         read(memory :> bytes128(word_add sp(word 2016))) s=p0 /\
         read(memory :> bytes128(word_add sp(word 2032))) s=p1 /\
         read(memory :> bytes128(word_add sp(word 2048))) s=p2)
    (\s. read PC s=word(pc+8816) /\
         read X30 s=word(pc+3580) /\
         read SP s=sp /\
         read X0 s=word_add sp(word 3952) /\
         read X1 s=word_add sp(word 2528) /\
         read X2 s=word_add sp(word 1792) /\
         read X3 s=word 1 /\
         read X4 s=word 0 /\
         read(memory :> bytes128(word_add sp(word 1792))) s=v0 /\
         read(memory :> bytes128(word_add sp(word 1808))) s=v1 /\
         read(memory :> bytes128(word_add sp(word 1824))) s=v2 /\
         read(memory :> bytes128(word_add sp(word 1840))) s=v3 /\
         read(memory :> bytes128(word_add sp(word 4416))) s=p0 /\
         read(memory :> bytes128(word_add sp(word 4432))) s=p1 /\
         read(memory :> bytes128(word_add sp(word 4448))) s=p2)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X26;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 1792),64);memory :> bytes(word_add sp(word 4416),48)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_SECOND_CALL_EXEC (1--20));;
let CANDIDATE_CLIENT_SECOND_REJECTS = prove
 (`!pc sp . aligned 16 sp ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_connect_mc /\ read PC s=word(pc+3500) /\
         read SP s=sp /\
         read(memory :> bytes8(word_add sp(word 3952))) s=word 0)
    (\s. read PC s=word(pc+4484))
    (MAYCHANGE [PC;X26] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_SECOND_CALL_EXEC (1--2));;
let CLIENT_SECOND_PRESAVE_EXEC = cipher_caller_exec client_connect_mc "client_second_presave_mc" 3580 40;;
let CLIENT_SECOND_INSTALL_EXEC = cipher_caller_exec client_connect_mc "client_second_install_mc" 3620 124;;
let CANDIDATE_CLIENT_SPLIT_KEY_SAVE = prove
 (`!pc sp k0 k1 k2 k3. aligned 16 sp /\ nonoverlapping (sp,4464)(word pc,5300) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_connect_mc /\ read PC s=word(pc+3580) /\
         read SP s=sp /\
         read(memory :> bytes128(word_add sp(word 3952))) s=k0 /\
         read(memory :> bytes128(word_add sp(word 3968))) s=k1 /\
         read(memory :> bytes128(word_add sp(word 3984))) s=k2 /\
         read(memory :> bytes128(word_add sp(word 4000))) s=k3)
    (\s. read PC s=word(pc+18446744073709550924) /\
         read X30 s=word(pc+3620) /\
         read X0 s=word_add sp(word 1792) /\
         read(memory :> bytes128(word_add sp(word 1488))) s=k0 /\
         read(memory :> bytes128(word_add sp(word 1504))) s=k1 /\
         read(memory :> bytes128(word_add sp(word 1520))) s=k2 /\
         read(memory :> bytes128(word_add sp(word 1536))) s=k3)
    (MAYCHANGE [PC;X0;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 1488),64)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_SECOND_PRESAVE_EXEC (1--10));;
let CANDIDATE_CLIENT_SPLIT_INSTALL = prove
 (`!pc sp k0 k1 k2 k3. aligned 16 sp /\ nonoverlapping (sp,4464)(word pc,5300) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_connect_mc /\ read PC s=word(pc+3620) /\
         read SP s=sp /\
         read(memory :> bytes128(word_add sp(word 1488))) s=k0 /\
         read(memory :> bytes128(word_add sp(word 1504))) s=k1 /\
         read(memory :> bytes128(word_add sp(word 1520))) s=k2 /\
         read(memory :> bytes128(word_add sp(word 1536))) s=k3)
    (\s. read PC s=word(pc+3744) /\
         read(memory :> bytes128(word_add sp(word 4176))) s=k0 /\
         read(memory :> bytes128(word_add sp(word 4192))) s=k1 /\
         read(memory :> bytes128(word_add sp(word 4208))) s=k2 /\
         read(memory :> bytes128(word_add sp(word 4224))) s=k3)
    (MAYCHANGE [PC;X27] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 4176),240)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_SECOND_INSTALL_EXEC (1--31));;
