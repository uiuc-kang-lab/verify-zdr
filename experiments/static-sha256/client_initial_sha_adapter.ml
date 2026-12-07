(* The client dispatches all four SHA calls through a Snow trait object.
   The returned digest occupies both the caller buffer and the local scratch. *)
let client_initial_hash_mc = define_word_list "client_initial_hash_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_HASH_BIN")));;
let CLIENT_INITIAL_HASH_EXEC = ARM_MK_EXEC_RULE client_initial_hash_mc;;

let client_initial_hash_bank = new_definition
 `client_initial_hash_bank (bank:num->int64) s <=>
    read X19 s=bank 19 /\ read X20 s=bank 20 /\ read X21 s=bank 21 /\
    read X22 s=bank 22 /\ read X23 s=bank 23 /\ read X24 s=bank 24 /\
    read X25 s=bank 25 /\ read X26 s=bank 26 /\ read X29 s=bank 29`;;

let client_initial_hash_spills = new_definition
 `client_initial_hash_spills (sp:int64) (bank:num->int64) lr s <=>
    read(memory :> bytes64(word_add sp(word 32))) s=bank 29 /\
    read(memory :> bytes64(word_add sp(word 40))) s=lr /\
    read(memory :> bytes64(word_add sp(word 48))) s=bank 26 /\
    read(memory :> bytes64(word_add sp(word 56))) s=bank 25 /\
    read(memory :> bytes64(word_add sp(word 64))) s=bank 24 /\
    read(memory :> bytes64(word_add sp(word 72))) s=bank 23 /\
    read(memory :> bytes64(word_add sp(word 80))) s=bank 22 /\
    read(memory :> bytes64(word_add sp(word 88))) s=bank 21 /\
    read(memory :> bytes64(word_add sp(word 96))) s=bank 20 /\
    read(memory :> bytes64(word_add sp(word 104))) s=bank 19`;;

let CLIENT_INITIAL_HASH_RESET_CALL = prove
 (`!pc sp receiver obj table reset out left nl right nr bank lr.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,112)] [(word pc,164);(receiver,48);(table,72)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_initial_hash_mc /\ read PC s=word pc /\
          read SP s=word_add sp(word 112) /\ C_ARGUMENTS [receiver;left;nl;right;nr] s /\
          read X8 s=out /\ read X30 s=lr /\ client_initial_hash_bank bank s /\
          read(memory :> bytes64(word_add receiver(word 32))) s=obj /\
          read(memory :> bytes64(word_add receiver(word 40))) s=table /\
          read(memory :> bytes64(word_add table(word 48))) s=reset)
     (\s. read PC s=reset /\ read X0 s=obj /\ read X30 s=word(pc+64) /\ read SP s=sp /\
          read X19 s=nr /\ read X20 s=right /\ read X21 s=nl /\ read X22 s=left /\
          read X23 s=obj /\ read X24 s=out /\ read X25 s=table /\ client_initial_hash_spills sp bank lr s)
     (MAYCHANGE [PC;SP;X0;X9;X19;X20;X21;X22;X23;X24;X25;X29;X30] ,,
      MAYCHANGE [memory :> bytes(word_add sp(word 32),80)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[client_initial_hash_bank;client_initial_hash_spills;ALLPAIRS;ALL;C_ARGUMENTS] THEN
  STRIP_TAC THEN ARM_SIM_TAC CLIENT_INITIAL_HASH_EXEC (1--16) THEN CONV_TAC WORD_RULE);;

let CLIENT_INITIAL_HASH_LEFT_CALL = prove
 (`!pc obj table input src n. ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_initial_hash_mc /\ read PC s=word(pc+64) /\
          read X23 s=obj /\ read X25 s=table /\ read X22 s=src /\ read X21 s=n /\
          read(memory :> bytes64(word_add table(word 56))) s=input)
     (\s. read PC s=input /\ read X26 s=input /\ read X30 s=word(pc+84) /\ C_ARGUMENTS [obj;src;n] s)
     (MAYCHANGE [PC;X0;X1;X2;X26;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_INITIAL_HASH_EXEC (1--5));;

let CLIENT_INITIAL_HASH_RIGHT_CALL = prove
 (`!pc obj input src n. ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_initial_hash_mc /\ read PC s=word(pc+84) /\
          read X23 s=obj /\ read X20 s=src /\ read X19 s=n /\ read X26 s=input)
     (\s. read PC s=input /\ read X30 s=word(pc+100) /\ C_ARGUMENTS [obj;src;n] s)
     (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_INITIAL_HASH_EXEC (1--4));;

let CLIENT_INITIAL_HASH_RESULT_CALL = prove
 (`!pc sp obj table result. aligned 16 sp /\ nonoverlapping(sp,32)(word pc,164)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_initial_hash_mc /\ read PC s=word(pc+100) /\
          read SP s=sp /\ read X23 s=obj /\ read X25 s=table /\
          read(memory :> bytes64(word_add table(word 64))) s=result)
     (\s. read PC s=result /\ read X30 s=word(pc+128) /\ C_ARGUMENTS [obj;sp;word 32] s /\
          read(memory :> bytes128 sp) s=word 0 /\ read(memory :> bytes128(word_add sp(word 16))) s=word 0)
     (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE [Q0] ,, MAYCHANGE [memory :> bytes(sp,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_INITIAL_HASH_EXEC (1--7));;

let CLIENT_INITIAL_HASH_RETURN = prove
 (`!pc sp out bank lr digest. aligned 16 sp /\ nonoverlapping(out,32)(word pc,164) /\
    nonoverlapping(out,32)(sp,112)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_initial_hash_mc /\ read PC s=word(pc+128) /\
          read SP s=sp /\ read X24 s=out /\ client_initial_hash_spills sp bank lr s /\
          read(memory :> bytes256 sp) s=digest)
     (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 112) /\
          client_initial_hash_bank bank s /\ read(memory :> bytes256 out) s=digest)
     (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X29;X30] ,,
      MAYCHANGE [Q0;Q1] ,, MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[client_initial_hash_spills;client_initial_hash_bank;CONJUNCT1 READ_MEMORY_BYTESIZED_UNSPLIT]
  THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_INITIAL_HASH_EXEC (1--9));;
