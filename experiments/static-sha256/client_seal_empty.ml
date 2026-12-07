(* The physical method table is in the selected client's RELRO segment. The
   read-only zero word at 0x22e340 supplies the second call to Cipher::set. *)
let client_seal_domain = new_definition
 `client_seal_domain receiver obj s <=>
    aligned_bytes_loaded s (word 0x5138c8) client_writer_seal_mc /\
    aligned_bytes_loaded s (word 0x514518) client_snow_cipher_set_mc /\
    read(memory :> bytes64(word_add receiver(word 48))) s=obj /\
    read(memory :> bytes64(word_add receiver(word 56))) s=word 0x5f0d50 /\
    read(memory :> bytes64(word 0x5f0d70)) s=word 0x514518 /\
    read(memory :> bytes64(word 0x5f0d78)) s=word 0x5149b8 /\
    read(memory :> bytes256(word 0x22e340)) s=word 0`;;
let client_seal_layout = new_definition
 `client_seal_layout sp receiver obj key out <=>
    aligned 16 sp /\ nonoverlapping(sp,112)(obj,32) /\ nonoverlapping(obj,32)(word_add sp(word 112),8) /\
    ALLPAIRS nonoverlapping [(sp,112);(obj,32)] [(receiver,64);(key,32);(out,16);(word 0x5138c8,228);
      (word 0x514518,12);(word 0x5f0d50,48);(word 0x5f0d70,8);(word 0x5f0d78,8);(word 0x22e340,32)]`;;

let client_seal_rules = [client_seal_layout;client_seal_domain;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;
    fst CLIENT_WRITER_SEAL_EXEC;fst CLIENT_SNOW_CIPHER_SET_EXEC;ALL;ALLPAIRS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];;
let client_seal_red = NUM_REDUCE_CONV THENC WORD_REDUCE_CONV;;
let client_seal_call n t =
 let h=REWRITE_RULE client_seal_rules(CONV_RULE client_seal_red(REWRITE_RULE client_seal_rules t)) in
 MP_TAC h THEN (if is_imp(concl h) then ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] else ALL_TAC) THEN
 ARM_BIGSTEP_TAC CLIENT_WRITER_SEAL_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC);;
let client_seal_begin =
 REPEAT GEN_TAC THEN REWRITE_TAC client_seal_rules THEN CONV_TAC client_seal_red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
 SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x5138c8) client_writer_seal_mc` ASSUME_TAC THENL
  [ASM_REWRITE_TAC client_seal_rules THEN CONV_TAC client_seal_red THEN ASM_REWRITE_TAC[];ALL_TAC];;

let CANDIDATE_CLIENT_SEAL_EMPTY_ENCRYPT_CALL =
 let pc=`0x5138c8` and table=`word 0x5f0d50:int64` and setter=`word 0x514518:int64` in
 let args=[`word 0:int64`;`ad:int64`;`word 32:int64`;`msg:int64`;`word 0:int64`;`out:int64`;`word 16:int64`] in
 let seq=[SPECL([pc;`sp:int64`;`receiver:int64`;`obj:int64`;table;setter;`key:int64`]@args@[`lr:int64`])CLIENT_SEAL_SET_CALL;
          SPECL[`0x514518`;`obj:int64`;`key:int64`;`value:int256`;`word(0x5138c8+76):int64`]CLIENT_SNOW_CIPHER_SET;
          SPECL([pc;`obj:int64`;table;`word 0x5149b8:int64`]@args)CLIENT_SEAL_ENCRYPT_CALL] in
 prove(`!sp receiver obj key ad msg out value lr. client_seal_layout sp receiver obj key out
    ==> ensures arm
     (\s. client_seal_domain receiver obj s /\ read PC s=word 0x5138c8 /\ read SP s=word_add sp(word 112) /\
          read X30 s=lr /\ C_ARGUMENTS [receiver;key;word 0;ad;word 32;msg;word 0;out] s /\
          read(memory :> bytes64(word_add sp(word 112))) s=word 16 /\ read(memory :> bytes256 key) s=value)
     (\s. client_seal_domain receiver obj s /\ read PC s=word 0x5149b8 /\ read X30 s=word(0x5138c8+116) /\
          read SP s=sp /\ C_ARGUMENTS [obj;word 0;ad;word 32;msg;word 0;out;word 16] s /\
          read(memory :> bytes256 obj) s=value /\ read(memory :> bytes64(word_add sp(word 24))) s=lr /\
          read X19 s=out /\ read X20 s=word 0 /\ read X25 s=obj /\ read X28 s=word 0x514518)
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,112);memory :> bytes(obj,32)])`,
   client_seal_begin THEN MAP_EVERY (fun(n,t)->client_seal_call n t)(zip ["s1";"s2";"s3"] seq) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CLIENT_SEAL_EMPTY_RETURN_BANK = prove
 (`!pc sp r19 r20 r21 fp lr. aligned 16 sp /\ nonoverlapping(sp,112)(word pc,228) ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_writer_seal_mc /\ read PC s=word(pc+140) /\ read SP s=sp /\
          read X19 s=word 16 /\ read X20 s=word 0 /\ read(memory :> bytes64(word_add sp(word 24))) s=lr /\
          read(memory :> bytes64(word_add sp(word 16))) s=fp /\ read(memory :> bytes64(word_add sp(word 104))) s=r19 /\
          read(memory :> bytes64(word_add sp(word 96))) s=r20 /\ read(memory :> bytes64(word_add sp(word 88))) s=r21)
     (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 112) /\ read X0 s=word 16 /\
          read X19 s=r19 /\ read X20 s=r20 /\ read X21 s=r21 /\ read X29 s=fp)
     (MAYCHANGE [PC;SP;X0;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 8),8)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_WRITER_SEAL_EXEC (1--13));;

let CANDIDATE_CLIENT_SEAL_EMPTY_RETIRE_RETURN =
 let pc=`0x5138c8` and obj=`obj:int64` and sp=`sp:int64` in
 let seq=[SPECL[pc;sp;obj;`word 0x514518:int64`;`word 16:int64`]CLIENT_SEAL_RETIRE_CALL;
          SPECL[`0x514518`;obj;`word 0x22e340:int64`;`word 0:int256`;`word(0x5138c8+140):int64`]CLIENT_SNOW_CIPHER_SET;
          SPECL[pc;sp;`r19:int64`;`r20:int64`;`r21:int64`;`fp:int64`;`lr:int64`]CLIENT_SEAL_EMPTY_RETURN_BANK] in
 prove(`!sp receiver obj out r19 r20 r21 fp lr tag. client_seal_layout sp receiver obj (word 0x22e340) out
    ==> ensures arm
     (\s. client_seal_domain receiver obj s /\ read PC s=word(0x5138c8+116) /\ read SP s=sp /\ read X0 s=word 16 /\
          read X20 s=word 0 /\ read X25 s=obj /\ read X28 s=word 0x514518 /\ read(memory :> bytes128 out) s=tag /\
          read(memory :> bytes64(word_add sp(word 24))) s=lr /\ read(memory :> bytes64(word_add sp(word 16))) s=fp /\
          read(memory :> bytes64(word_add sp(word 104))) s=r19 /\ read(memory :> bytes64(word_add sp(word 96))) s=r20 /\
          read(memory :> bytes64(word_add sp(word 88))) s=r21)
     (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 112) /\ read X0 s=word 16 /\
          read X19 s=r19 /\ read X20 s=r20 /\ read X21 s=r21 /\ read X29 s=fp /\
          read(memory :> bytes128 out) s=tag /\ read(memory :> bytes256 obj) s=word 0)
     (MAYCHANGE [PC;SP;X0;X1;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,16);memory :> bytes(obj,32)])`,
   client_seal_begin THEN MAP_EVERY (fun(n,t)->client_seal_call n t)(zip ["s1";"s2";"s3"] seq) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
