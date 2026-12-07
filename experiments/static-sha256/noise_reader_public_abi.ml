(* The external Noise reader saves its eleven callee-saved general registers
   and incoming link in a 96-byte area above its 560-byte local frame. *)
let NOISE_READER_PUBLIC_FRONT_EXEC =
  let size,steps=cipher_caller_exec cipher_read_handshake_mc "noise_reader_public_front_mc" 0 96 in
  size,Array.map (Option.map (REWRITE_RULE[ADD_CLAUSES])) steps;;
let NOISE_READER_PUBLIC_RET_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_public_ret_mc" 2068 32;;
let NOISE_READER_LENGTH_ERROR_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_length_error_mc" 1132 8;;

let noise_reader_public_values = map (fun (reg,off) ->
  reg,mk_var("original"^fst(dest_const reg),`:int64`),mk_small_numeral off)
  [`X19`,648;`X20`,640;`X21`,632;`X22`,624;`X23`,616;`X24`,608;
   `X25`,600;`X26`,592;`X27`,584;`X28`,576;`X29`,560;`X30`,568];;

let noise_reader_public_regs = list_mk_conj(map (fun (reg,value,_) ->
    vsubst[reg,`r:(armstate,int64)component`;value,`v:int64`] `read (r:(armstate,int64)component) s = v`)
    noise_reader_public_values);;

let noise_reader_public_slots = list_mk_conj(map (fun (_,value,offset) ->
    vsubst[offset,`n:num`;value,`v:int64`] `read (memory :> bytes64(word_add sp (word n))) s = v`)
    noise_reader_public_values);;

let noise_reader_public_arithmetic =
  [WORD_RULE `word_sub (word_add sp (word 656)) (word 96):int64 = word_add sp (word 560)`;
   WORD_RULE `word_sub (word_add sp (word 560)) (word 560):int64 = sp`;
   GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];;

let CANDIDATE_NOISE_READER_SAVE_ABI =
  GEN_ALL(prove(vsubst[mk_abs(`s:armstate`,noise_reader_public_regs),`regs:armstate->bool`;mk_abs(`s:armstate`,noise_reader_public_slots),`slots:armstate->bool`]
   `aligned 16 sp /\ nonoverlapping (word_add sp (word 560),96) (word pc,2136)
      ==> ensures arm (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word pc /\
             read SP s=word_add sp (word 656) /\ regs s)
       (\s. read PC s=word(pc+32) /\ read SP s=sp /\ read X29 s=word_add sp (word 560) /\ slots s)
       (MAYCHANGE [PC;SP;X29] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 560),96)])`,
    BETA_TAC THEN REPEAT STRIP_TAC THEN ARM_SIM_TAC NOISE_READER_PUBLIC_FRONT_EXEC (1--8) THEN
    ASM_REWRITE_TAC noise_reader_public_arithmetic THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_NOISE_READER_RESTORE_ABI =
  GEN_ALL(prove(vsubst[mk_abs(`s:armstate`,noise_reader_public_regs),`regs:armstate->bool`;mk_abs(`s:armstate`,noise_reader_public_slots),`slots:armstate->bool`]
   `aligned 16 sp ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word(pc+2068) /\ read SP s=sp /\ slots s)
      (\s. read PC s=originalX30 /\ read SP s=word_add sp (word 656) /\ regs s)
      (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [events])`,
    BETA_TAC THEN REPEAT STRIP_TAC THEN ARM_SIM_TAC NOISE_READER_PUBLIC_RET_EXEC (1--8) THEN
    ASM_REWRITE_TAC noise_reader_public_arithmetic THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]));;
