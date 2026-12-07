(* All 32 register encodings of BR select their original register. Reserved
   low and opcode bits remain outside the newly supported instruction. *)
let SHA384_BR_DECODINGS =
  let check_reg i =
    let op=mk_small_numeral(0xd61f0000+32*i) in
    let rhs=if i=31 then `XZR` else mk_const("X"^string_of_int i,[]) in
    let tm=vsubst[op,`op:num`;rhs,`rn:(armstate,int64)component`]
           `decode(word op)=SOME(arm_BR rn)` in
    prove(tm,CONV_TAC(LAND_CONV DECODE_CONV) THEN REFL_TAC) in
  end_itlist CONJ (map check_reg (0--31));;

let SHA384_BR_DECODE_BOUNDARIES = prove
 (`decode (word 0xd61f0061) = NONE /\ decode (word 0xd61e0060) = NONE /\
   decode (word 0xd65f0060) = SOME (arm_RET X3)`,
  CONV_TAC (ONCE_DEPTH_CONV DECODE_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV (GEN_REWRITE_CONV I [decode] THENC BITMATCH_SEQ_CONV)) THEN
  REWRITE_TAC[]);;

let _,client_evp_br_mc,CLIENT_EVP_BR_EXEC=mk_sublist_of_mc
 "client_evp_br" client_evp_update_mc (`64`,`4`) client_evp_update_size;;

let CLIENT_SHA384_EVP_BR = prove
 (`!pc target. ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_evp_br /\ read PC s=word pc /\ read X3 s=target)
      (\s. read PC s=target)
      (MAYCHANGE [PC] ,, MAYCHANGE [events])`,REPEAT GEN_TAC THEN ARM_SIM_TAC CLIENT_EVP_BR_EXEC [1]);;

let _,client_evp_update_call,CLIENT_EVP_UPDATE_CALL_EXEC=mk_sublist_of_mc
 "client_evp_update_call" client_evp_update_mc (`0`,`68`) client_evp_update_size;;

(* The caller, method fields, parameters and frame are the same as for the
   stock-model prefix. The seventeenth instruction reaches the callback. *)
let CLIENT_SHA384_EVP_UPDATE_PROVIDER_CALL = prove
 (subst [`word 0x45d360:int64`,`word 0x3eb088:int64`]
        (concl CLIENT_SHA384_EVP_UPDATE_PROVIDER_TARGET),
 REPEAT GEN_TAC THEN DISCH_THEN(fun addrrest->STRIP_ASSUME_TAC(CONJUNCT2 addrrest) THEN
  SUBGOAL_THEN `~(val(n:int64)=0) /\ ~(val(method:int64)=0) /\ ~(val(provider:int64)=0)` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  SUBGOAL_THEN `~bit 11 (word_zx (mdflags:int64):int32) /\ ~bit 8 (word_zx (mdflags:int64):int32)` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[BIT_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH];ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping ((sp:int64),16) (word pc,68)` ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun t->ASSUME_TAC(CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)
       (MATCH_MP (REWRITE_RULE[ADD_CLAUSES] (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_evp_update_mc client_evp_update_call 0)) t))) THEN
  ARM_STEPS_TAC CLIENT_EVP_UPDATE_CALL_EXEC (1--17) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 addrrest] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;
