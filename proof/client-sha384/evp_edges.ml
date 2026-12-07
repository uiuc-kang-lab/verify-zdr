(* The Rust accessor tail-calls EVP_sha384, whose immutable legacy descriptor
   is the input to OpenSSL's provider lookup. *)
let CLIENT_SHA384_RUST_METHOD = prove
 (`!pc lr. pc=0x38fb5c ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_rust_md_mc /\ read PC s=word pc /\ read X30 s=lr)
    (\s. read PC s=word 0x40c568 /\ read X30 s=lr)
    (MAYCHANGE [PC] ,, MAYCHANGE [events])`,REPEAT GEN_TAC THEN DISCH_THEN(fun addr->ARM_SIM_TAC CLIENT_RUST_MD_EXEC [1] THEN ASM_REWRITE_TAC[addr] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CLIENT_SHA384_EVP_METHOD = prove
 (`!pc lr. pc=0x40c568 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_md_mc /\ read PC s=word pc /\ read X30 s=lr)
    (\s. read PC s=lr /\ read X0 s=word 0x598570 /\ read X30 s=lr)
    (MAYCHANGE [PC;X0] ,, MAYCHANGE [events])`,REPEAT GEN_TAC THEN DISCH_THEN(fun addr->ARM_SIM_TAC CLIENT_MD_EXEC (1--3) THEN ASM_REWRITE_TAC[addr] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CLIENT_SHA384_EVP_DIGEST_INIT = prove
 (`!pc ctx meth implementation lr. pc=0x3eb03c ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_evp_init_mc /\ read PC s=word pc /\
       read X0 s=ctx /\ read X1 s=meth /\ read X2 s=implementation /\ read X30 s=lr)
    (\s. read PC s=word 0x3eab18 /\ read X0 s=ctx /\ read X1 s=meth /\ read X2 s=word 0 /\
       read X3 s=implementation /\ read X30 s=lr)
    (MAYCHANGE [PC;X2;X3] ,, MAYCHANGE [events])`,REPEAT GEN_TAC THEN DISCH_THEN(fun addr->ARM_SIM_TAC CLIENT_EVP_INIT_EXEC (1--3) THEN ASM_REWRITE_TAC[addr] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CLIENT_SHA384_EVP_UPDATE_EMPTY = prove
 (`!pc sp lr. pc=0x3eb048 /\ aligned 16 sp /\ nonoverlapping (sp,16) (word pc,264) ==>
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_evp_update_mc /\ read PC s=word pc /\
         read SP s=word_add sp (word 16) /\ read X2 s=word 0 /\ read X30 s=lr)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 16) /\ read X0 s=word 1)
    (MAYCHANGE [PC;SP;X0;X29;X30] ,, MAYCHANGE [memory :> bytes(sp,16)] ,, MAYCHANGE [events])`,
 REPEAT GEN_TAC THEN DISCH_THEN(fun addrrest->STRIP_ASSUME_TAC(CONJUNCT2 addrrest) THEN SUBGOAL_THEN `nonoverlapping ((sp:int64),16) (word(pc+84),12)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`sp:int64`;`word pc:int64`] (prove
      (`!sp addr:int64. nonoverlapping (sp,16) (addr,264) ==> nonoverlapping (sp,16) (word_add addr (word 84),12)`,
       REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC))) THEN REWRITE_TAC[GSYM WORD_ADD] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping ((sp:int64),16) (word pc,64)` ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun t->if not(can (find_term (fun c->aconv c `client_evp_update_mc:byte list`)) (concl t)) then failwith "code"
    else MAP_EVERY (fun (mc,off)->ASSUME_TAC(CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)
       (MATCH_MP (REWRITE_RULE[ADD_CLAUSES] (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_evp_update_mc mc off)) t)))
       [client_evp_update_prefix,0;client_evp_update_empty_ret,84]) THEN
  MP_TAC(REWRITE_RULE[sha384_evp_epilogue_image](ASSUME `aligned_bytes_loaded s0 (word(pc+84)) client_evp_update_empty_ret`)) THEN STRIP_TAC THEN
  ARM_STEPS_TAC CLIENT_EVP_UPDATE_PREFIX_EXEC (1--3) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s3 (word(pc+84)) client_evp_update_empty_ret` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[sha384_evp_epilogue_image];ALL_TAC] THEN
  ABBREV_TAC `epc=pc+84` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM(ASSUME `epc=pc+84`)]) THEN
  ARM_STEPS_TAC CLIENT_EVP_UPDATE_EMPTY_RET_EXEC (4--6) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

(* The stock instruction model stops at BR X3; the selected code word is
   bound independently, and X3 holds the method from slot +144. *)
let CLIENT_SHA384_EVP_UPDATE_PROVIDER_TARGET = prove
 (`!pc sp ctx method provider native data n mdflags lr.
    pc=0x3eb048 /\ aligned 16 sp /\ nonoverlapping (sp,16) (word pc,264) /\
    nonoverlapping (sp,16) (ctx,64) /\ nonoverlapping (sp,16) (method,152) /\
    ~(n=word 0) /\ ~(method=word 0) /\ ~(provider=word 0) /\ ~bit 11 mdflags /\ ~bit 8 mdflags ==>
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_evp_update_mc /\ read PC s=word pc /\
         read X0 s=ctx /\ read X1 s=data /\ read X2 s=n /\ read X30 s=lr /\ read SP s=word_add sp (word 16) /\
         read (memory :> bytes64(word_add ctx (word 24))) s=mdflags /\
         read (memory :> bytes64(word_add ctx (word 40))) s=word 0 /\
         read (memory :> bytes64(word_add ctx (word 8))) s=method /\
         read (memory :> bytes64(word_add method (word 112))) s=provider /\
         read (memory :> bytes64(word_add method (word 144))) s=word 0x45d360 /\
         read (memory :> bytes64(word_add ctx (word 56))) s=native)
    (\s. read PC s=word 0x3eb088 /\ read X3 s=word 0x45d360 /\ read X0 s=native /\ read X1 s=data /\ read X2 s=n /\
         read X30 s=lr /\ read SP s=word_add sp (word 16))
    (MAYCHANGE [PC;SP;X0;X3;X8;X9;X10;X29;X30] ,, MAYCHANGE [memory :> bytes(sp,16)] ,, MAYCHANGE [events])`,
 REPEAT GEN_TAC THEN DISCH_THEN(fun addrrest->STRIP_ASSUME_TAC(CONJUNCT2 addrrest) THEN
  SUBGOAL_THEN `~(val(n:int64)=0) /\ ~(val(method:int64)=0) /\ ~(val(provider:int64)=0)` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  SUBGOAL_THEN `~bit 11 (word_zx (mdflags:int64):int32) /\ ~bit 8 (word_zx (mdflags:int64):int32)` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[BIT_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH];ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping ((sp:int64),16) (word pc,64)` ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun t->ASSUME_TAC(CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)
       (MATCH_MP (REWRITE_RULE[ADD_CLAUSES] (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_evp_update_mc client_evp_update_prefix 0)) t))) THEN
  ARM_STEPS_TAC CLIENT_EVP_UPDATE_PREFIX_EXEC (1--16) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 addrrest] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;
