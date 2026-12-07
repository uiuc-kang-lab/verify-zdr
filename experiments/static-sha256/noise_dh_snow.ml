(* Snow's fixed-size Noise call copies the peer and private key to two distinct
   slots before entering Dalek. The 32 output bytes are returned even when zero;
   the Noise caller subsequently checks whether they contribute a shared key. *)
let candidate_snow_dh_mc = define_word_list "candidate_snow_dh_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_SNOW_DH_BIN")));;
let CANDIDATE_SNOW_DH_EXEC = ARM_MK_EXEC_RULE candidate_snow_dh_mc;;
let candidate_mont_zeroize_mc = define_word_list "candidate_mont_zeroize_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_MONT_ZEROIZE_BIN")));;
let CANDIDATE_MONT_ZEROIZE_EXEC = ARM_MK_EXEC_RULE candidate_mont_zeroize_mc;;

let noise_dh_lanes = new_definition
 `noise_dh_lanes p (w:int256) s <=>
    read (memory :> bytes128 p) s = word_subword w (0,128) /\
    read (memory :> bytes128(word_add p (word 16))) s = word_subword w (128,128)`;;

let NOISE_DH_LANES = prove
 (`!p w s. noise_dh_lanes p w s <=> read (memory :> bytes256 p) s = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_dh_lanes;CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT] THEN
  MAP_EVERY ABBREV_TAC [`a=read (memory :> bytes128 p) s`;`b=read (memory :> bytes128(word_add p (word 16))) s`] THEN
  EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST]);;

let CANDIDATE_SNOW_DH_ENTER = prove
 (`!pc sp obj peer out sk u fp lr r19 r20.
  aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,128)] [(word pc,156);(obj,32);(peer,32)]
  ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_snow_dh_mc /\ read PC s=word pc /\
        read SP s=word_add sp (word 128) /\ read X0 s=obj /\ read X1 s=peer /\
        read X2 s=word 32 /\ read X3 s=out /\ read X4 s=word 32 /\
        read X19 s=r19 /\ read X20 s=r20 /\ read X29 s=fp /\ read X30 s=lr /\
        noise_dh_lanes obj sk s /\ noise_dh_lanes peer u s)
   (\s. read PC s=word(pc+14820) /\ read X30 s=word(pc+64) /\ read SP s=sp /\
        read X0 s=word_add sp (word 32) /\ read X1 s=word_add sp (word 64) /\ read X8 s=sp /\
        read X19 s=word 32 /\ read X20 s=out /\
        noise_dh_lanes (word_add sp (word 32)) u s /\ noise_dh_lanes (word_add sp (word 64)) sk s /\
        read (memory :> bytes64(word_add sp (word 96))) s=fp /\ read (memory :> bytes64(word_add sp (word 104))) s=lr /\
        read (memory :> bytes64(word_add sp (word 112))) s=r20 /\ read (memory :> bytes64(word_add sp (word 120))) s=r19)
   (MAYCHANGE [PC;SP;X0;X1;X8;X19;X20;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(sp,128)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;noise_dh_lanes;WORD_ADD_ASSOC_CONSTS;SOME_FLAGS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_SNOW_DH_EXEC (1--16));;

let CANDIDATE_SNOW_DH_COPY = prove
 (`!pc sp out shared. aligned 16 sp /\ nonoverlapping (out,32) (word pc,156)
  ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_snow_dh_mc /\ read PC s=word(pc+64) /\ read SP s=sp /\
        read X19 s=word 32 /\ read X20 s=out /\ noise_dh_lanes sp shared s)
   (\s. read PC s=word(pc+17256) /\ read X30 s=word(pc+88) /\ read SP s=sp /\ read X0 s=sp /\
        noise_dh_lanes out shared s)
   (MAYCHANGE [PC;X0;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS;noise_dh_lanes] THEN
  ARM_SIM_TAC CANDIDATE_SNOW_DH_EXEC (1--6));;

let CANDIDATE_MONT_ZEROIZE = prove
 (`!pc p lr. nonoverlapping (p,32) (word pc,132) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_mont_zeroize_mc /\ read PC s=word pc /\
         read X0 s=p /\ read X30 s=lr)
    (\s. read PC s=lr /\ !i. i<32 ==> read (memory :> bytes8(word_add p (word i))) s=word 0)
    (MAYCHANGE [PC] ,, MAYCHANGE [memory :> bytes(p,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ARM_SIM_TAC CANDIDATE_MONT_ZEROIZE_EXEC (1--33));;

let CANDIDATE_SNOW_DH_RET = prove
 (`!pc sp fp lr r19 r20. aligned 16 sp ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_snow_dh_mc /\ read PC s=word(pc+88) /\ read SP s=sp /\
        read (memory :> bytes64(word_add sp (word 96))) s=fp /\ read (memory :> bytes64(word_add sp (word 104))) s=lr /\
        read (memory :> bytes64(word_add sp (word 112))) s=r20 /\ read (memory :> bytes64(word_add sp (word 120))) s=r19)
   (\s. read PC s=lr /\ read SP s=word_add sp (word 128) /\ read X0 s=word 255 /\
        read X19 s=r19 /\ read X20 s=r20 /\ read X29 s=fp /\ read X30 s=lr)
   (MAYCHANGE [PC;SP;X0;X19;X20;X29;X30] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_SNOW_DH_EXEC (1--5));;
