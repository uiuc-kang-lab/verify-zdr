(* After Snow returns, Noise first clears the cipher and then reads the Result.
   Only Ok(0) reaches the transcript hash. An authentication error writes None. *)
let NOISE_READER_AUTH_STATUS_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_auth_status_mc" 860 12;;
let NOISE_READER_AUTH_HASH_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_auth_hash_mc" 1156 48;;

let CANDIDATE_NOISE_READER_AUTH_STATUS = prove
 (`!pc sp packet adapter out ok. pc=0xb06660 /\ aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,560);(out,1)] [(word pc,2136)] /\ nonoverlapping (sp,560) (out,1)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word(pc+860) /\
          read SP s = sp /\ read X29 s = word_add sp (word 560) /\
          read X19 s = out /\ read X21 s = packet /\ read X22 s = adapter /\
          read (memory :> bytes8(word_add sp (word 352))) s = (if ok then word 0 else word 1) /\
          (ok ==> read (memory :> bytes64(word_add sp (word 360))) s = word 0))
     (\s. if ok then read PC s = word 0xb0ec5c /\ read X30 s = word(pc+1204) /\
                     read X8 s = word_add sp (word 384) /\
                     C_ARGUMENTS [adapter;word_add sp (word 160);word 32;word_add packet (word 32);word 16] s
          else read PC s = word(pc+872) /\ read (memory :> bytes8 out) s = word 0)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 424),8);memory :> bytes(word_add sp (word 464),8);memory :> bytes(out,1)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS] THEN STRIP_TAC THEN
  UNDISCH_TAC `pc=0xb06660` THEN DISCH_THEN(fun addr ->
  ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC NOISE_READER_AUTH_STATUS_EXEC (1--2) THENL
   [ARM_STEPS_TAC NOISE_READER_AUTH_HASH_EXEC (3--14);
    ARM_STEPS_TAC NOISE_READER_AUTH_STATUS_EXEC [3]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[addr] THEN CONV_TAC NUM_REDUCE_CONV THEN TRY (CONV_TAC WORD_RULE)));;

(* The successful path commits the next chaining key, transcript hash and peer
   option after its native hash has returned and the old state was erased. *)
let NOISE_READER_AUTH_COMMIT_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_auth_commit_mc" 1652 32;;

let CANDIDATE_NOISE_READER_AUTH_COMMIT = prove
 (`!pc sp state out ck0 ck1 h0 h1 p0 p1. aligned 16 sp /\
    ALLPAIRS nonoverlapping [(state,64);(out,33)] [(sp,560);(word pc,2136)] /\ nonoverlapping (state,64) (out,33)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word(pc+1652) /\
          read SP s = sp /\ read X29 s = word_add sp (word 560) /\ read X20 s = state /\ read X19 s = out /\ read X8 s = word 1 /\
          read (memory :> bytes128(word_add sp (word 352))) s = ck0 /\ read (memory :> bytes128(word_add sp (word 368))) s = ck1 /\
          read (memory :> bytes128(word_add sp (word 384))) s = h0 /\ read (memory :> bytes128(word_add sp (word 400))) s = h1 /\
          read (memory :> bytes128(word_add sp (word 128))) s = p0 /\ read (memory :> bytes128(word_add sp (word 144))) s = p1)
     (\s. read PC s = word(pc+1684) /\
          read (memory :> bytes128 state) s = ck0 /\ read (memory :> bytes128(word_add state (word 16))) s = ck1 /\
          read (memory :> bytes128(word_add state (word 32))) s = h0 /\ read (memory :> bytes128(word_add state (word 48))) s = h1 /\
          read (memory :> bytes8 out) s = word 1 /\ read (memory :> bytes128(word_add out (word 1))) s = p0 /\
          read (memory :> bytes128(word_add out (word 17))) s = p1)
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [memory :> bytes(state,64);memory :> bytes(out,33)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  ARM_SIM_TAC NOISE_READER_AUTH_COMMIT_EXEC (1--8));;

(* Preserve the cleared receiver across the real Result branch. *)
let CANDIDATE_NOISE_READER_AUTH_RETIRE =
  let phys = `0xb06660` in
  let clear = SPEC_ALL (SPEC phys CANDIDATE_NOISE_READER_CIPHER_CLEAR) and status = SPEC_ALL(SPEC phys CANDIDATE_NOISE_READER_AUTH_STATUS) in
  let geom,ens=dest_imp(concl status) in
  let h,args=strip_comb ens in
  let s,pre=dest_abs(el 1 args) and _,post=dest_abs(el 2 args) in
  let extra = `aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\ read X23 s = obj /\ read X28 s = word 0xb41e90 /\
               read (memory :> bytes128(word 0x202d38)) s = word 0 /\ read (memory :> bytes128(word 0x202d48)) s = word 0` in
  let pre'=mk_conj(subst [`word(0xb06660+844):int64`,`word(0xb06660+860):int64`] pre,vsubst[s,`s:armstate`] extra) in
  let post'=mk_conj(post,vsubst[s,`s:armstate`] `read(memory :> bytes256 obj) s = word 0`) in
  let region = `ALLPAIRS nonoverlapping [(obj:int64,32)] [(word 0xb06660:int64,2136);(word 0xb41e90,12);(sp,560);(out,1)]` in
  let frame = `MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,,
               MAYCHANGE [memory :> bytes(obj,32);memory :> bytes(word_add sp (word 424),8);
                          memory :> bytes(word_add sp (word 464),8);memory :> bytes(out,1)]` in
  let g=mk_imp(mk_conj(geom,region),list_mk_comb(h,[hd args;mk_abs(s,pre');mk_abs(s,post');frame])) in
  let rules=[ALLPAIRS;ALL;NATIVE_CIPHER_SET_IMAGE] in
  let apply name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC NOISE_READER_AUTH_STATUS_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(g,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN apply "s1" clear THEN apply "s2" status THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
(* Both exits erase the complete temporary key, DH secret and prior transcript
   buffer before the reader returns. The rejects also clear dispersed spills. *)
let NOISE_READER_REJECT_DROP_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_reject_drop_mc" 872 260;;
let NOISE_READER_ACCEPT_DROP_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_accept_drop_mc" 1684 128;;
let NOISE_READER_SHARED_DROP_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_shared_drop_mc" 1812 288;;

let noise_reader_drop_key accepted =
  let off=if accepted then 1684 else 872 and steps=if accepted then 32 else 65 in
  let exec=if accepted then NOISE_READER_ACCEPT_DROP_EXEC else NOISE_READER_REJECT_DROP_EXEC in
  let g=vsubst[mk_small_numeral off,`off:num`]
   `!pc sp. aligned 16 sp /\ nonoverlapping (sp,560) (word pc,2136) ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word(pc+off) /\
           read SP s = sp /\ read X29 s = word_add sp (word 560))
      (\s. read PC s = word(pc+1812) /\ read (memory :> bytes256(word_add sp (word 496))) s = word 0)
      (MAYCHANGE [PC] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 228),300)])` in
  prove(g,REPEAT STRIP_TAC THEN ARM_SIM_TAC exec (1--steps) THEN
    CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let CANDIDATE_NOISE_READER_REJECT_DROP_KEY = noise_reader_drop_key false;;
let CANDIDATE_NOISE_READER_ACCEPT_DROP_KEY = noise_reader_drop_key true;;

let CANDIDATE_NOISE_READER_SHARED_DROP_RETURN = prove
 (`!pc sp lr. aligned 16 sp /\ nonoverlapping (sp,560) (word pc,2136) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s = word(pc+1812) /\ read SP s = sp /\
         read (memory :> bytes64(word_add sp (word 568))) s = lr)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 656) /\
         read (memory :> bytes256(word_add sp (word 160))) s = word 0 /\
         read (memory :> bytes256(word_add sp (word 192))) s = word 0)
    (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 160),64)])`,
  REPEAT STRIP_TAC THEN ARM_SIM_TAC NOISE_READER_SHARED_DROP_EXEC (1--72) THEN
  CONJ_TAC THEN CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;
