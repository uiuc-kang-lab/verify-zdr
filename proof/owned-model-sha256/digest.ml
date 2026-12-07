(* The owned loader invokes this monomorphization of digest::Digest::digest.
   Its AArch64 ABI takes the 32-byte destination in X0 and the slice in X1/X2. *)
let owned_digest_mc = define_word_list "owned_digest_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_MODEL_DIGEST_BIN")));;
let OWNED_DIGEST_EXEC = ARM_MK_EXEC_RULE owned_digest_mc;;

let OWNED_DIGEST_RETURN = prove
 (`!pc sp dst lr v.
   aligned 16 sp /\ nonoverlapping (dst,32) (sp,352) /\
   nonoverlapping (dst,32) (word pc,356)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) owned_digest_mc /\
         read PC s = word(pc+316) /\ read SP s = sp /\ read X19 s = dst /\
         read(memory :> bytes64(word_add sp (word 296))) s = lr /\
         sha256_state_at (word_add sp (word 112)) v s)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 352) /\
         read(memory :> bytes(dst,32)) s = sha256_digest_num v)
    (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X28;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
     MAYCHANGE [memory :> bytes(dst,32)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;GSYM SHA256_DIGEST_VALUE;sha256_digest_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[sha256_pack4;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] o
              MATCH_MP SHA256_STATE_PACKED) THEN
  ARM_STEPS_TAC OWNED_DIGEST_EXEC (1--10) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[sha256_pack4] THEN REPEAT CONJ_TAC THEN
  CONV_TAC WORD_REDUCE_CONV THEN BITBLAST_TAC);;
