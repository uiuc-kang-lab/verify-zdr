(* With Q0 zero, BSL V0.16B,V5.16B,V4.16B copies all 128 bits
   of Q4 into Q0. The final clamped scalar bit supplies that zero mask. *)
let CANDIDATE_X25519_BSL = prove
 (`dalek_x25519_bsl`,
  let insn = define_word_list "candidate_x25519_bsl_mc"
    `[word 0xa0;word 0x1c;word 0x64;word 0x6e]:byte list` in
  let exec = ARM_MK_EXEC_RULE insn in
  REWRITE_TAC[dalek_x25519_bsl;GSYM insn] THEN
  X_GEN_TAC `pc:num` THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `discarded = read Q5 s0` THEN ARM_STEPS_TAC exec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_BLAST);;

(* From the linked raw wrapper entry, clamp the scalar, decode the peer,
   execute all 255 ladder iterations, select the final projective point,
   invert and encode its u-coordinate, and return the 32 output bytes to
   the original caller with its stack and saved registers restored. *)
let CANDIDATE_X25519_RFC7748 =
  REWRITE_RULE[CANDIDATE_X25519_BSL] CANDIDATE_X25519_RAW_RETURN;;
