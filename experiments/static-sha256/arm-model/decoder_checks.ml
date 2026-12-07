(* Opt-in checks for the candidate overlay on the pinned AArch64 model.
   The equality for each encoding includes its destination and sources. *)

let ARM_OVERLAY_CANDIDATE_DECODE = prove
 (`decode (word 0x6e641ca0) = SOME (arm_BSL128 Q0 Q5 Q4) /\
   decode (word 0x1e2700e0) = SOME (arm_FMOV_WtoS Q0 W7) /\
   decode (word 0x1e2700c1) = SOME (arm_FMOV_WtoS Q1 W6) /\
   decode (word 0x1e270020) = SOME (arm_FMOV_WtoS Q0 W1) /\
   decode (word 0x1e2701c1) = SOME (arm_FMOV_WtoS Q1 W14) /\
   decode (word 0x1e2701c2) = SOME (arm_FMOV_WtoS Q2 W14) /\
   decode (word 0x1e270183) = SOME (arm_FMOV_WtoS Q3 W12) /\
   decode (word 0xd63f0100) = SOME (arm_BLR X8) /\
   decode (word 0xd63f02e0) = SOME (arm_BLR X23) /\
   decode (word 0xd63f03c0) = SOME (arm_BLR X30)`,
  CONV_TAC (ONCE_DEPTH_CONV DECODE_CONV) THEN REWRITE_TAC[]);;

(* Check an older, adjacent FMOV and RET; check encoding boundaries of all
   three new rules using the decoder itself, including the unsupported 8B BSL. *)
let ARM_OVERLAY_DECODE_BOUNDARIES = prove
 (`decode (word 0x1e260020) = SOME (arm_FMOV_FtoI W0 Q1 0 32) /\
   decode (word 0xd65f03c0) = SOME (arm_RET X30) /\
   decode (word 0x2e641ca0) = NONE /\
   decode (word 0x9e270020) = NONE /\
   decode (word 0xd63f0101) = NONE`,
  CONV_TAC (ONCE_DEPTH_CONV DECODE_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV (GEN_REWRITE_CONV I [decode] THENC BITMATCH_SEQ_CONV)) THEN
  REWRITE_TAC[]);;

let arm_overlay_bsl_mc = define_word_list "arm_overlay_bsl_mc"
  `[word 0xa0; word 0x1c; word 0x64; word 0x6e]:byte list`;;
let arm_overlay_fmov_mc = define_word_list "arm_overlay_fmov_mc"
  `[word 0xe0; word 0x00; word 0x27; word 0x1e]:byte list`;;
let arm_overlay_blr_mc = define_word_list "arm_overlay_blr_mc"
  `[word 0xc0; word 0x03; word 0x3f; word 0xd6]:byte list`;;

let ARM_OVERLAY_BSL_EXEC = ARM_MK_EXEC_RULE arm_overlay_bsl_mc;;
let ARM_OVERLAY_FMOV_EXEC = ARM_MK_EXEC_RULE arm_overlay_fmov_mc;;
let ARM_OVERLAY_BLR_EXEC = ARM_MK_EXEC_RULE arm_overlay_blr_mc;;

let ARM_OVERLAY_BSL_BITS = prove
 (`!pc mask yes no.
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) arm_overlay_bsl_mc /\
           read PC s = word pc /\ read Q0 s = mask /\
           read Q5 s = yes /\ read Q4 s = no)
      (\s. read PC s = word (pc+4) /\
           read Q0 s = word_xor no (word_and mask (word_xor yes no)))
      (MAYCHANGE [PC] ,, MAYCHANGE [Q0])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC ARM_OVERLAY_BSL_EXEC [1] THEN CONV_TAC WORD_RULE);;

let ARM_OVERLAY_FMOV_ZERO_UPPER = prove
 (`!pc v. ensures arm
      (\s. aligned_bytes_loaded s (word pc) arm_overlay_fmov_mc /\
           read PC s = word pc /\ read X7 s = v)
      (\s. read PC s = word (pc+4) /\ read Q0 s = (word_zx (word_zx v:int32):int128))
      (MAYCHANGE [PC] ,, MAYCHANGE [Q0])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC ARM_OVERLAY_FMOV_EXEC [1] THEN CONV_TAC WORD_RULE);;

(* Using X30 as the target distinguishes reading before and after link write.
   The jump event records the instruction address and the incoming X30. *)
let ARM_OVERLAY_BLR_OLD_LINK = prove
 (`!pc target trace. ensures arm
      (\s. aligned_bytes_loaded s (word pc) arm_overlay_blr_mc /\
           read PC s = word pc /\ read X30 s = target /\ read events s = trace)
      (\s. read PC s = target /\ read X30 s = word (pc+4) /\
           read events s = CONS (EventJump (word pc,target)) trace)
      (MAYCHANGE [PC;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC ARM_OVERLAY_BLR_EXEC [1]);;

let ARM_OVERLAY_DH_DECODE = prove
 (`decode (word 0x4e209822) = SOME (arm_CMEQ_ZERO_16B Q2 Q1) /\
   decode (word 0x4e209803) = SOME (arm_CMEQ_ZERO_16B Q3 Q0) /\
   decode (word 0x4e22bc42) = SOME (arm_ADDP_16B Q2 Q2 Q2) /\
   decode (word 0x4e23bc63) = SOME (arm_ADDP_16B Q3 Q3 Q3) /\
   decode (word 0x0e023c48) = SOME (arm_UMOV W8 Q2 0 2) /\
   decode (word 0x0e023c69) = SOME (arm_UMOV W9 Q3 0 2) /\
   decode (word 0x0e1e3ca9) = SOME (arm_UMOV W9 Q5 7 2) /\
   decode (word 0x0e043c48) = SOME (arm_UMOV W8 Q2 0 4)`,
  CONV_TAC (ONCE_DEPTH_CONV DECODE_CONV) THEN REWRITE_TAC[]);;

let ARM_OVERLAY_DH_DECODE_BOUNDARIES = prove
 (`decode (word 0x0e209822) = NONE /\
   decode (word 0x0e22bc42) = NONE /\
   decode (word 0x0e013c48) = NONE`,
  CONV_TAC (ONCE_DEPTH_CONV (GEN_REWRITE_CONV I [decode] THENC BITMATCH_SEQ_CONV)) THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

(* Distinct ADDP sources check which half each operand fills and exercise
   byte overflow. UMOV reads lane seven, whose most significant bit is set. *)
let arm_overlay_dh_mc = define_word_list "arm_overlay_dh_mc"
  `[word 0xa2; word 0x98; word 0x20; word 0x4e;
    word 0xa3; word 0xbc; word 0x24; word 0x4e;
    word 0xa9; word 0x3c; word 0x1e; word 0x0e]:byte list`;;
let ARM_OVERLAY_DH_EXEC = ARM_MK_EXEC_RULE arm_overlay_dh_mc;;

let ARM_OVERLAY_DH_LANE_VALUES = prove
 (`!pc. ensures arm
     (\s. aligned_bytes_loaded s (word pc) arm_overlay_dh_mc /\
          read PC s = word pc /\
          read Q5 s = word 0xabcd0000ff002211ff810100000002ff /\
          read Q4 s = word 0x11108080010009070103010500205107)
     (\s. read PC s = word (pc+12) /\
          read Q2 s = word 0xffff00ff0000000000ffffff0000 /\
          read Q3 s = word 0x21000110040620587800ff3380010001 /\
          read X9 s = word 0xabcd)
     (MAYCHANGE [PC;X9] ,, MAYCHANGE [Q2;Q3])`,
  GEN_TAC THEN ARM_SIM_TAC ARM_OVERLAY_DH_EXEC (1--3) THEN
  REWRITE_TAC[usimd2] THEN CONV_TAC (DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;
