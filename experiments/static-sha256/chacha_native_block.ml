(* At offsets 432 and 436 of the scalar block routine, FMOV copies W7
   and W6 into S0 and S1 and clears each destination's upper 96 bits. *)
let CANDIDATE_CHACHA20_SCALAR_FMOV = prove
 (`!pc. chacha20_fmov_contract pc`,
  let exec = cipher_caller_exec candidate_chacha_block_mc
    "candidate_chacha_scalar_fmov_mc" 432 8 in
  REWRITE_TAC[chacha20_fmov_contract;FORALL_PAIR_THM;
              chacha20_working_regs;chacha20_seed_lanes] THEN
  REPEAT GEN_TAC THEN ARM_SIM_TAC exec [1;2] THEN
  REWRITE_TAC[CHACHA20_ZX32] THEN CONV_TAC WORD_BLAST);;

(* The bulk routine uses W1 to seed Q0, W14 to seed Q1 and Q2, and
   W12 to seed Q3. W-register reads truncate to 32 bits even if the
   upper half of the matching X register contains arbitrary data. *)
let CANDIDATE_CHACHA20_BULK_FMOV = prove
 (`!pc. chacha20_bulk_fmov_contract pc`,
  let exec at = cipher_caller_exec candidate_chacha_apply_mc
    ("candidate_chacha_bulk_fmov_" ^ string_of_int at ^ "_mc") at 4 in
  REWRITE_TAC[chacha20_bulk_fmov_contract] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)) THEN
  CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THENL
    map (fun at -> ARM_SIM_TAC (exec at) [1] THEN CONV_TAC WORD_BLAST)
        [548;560;572;608]);;

(* Both whole functions run from their ABI entry to the original link.
   The scalar block returns 64 keystream bytes. A one-block bulk descriptor
   returns the 64 input bytes XORed with that keystream. Both increment the
   original 32-bit counter modulo 2^32. *)
let CANDIDATE_CHACHA20_BLOCK =
  REWRITE_RULE[CANDIDATE_CHACHA20_SCALAR_FMOV] CANDIDATE_CHACHA20_BLOCK_WITH_FMOV;;
let CANDIDATE_CHACHA20_BULK_BLOCK =
  REWRITE_RULE[CANDIDATE_CHACHA20_BULK_FMOV] CANDIDATE_CHACHA20_BULK_BLOCK_WITH_FMOV;;
