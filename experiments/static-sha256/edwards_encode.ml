(* Edwards-to-Montgomery calls the standalone radix-51 encoder at 0xb45964.
   Its first 22 instructions reduce and select the canonical limbs. *)
let candidate_edwards_as_bytes_mc = define_word_list "candidate_edwards_as_bytes_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_FIELD51_AS_BYTES_BIN")));;
let CANDIDATE_EDWARDS_ENCODE_EXEC = ARM_MK_EXEC_RULE candidate_edwards_as_bytes_mc;;
let CANDIDATE_EDWARDS_STORE_BYTES = prove
 (`!pc out a b c d e lr. nonoverlapping (out,32) (word pc,376) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_as_bytes_mc /\ read PC s=word(pc+88) /\
         read X8 s=out /\ read X11 s=a /\ read X12 s=b /\ read X13 s=c /\ read X10 s=d /\ read X9 s=e /\ read X30 s=lr)
    (\s. read PC s=lr /\ read (memory :> bytes256 out) s=dalek_encode_propagate a b c d e)
    (MAYCHANGE [PC;X9;X10;X11;X12;X13;X14;X15;X16;X17] ,,
     MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_EDWARDS_ENCODE_EXEC (1--72) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN CONV_TAC WORD_REDUCE_CONV THEN
  ASM_REWRITE_TAC[dalek_encode_propagate;dalek_encode_carry;dalek_encode_pack;LET_DEF;LET_END_DEF] THEN BITBLAST_TAC);;
let CANDIDATE_EDWARDS_ENCODE_WORD = prove
 (`!pc src out a b c d e lr. nonoverlapping (out,32) (word pc,376) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_as_bytes_mc /\ read PC s=word pc /\
         read X0 s=src /\ read X8 s=out /\ read X30 s=lr /\ read (memory :> bytes64 src) s=a /\
         read (memory :> bytes64(word_add src (word 8))) s=b /\ read (memory :> bytes64(word_add src (word 16))) s=c /\
         read (memory :> bytes64(word_add src (word 24))) s=d /\ read (memory :> bytes64(word_add src (word 32))) s=e)
    (\s. read PC s=lr /\ read (memory :> bytes256 out) s=dalek_encode_word a b c d e)
    (MAYCHANGE [PC;X9;X10;X11;X12;X13;X14;X15;X16;X17] ,,
     MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  let fields=snd(strip_comb(rhs(concl(REWRITE_CONV[dalek_encode_word;LET_DEF;LET_END_DEF] `dalek_encode_word a b c d e`)))) in
  let suffix=INST(zip fields(map (fun n -> mk_var(n,`:int64`)) ["a";"b";"c";"d";"e"]))
    (SPEC_ALL CANDIDATE_EDWARDS_STORE_BYTES) in
  let args=snd(strip_comb(snd(dest_imp(concl suffix)))) in
  let s,body=dest_abs(el 1 args) in let mid=mk_abs(s,snd(dest_conj(snd(dest_conj body)))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_SEQUENCE_TAC `pc+88` mid THEN CONJ_TAC THENL
   [ARM_SIM_TAC CANDIDATE_EDWARDS_ENCODE_EXEC (1--22) THEN
    REWRITE_TAC[dalek_encode_carry;dalek_encode_mask;dalek_encode_select;WORD_ADD;WORD_MUL;WORD_VAL;
      GSYM word_zx;WORD_ZX_TRIVIAL;DALEK_ENCODE_SHIFT32;ARITH_RULE `2 EXP 51-1=2251799813685247`] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN BITBLAST_TAC;
    REWRITE_TAC[dalek_encode_word;LET_DEF;LET_END_DEF] THEN MATCH_MP_TAC suffix THEN ASM_REWRITE_TAC[]]);;
let CANDIDATE_EDWARDS_ENCODE = REWRITE_RULE[DALEK_ENCODE_MEMORY] CANDIDATE_EDWARDS_ENCODE_WORD;;
