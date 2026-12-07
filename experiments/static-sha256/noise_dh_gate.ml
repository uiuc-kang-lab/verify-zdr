(* Each byte gets its unique bit within its group of eight. The three ADDP
   reductions sum disjoint masks. UMOV then selects both groups in a half. *)
let noise_dh_half_mask = new_definition
 `noise_dh_half_mask (v:int128) =
   word_and noise_dh_mask
    (word_not (usimd16 (\b:byte. if b=word 0 then word 255:byte else word 0) v))`;;
let noise_dh_pair = new_definition
 `noise_dh_pair (v:int128) =
    let h = usimd8 (\b:int16. word_add (word_subword b (0,8):byte)
                                      (word_subword b (8,8):byte)) v:int64 in
    word_join h h:int128`;;
let noise_dh_half = new_definition
 `noise_dh_half v = word_subword
   (noise_dh_pair (noise_dh_pair (noise_dh_pair (noise_dh_half_mask v)))) (0,16):int32`;;
(* Apply each reduction to an explicit vector of sixteen independent bytes.
   Keeping that intermediate form avoids expanding three nested SIMD operators
   before their subword projections have been simplified. *)
let noise_dh_join_bytes bytes =
  let rec join bits = function
    | [x] -> x
    | xs ->
      let half = length xs / 2 in
      let lo,hi = chop_list half xs in
      Printf.sprintf "(word_join %s %s:int%d)" (join (bits/2) hi) (join (bits/2) lo) bits in
  join 128 bytes;;
let NOISE_DH_MASK_LANES =
  let lane i = Printf.sprintf
    "(if (word_subword v (%d,8):byte)=word 0 then word 0:byte else word %d)" (i*8) (1 lsl (i mod 8)) in
  prove(parse_term("!v:int128. noise_dh_half_mask v = "^noise_dh_join_bytes(map lane (0--15))),
    GEN_TAC THEN REWRITE_TAC[noise_dh_half_mask;noise_dh_mask] THEN
    REWRITE_TAC all_simd_rules THEN CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
    GEN_REWRITE_TAC I [WORD_EQ_BITS_ALT] THEN CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
    CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV BIT_WORD_CONV) THEN REPEAT COND_CASES_TAC THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let NOISE_DH_REDUCE_PAIRS =
  let byte i = Printf.sprintf "(b%d:byte)" i in
  let sum i = Printf.sprintf "(word_add %s %s)" (byte(2*i)) (byte(2*i+1)) in
  let sums = map sum (0--7) in
  prove(parse_term("noise_dh_pair "^noise_dh_join_bytes(map byte (0--15))^" = "^noise_dh_join_bytes(sums@sums)),
    REWRITE_TAC[noise_dh_pair;LET_DEF;LET_END_DEF;usimd8;usimd4;usimd2] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
    REFL_TAC);;
let NOISE_DH_SUM_ZERO =
  let rec sum = function
    | [x] -> x
    | xs -> let lo,hi=chop_list (length xs / 2) xs in
            Printf.sprintf "(word_add %s %s)" (sum lo) (sum hi) in
  let flag i = "p"^string_of_int i in
  let octet i = Printf.sprintf "(if %s then word 0:byte else word %d)" (flag i) (1 lsl i) in
  let ids=0--7 in
  prove(parse_term(sum(map octet ids)^" = word 0 <=> "^String.concat " /\\ " (map flag ids)),
    MAP_EVERY (fun i -> ASM_CASES_TAC(mk_var(flag i,`:bool`))) ids THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;
let NOISE_DH_SHORT_ZERO = prove
 (`!(a:byte) (b:byte). (word_subword (word_join a b:int16) (0,16):int32)=word 0 <=>
                a=word 0 /\ b=word 0`, REPEAT GEN_TAC THEN BITBLAST_TAC);;

let NOISE_DH_HALF_ZERO = prove
 (`!v:int128. noise_dh_half v = word 0 <=> v = word 0`,
  GEN_TAC THEN REWRITE_TAC[noise_dh_half;NOISE_DH_MASK_LANES;NOISE_DH_REDUCE_PAIRS] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[NOISE_DH_SHORT_ZERO;NOISE_DH_SUM_ZERO] THEN BITBLAST_TAC);;
let NOISE_DH_MASK_SEM = EXPAND_SIMD_RULE noise_dh_half_mask;;
let NOISE_DH_PAIR_SEM = REWRITE_RULE[usimd8;usimd4;LET_DEF;LET_END_DEF] noise_dh_pair;;
let NOISE_DH_GATE_BRANCH_TAC =
  REWRITE_TAC[GSYM NOISE_DH_MASK_SEM;GSYM NOISE_DH_PAIR_SEM;GSYM noise_dh_half] THEN
  (fun (asl,g) ->
    let a,b = dest_eq g in
    let p,_ = dest_cond a and q,_ = dest_cond b in
    (SUBGOAL_THEN(mk_iff(p,q))(fun th -> REWRITE_TAC[th]))(asl,g)) THEN
  REWRITE_TAC[GSYM NOISE_DH_HALF_ZERO;noise_dh_half;VAL_EQ_0] THEN
  MAP_EVERY (fun v -> let full = vsubst[v,`v:int128`]
      `noise_dh_pair(noise_dh_pair(noise_dh_pair(noise_dh_half_mask v)))` in
    SPEC_TAC(full,genvar(type_of full))) [`lo:int128`;`hi:int128`] THEN
  REPEAT GEN_TAC THEN BITBLAST_TAC;;

let NOISE_DH_WRITER_GATE_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_dh_writer_gate_mc" 140 64;;
let CANDIDATE_DH_WRITER_LOW_ORDER = prove
 (`!pc sp lo hi. aligned 16 sp /\ nonoverlapping (word_add sp (word 64),32) (word pc,1364)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s=word(pc+140) /\
         read SP s=sp /\ read Q0 s=lo /\ read Q1 s=hi /\ read Q4 s=noise_dh_mask)
    (\s. read PC s=(if lo=word 0 /\ hi=word 0 then word(pc+1036) else word(pc+204)) /\
         read (memory :> bytes128(word_add sp (word 64))) s=lo /\
         read (memory :> bytes128(word_add sp (word 80))) s=hi)
    (MAYCHANGE [PC;X8;X9] ,, MAYCHANGE [Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 64),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ARM_SIM_TAC NOISE_DH_WRITER_GATE_EXEC (1--16) THEN
  NOISE_DH_GATE_BRANCH_TAC);;

let NOISE_DH_READER_GATE_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_dh_reader_gate_mc" 144 64;;
let CANDIDATE_DH_READER_LOW_ORDER = prove
 (`!pc sp lo hi. aligned 16 sp /\ nonoverlapping (word_add sp (word 192),32) (word pc,2136)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word(pc+144) /\
         read SP s=sp /\ read Q0 s=lo /\ read Q1 s=hi /\ read Q4 s=noise_dh_mask)
    (\s. read PC s=(if lo=word 0 /\ hi=word 0 then word(pc+1148) else word(pc+208)) /\
         read (memory :> bytes128(word_add sp (word 192))) s=lo /\
         read (memory :> bytes128(word_add sp (word 208))) s=hi)
    (MAYCHANGE [PC;X8;X9] ,, MAYCHANGE [Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 192),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ARM_SIM_TAC NOISE_DH_READER_GATE_EXEC (1--16) THEN
  NOISE_DH_GATE_BRANCH_TAC);;
