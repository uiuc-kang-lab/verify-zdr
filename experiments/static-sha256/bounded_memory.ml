(* SHA input only copies the unfilled part of a 64-byte block or the final
   remainder. SHA finalization clears at most 63 bytes. These leaf frame
   contracts cover 0..64 inclusive. Both prefixes end after a RET, before
   the unused large-transfer paths of the actual libc routines. *)
let candidate_libc_prefix name variable length =
  let linked = load_file (Sys.getenv variable) in
  define_word_list name (term_of_bytes (Bytes.sub linked 0 length));;

let candidate_memcpy_mc = candidate_libc_prefix "candidate_memcpy_mc" "ZDR_CAND_MEMCPY_BIN" 188;;
let candidate_memset_mc = candidate_libc_prefix "candidate_memset_mc" "ZDR_CAND_MEMSET_BIN" 128;;
let CANDIDATE_MEMCPY_EXEC = ARM_MK_EXEC_RULE candidate_memcpy_mc;;
let CANDIDATE_MEMSET_EXEC = ARM_MK_EXEC_RULE candidate_memset_mc;;

let candidate_libc_frame copy n =
  let code, size, exec = if copy then
      candidate_memcpy_mc,188,CANDIDATE_MEMCPY_EXEC
    else candidate_memset_mc,128,CANDIDATE_MEMSET_EXEC in
  let steps = if copy then
      if n = 0 then 12 else if n < 4 then 19 else if n < 8 then 15
      else if n < 16 then 14 else if n <= 32 then 13 else 17
    else if n = 0 then 11 else if n = 1 then 13 else if n < 4 then 14
      else if n < 8 then 12 else if n < 32 then 11 else if n < 64 then 13 else 12 in
  let statement = vsubst [lhs(concl code),`mc:byte list`;mk_small_numeral size,`size:num`;
                          mk_small_numeral n,`n:num`]
   `!pc dst arg lr.
      nonoverlapping (word pc,size) (dst,n)
      ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s = word pc /\
              read X0 s = dst /\ read X1 s = arg /\ read X2 s = word n /\ read X30 s = lr)
         (\s. read PC s = lr /\ read X0 s = dst)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])` in
  prove(statement,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
      MODIFIABLE_SIMD_REGS;MODIFIABLE_GPRS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] THEN
    ARM_SIM_TAC exec (1--steps));;

let candidate_bounded_libc copy =
  let cases = map (candidate_libc_frame copy) (0--64) in
  let code,size = if copy then candidate_memcpy_mc,188 else candidate_memset_mc,128 in
  let statement = vsubst [lhs(concl code),`mc:byte list`;mk_small_numeral size,`size:num`]
   `!n pc dst arg lr.
      n <= 64 /\ nonoverlapping (word pc,size) (dst,n)
      ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s = word pc /\
              read X0 s = dst /\ read X1 s = arg /\ read X2 s = word n /\ read X30 s = lr)
         (\s. read PC s = lr /\ read X0 s = dst)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])` in
  let split = ARITH_RULE `n <= k + 1 ==> n = k + 1 \/ n <= k` in
  let rec dispatch = function
    | [zero] -> SUBGOAL_THEN `n = 0` SUBST_ALL_TAC THENL
                 [ASM_ARITH_TAC; MATCH_MP_TAC zero THEN FIRST_ASSUM ACCEPT_TAC]
    | th::remaining ->
      let k = mk_small_numeral (length remaining - 1) in
      let step = CONV_RULE NUM_REDUCE_CONV (INST [k,`k:num`] split) in
      FIRST_ASSUM (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o MATCH_MP step) THENL
        [MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC; dispatch remaining]
    | [] -> failwith "missing bounded libc case" in
  prove(statement, REPEAT GEN_TAC THEN STRIP_TAC THEN dispatch (rev cases));;

let CANDIDATE_MEMCPY_BOUNDED_FRAME = candidate_bounded_libc true;;
let CANDIDATE_MEMSET_BOUNDED_FRAME = candidate_bounded_libc false;;
