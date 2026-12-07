(* Architectural obligations for the selected client's two ordinary destructors.
   Instructions through the deallocator handoff are byte-bound by the checker. *)
needs "arm/proofs/base.ml";;

let client_wipe_body_mc = define_assert_word_list "client_wipe_body_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_DROP_BODY"))) [
  0xaa0003e8; 0xa940a400; 0xb40000c9; 0xaa0003ea;
  0xf1000529; 0x3900015f; 0x9100054a; 0x54ffffa1;
  0xf9400101; 0xf900091f; 0xb4000121; 0xaa1f03e8;
  0xaa0803e9; 0x91000508; 0xeb08003f; 0x3829681f;
  0x54ffff81; 0x52800022
];;
let CLIENT_WIPE_EXEC = ARM_MK_EXEC_RULE client_wipe_body_mc;;

let CLIENT_WIPE_PREFIX = prove
 (`!z i s.
      read (memory :> bytes(z,i + 1)) s =
      read (memory :> bytes(z,i)) s +
      2 EXP (8 * i) * val(read (memory :> bytes8(word_add z (word i))) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE;READ_BYTES_BYTES8]);;

let CLIENT_INITIALIZED_PASS = prove
 (`!z n pc.
      n < 2 EXP 63 /\ val z + n < 2 EXP 64 /\
      nonoverlapping (word pc,72) (z,n)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) client_wipe_body_mc /\
                read PC s = word(pc+8) /\ read X0 s = z /\ read X9 s = word n)
           (\s. read PC s = word(pc+32) /\ read (memory :> bytes(z,n)) s = 0)
           (MAYCHANGE [PC;X9;X10] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(z,n)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`;`n:num`;`pc:num`] THEN
  REWRITE_TAC[SOME_FLAGS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  VAL_INT64_TAC `n:num` THEN ASM_CASES_TAC `n=0` THENL
   [ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC [1] THEN
    REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL];ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `n:num` `pc+16` `pc+28`
   `\i s. read X10 s = word_add z (word i) /\
          read X9 s = word(n-i) /\ read (memory :> bytes(z,i)) s = 0 /\
          (i=0 \/ (read ZF s <=> i=n))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ARM_SIM_TAC CLIENT_WIPE_EXEC (1--2) THEN ASM_REWRITE_TAC[WORD_ADD_0;SUB_0;READ_MEMORY_BYTES_TRIVIAL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `n-i:num` THEN
    REWRITE_TAC[CLIENT_WIPE_PREFIX] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC (1--3) THEN
    ASM_REWRITE_TAC[VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES] THEN REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE;
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL [AP_TERM_TAC THEN ARITH_TAC;ASM_ARITH_TAC];
      ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_1] THEN ASM_ARITH_TAC];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC [1];
    ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC [1]]);;

let CLIENT_CAPACITY_PASS = prove
 (`!z c pc.
      0<c /\ c < 2 EXP 63 /\ val z + c < 2 EXP 64 /\ nonoverlapping (word pc,72) (z,c)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) client_wipe_body_mc /\
                read PC s = word(pc+44) /\ read X0 s = z /\ read X1 s = word c)
           (\s. read PC s = word(pc+68) /\ read (memory :> bytes(z,c)) s = 0)
           (MAYCHANGE [PC;X8;X9] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(z,c)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`;`c:num`;`pc:num`] THEN
  REWRITE_TAC[SOME_FLAGS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  VAL_INT64_TAC `c:num` THEN
  SUBGOAL_THEN `~(c=0)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN ENSURES_WHILE_UP_TAC `c:num` `pc+48` `pc+64`
   `\i s. read X0 s = z /\ read X1 s = word c /\ read X8 s = word i /\
          read (memory :> bytes(z,i)) s = 0 /\ (i=0 \/ (read ZF s <=> i=c))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ARM_SIM_TAC CLIENT_WIPE_EXEC [1] THEN REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i+1<2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    VAL_INT64_TAC `i+1:num` THEN
    REWRITE_TAC[CLIENT_WIPE_PREFIX] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC (1--4) THEN
    ASM_REWRITE_TAC[VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES;GSYM WORD_ADD] THEN
    ASM_REWRITE_TAC[WORD_SUB_EQ_0;WORD_EQ;DIMINDEX_64;MOD_LT] THEN
    TRY(CONV_TAC WORD_RULE);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC [1];
    ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC [1]] THEN
  MESON_TAC[]);;

let CLIENT_DROP_LOAD = prove
 (`!d z n pc.
      ensures arm
        (\s. aligned_bytes_loaded s (word pc) client_wipe_body_mc /\ read PC s = word pc /\
             read X0 s = d /\ read (memory :> bytes64(word_add d (word 8))) s = z /\
             read (memory :> bytes64(word_add d (word 16))) s = word n)
        (\s. read PC s = word(pc+8) /\ read X8 s = d /\ read X0 s = z /\ read X9 s = word n)
        (MAYCHANGE [PC;X0;X8;X9] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CLIENT_WIPE_EXEC (1--2));;

let CLIENT_DROP_RESET = prove
 (`!d c pc. c < 2 EXP 64 /\ nonoverlapping (word pc,72) (word_add d (word 16),8)
      ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) client_wipe_body_mc /\ read PC s = word(pc+32) /\
             read X8 s = d /\ read (memory :> bytes64 d) s = word c)
        (\s. read PC s = word(pc + (if c=0 then 76 else 44)) /\ read X1 s = word c /\
             read (memory :> bytes64(word_add d (word 16))) s = word 0)
        (MAYCHANGE [PC;X1] ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(word_add d (word 16),8)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN VAL_INT64_TAC `c:num` THEN
  ASM_CASES_TAC `c=0` THEN ASM_REWRITE_TAC[] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC (1--3));;

let client_store_value value = prove
 (vsubst[value,`stored:num`] `!p z i pc e. (p=20 \/ p=60) /\ nonoverlapping (word pc,72) (word_add z (word i),1)
      ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) client_wipe_body_mc /\ read PC s = word(pc+p) /\
             read events s = e /\
             (if p=20 then read X10 s=word_add z (word i) else read X0 s=z /\ read X9 s=word i))
        (\s. read PC s = word(pc+p+4) /\ read (memory :> bytes8(word_add z (word i))) s = word stored /\
             read events s = CONS (EventStore(word_add z (word i),1)) e)
        (MAYCHANGE [PC] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add z (word i),1)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ARM_SIM_TAC CLIENT_WIPE_EXEC [1]);;
let CLIENT_EXACT_STORE = client_store_value `0`;;

let client_vec_tail_mc = define_assert_word_list "client_vec_tail_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_VEC_DROP_EXIT")))
 [0x52800022;0x140007bb;0xd65f03c0];;
let client_response_tail_mc = define_assert_word_list "client_response_tail_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_RESPONSE_DROP_EXIT")))
 [0x52800022;0x140006c2;0xd65f03c0];;
let CLIENT_VEC_TAIL_EXEC = ARM_MK_EXEC_RULE client_vec_tail_mc;;
let CLIENT_RESPONSE_TAIL_EXEC = ARM_MK_EXEC_RULE client_response_tail_mc;;

let client_handoff termbase exec destination =
 prove(vsubst [termbase,`tail_code:byte list`;destination,`disp:num`]
  `!pc z c ret.
     ensures arm
      (\s. aligned_bytes_loaded s (word pc) tail_code /\ read X30 s=ret /\
           read X0 s=z /\ read X1 s=word c /\
           read PC s=word(pc+(if c=0 then 8 else 0)))
      (\s. read PC s=(if c=0 then ret else word(pc+disp)) /\
           read X0 s=z /\ read X1 s=word c /\ (c=0 \/ read X2 s=word 1))
      (MAYCHANGE [PC;X2] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c=0` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THENL
   [ARM_SIM_TAC exec [1]; ARM_SIM_TAC exec (1--2)]);;
let CLIENT_VEC_HANDOFF = client_handoff `client_vec_tail_mc:byte list` CLIENT_VEC_TAIL_EXEC `7920`;;
let CLIENT_RESPONSE_HANDOFF = client_handoff `client_response_tail_mc:byte list` CLIENT_RESPONSE_TAIL_EXEC `6924`;;

let client_vec_drop_mc = define_word_list "client_vec_drop_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_VEC_DROP_FULL")));;
let client_response_drop_mc = define_word_list "client_response_drop_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_RESPONSE_DROP_FULL")));;
let CLIENT_VEC_DROP_EXEC = ARM_MK_EXEC_RULE client_vec_drop_mc;;
let CLIENT_RESPONSE_DROP_EXEC = ARM_MK_EXEC_RULE client_response_drop_mc;;

let client_drop_complete mc exec destination =
 let apply lemma = ARM_SUBROUTINE_SIM_TAC(mc,exec,0,client_wipe_body_mc,lemma) in
 prove(vsubst [lhs(concl mc),`full_code:byte list`;destination,`dest:num`]
  `!d z n c pc ret.
    n<=c /\ c < 2 EXP 63 /\ val z+c < 2 EXP 64 /\
    nonoverlapping (word pc,80) (d,24) /\ nonoverlapping (word pc,80) (z,c) /\
    nonoverlapping (d,24) (z,c)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) full_code /\ read PC s=word pc /\ read X30 s=ret /\
           read X0 s=d /\ read (memory :> bytes64 d) s=word c /\
           read (memory :> bytes64(word_add d (word 8))) s=z /\
           read (memory :> bytes64(word_add d (word 16))) s=word n)
      (\s. read PC s=(if c=0 then ret else word(pc+dest)) /\
           read X30 s=ret /\ read X0 s=z /\ read X1 s=word c /\ (c=0 \/ read X2 s=word 1) /\
           read (memory :> bytes64(word_add d (word 16))) s=word 0 /\
           read (memory :> bytes(z,c)) s=0)
      (MAYCHANGE [PC;X0;X1;X2;X8;X9;X10] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add d (word 16),8);memory :> bytes(z,c)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  SUBGOAL_THEN `n < 2 EXP 63 /\ val (z:int64)+n < 2 EXP 64 /\ c < 2 EXP 64`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  VAL_INT64_TAC `c:num` THEN ASM_CASES_TAC `c=0` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `n=0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ARM_SIM_TAC exec (1--7) THEN REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL];
    SUBGOAL_THEN `0<c` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC exec (1--2) THEN
    apply CLIENT_INITIALIZED_PASS [`z:int64`;`n:num`;`pc:num`] 3 THEN
    ARM_STEPS_TAC exec (4--6) THEN
    apply CLIENT_CAPACITY_PASS [`z:int64`;`c:num`;`pc:num`] 7 THEN
    ARM_STEPS_TAC exec (8--9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
let CLIENT_VEC_COMPLETE = client_drop_complete client_vec_drop_mc CLIENT_VEC_DROP_EXEC `7988`;;
let CLIENT_RESPONSE_COMPLETE = client_drop_complete client_response_drop_mc CLIENT_RESPONSE_DROP_EXEC `6992`;;

let client_wipe_call name site target =
 let mc=define_word_list ("client_wipe_call_"^name^"_mc")
    (term_of_bytes(load_file(Filename.concat (Sys.getenv "ZDR_CLIENT_DROP_CALLS") (name^".bin")))) in
 let exec=ARM_MK_EXEC_RULE mc in
 let rule=prove(vsubst[lhs(concl mc),`call_code:byte list`;mk_numeral (Num.power_num (Num.num_of_int 2) (Num.num_of_int 64) -/ Num.num_of_int (site-target)),`delta:num`]
   `!pc owner. ensures arm
       (\s. aligned_bytes_loaded s (word pc) call_code /\ read PC s=word pc /\ read X0 s=owner)
       (\s. read PC s=word(pc+delta) /\ read X30 s=word (pc+4) /\ read X0 s=owner)
       (MAYCHANGE [PC;X30] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN ARM_SIM_TAC exec [1]) in
 CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV) (SPEC (mk_small_numeral site) rule);;

let client_wipe_calls = List.map (fun (name,site,target) ->
 ("CLIENT_CALL_"^String.uppercase_ascii name,client_wipe_call name site target)) [
 "prompt_after_encode",0x38aa80,0x389194;
 "body_after_request",0x38aacc,0x389194;
 "response_output_error",0x38ab10,0x389578;
 "prompt_at_error",0x38ab34,0x389194;
 "body_request_error",0x38ab70,0x389194;
 "response_output_ok",0x38ab8c,0x389578
];;

let client_reject name f =
 if can f () then failwith ("unexpected proof of "^name)
 else print_endline ("ZDR_REJECT "^name);;
client_reject "nonzero_store" (fun () -> client_store_value `1`);;
client_reject "past_deallocator_entry"
 (fun () -> client_handoff `client_response_tail_mc:byte list` CLIENT_RESPONSE_TAIL_EXEC `6928`);;

let () =
 let results=["CLIENT_WIPE_PREFIX",CLIENT_WIPE_PREFIX;"CLIENT_INITIALIZED_PASS",CLIENT_INITIALIZED_PASS;
  "CLIENT_CAPACITY_PASS",CLIENT_CAPACITY_PASS;"CLIENT_DROP_LOAD",CLIENT_DROP_LOAD;"CLIENT_DROP_RESET",CLIENT_DROP_RESET;
  "CLIENT_EXACT_STORE",CLIENT_EXACT_STORE;"CLIENT_VEC_HANDOFF",CLIENT_VEC_HANDOFF;
  "CLIENT_RESPONSE_HANDOFF",CLIENT_RESPONSE_HANDOFF;"CLIENT_VEC_COMPLETE",CLIENT_VEC_COMPLETE;
  "CLIENT_RESPONSE_COMPLETE",CLIENT_RESPONSE_COMPLETE] @ client_wipe_calls in
 List.iter(fun (name,th) -> if hyp th<>[] || frees(concl th)<>[] then failwith ("open theorem "^name);
    print_endline ("ZDR_THEOREM "^name); print_endline(string_of_thm th); print_endline "ZDR_END") results;
 check_axioms(); print_endline "ZDR_CLIENT_BUFFER_WIPE_COMPLETE";;
