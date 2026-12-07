(* Runs after the original CLIENT_RESPONSE_COMPLETE theorem. All inputs are
   from the same selected client executable. The standalone checker binds them. *)
let cancel_mc name =
 define_word_list ("cancel_"^name^"_mc")
  (term_of_bytes(load_file(Filename.concat (Sys.getenv "ZDR_CANCEL_CODE") (name^".bin"))));;
let cancel_main_mc=cancel_mc "main";;
let cancel_body_mc=cancel_mc "body";;
let cancel_guard_mc=cancel_mc "guard";;
let cancel_ctor_mc=cancel_mc "construct";;
let CANCEL_MAIN_EXEC=ARM_MK_EXEC_RULE cancel_main_mc;;
let CANCEL_BODY_EXEC=ARM_MK_EXEC_RULE cancel_body_mc;;
let CANCEL_GUARD_EXEC=ARM_MK_EXEC_RULE cancel_guard_mc;;
let CANCEL_CTOR_EXEC=ARM_MK_EXEC_RULE cancel_ctor_mc;;

(* Read exactly the initialized ten-byte, status-two descriptor. Hold on to
   the original pointer and capacity, including if capacity exceeds length. *)
let CANCEL_BODY = prove
 (`!pc d z ret. ensures arm
   (\s. aligned_bytes_loaded s (word pc) cancel_body_mc /\ read PC s=word pc /\
        read X0 s=d /\ read X30 s=ret /\ read (memory :> bytes64(word_add d (word 8))) s=z /\
        read (memory :> bytes64(word_add d (word 16))) s=word 10)
   (\s. read PC s=ret /\ read X0 s=word_add z (word 10) /\ read X1 s=word 0)
   (MAYCHANGE [PC;X0;X1;X8;X9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC CANCEL_BODY_EXEC (1--7));;

let CANCEL_CONSTRUCTOR = prove
 (`!pc d (z:int64) cap r ret.
    nonoverlapping (word pc,160) (r,25) /\ nonoverlapping (d,24) (r,25) ==>
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) cancel_construct_mc /\ read PC s=word pc /\
         read X0 s=d /\ read X1 s=word 2 /\ read X8 s=r /\ read X30 s=ret /\
         read (memory :> bytes128 d) s=word_join z (word cap:int64) /\
         read (memory :> bytes64(word_add d (word 16))) s=word 10)
    (\s. read PC s=ret /\ read (memory :> bytes128 r) s=word_join z (word cap:int64) /\
         read (memory :> bytes64(word_add r (word 16))) s=word 10 /\
         read (memory :> bytes8(word_add r (word 24))) s=word 2)
    (MAYCHANGE [PC;X9;X10;X11] ,, MAYCHANGE [Q0] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(r,25)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ARM_SIM_TAC CANCEL_CTOR_EXEC (1--14));;

(* A real nonzero status takes the seven-instruction error guard. Its executed
   instructions read no body bytes, open no stdout and make no output call. *)
let cancel_guard_target target = prove
 (vsubst [target,`destination:num`] `!pc body ret e. ensures arm
   (\s. aligned_bytes_loaded s (word pc) cancel_guard_mc /\ read PC s=word pc /\
        read X0 s=word 2 /\ read X1 s=body /\ read X2 s=word 0 /\
        read X30 s=ret /\ read events s=e)
   (\s. read PC s=word(pc+destination) /\ read X30 s=ret /\ read X0 s=word 42 /\ read X2 s=word 41 /\
        read X1 s=word_add (word_and (word(pc+8)) (word 0xfffffffffffff000)) (word 18446744073708130824) /\
        read events s=CONS (EventJump(word(pc+24),word(pc+1696064))) (CONS (EventJump(word(pc+4),word(pc+8))) e))
   (MAYCHANGE [PC;X0;X1;X2] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC CANCEL_GUARD_EXEC (1--7) THEN TRY(CONV_TAC WORD_RULE));;

let CANCEL_GUARD=cancel_guard_target `1696064`;;

(* Main invokes Response::body on precisely the stack owner rooted at FP-48. *)
let CANCEL_MAIN_BODY_CALL = prove
 (`!pc d. ensures arm
   (\s. aligned_bytes_loaded s (word pc) cancel_main_mc /\ read PC s=word pc /\
        read X29 s=word_add d (word 48) /\ read (memory :> bytes8(word_add d (word 24))) s=word 2)
   (\s. read PC s=word(pc+1608264) /\ read X30 s=word(pc+12) /\ read X0 s=d /\ read X24 s=word 2)
   (MAYCHANGE [PC;X0;X24;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN
  ARM_SIM_TAC CANCEL_MAIN_EXEC (1--3) THEN TRY(CONV_TAC WORD_RULE));;

let cancel_word_delta delta =
 mk_numeral(if delta>=0 then Num.num_of_int delta else
   Num.power_num (Num.num_of_int 2) (Num.num_of_int 64) +/ Num.num_of_int delta);;

let CANCEL_MAIN_RELEASE_CALL = prove
 (vsubst [cancel_word_delta (-6696),`offset:num`]
  `!pc z. ensures arm
   (\s. aligned_bytes_loaded s (word pc) cancel_main_mc /\ read PC s=word(pc+12) /\
        read X0 s=word_add z (word 10) /\ read X1 s=word 0 /\ read X24 s=word 2)
   (\s. read PC s=word(pc+offset) /\ read X30 s=word(pc+36) /\
        read X0 s=word 2 /\ read X1 s=word_add z (word 10) /\ read X2 s=word 0)
   (MAYCHANGE [PC;X0;X1;X2;X3;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CANCEL_MAIN_EXEC (1--6));;

let CANCEL_MAIN_BOX_CALL = prove
 (`!pc err. ~(err=word 0) ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) cancel_main_mc /\ read PC s=word(pc+36) /\ read X0 s=err)
   (\s. read PC s=word(pc+348) /\ read X30 s=word(pc+52) /\ read X0 s=word 8 /\ read X25 s=err)
   (MAYCHANGE [PC;X0;X25;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val (err:int64)=0)` ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  ARM_SIM_TAC CANCEL_MAIN_EXEC (1--4));;

let cancel_owner_argument displacement = prove
 (vsubst[displacement,`shift:num`; cancel_word_delta (-5464),`offset:num`]
  `!pc d box err. nonoverlapping (word pc,68) (box,8) ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) cancel_main_mc /\ read PC s=word(pc+52) /\
        read X29 s=word_add d (word 48) /\ read X25 s=err /\ read X0 s=box)
   (\s. read PC s=word(pc+offset) /\ read X30 s=word(pc+68) /\ read X0 s=word_add d (word shift) /\
        read (memory :> bytes64 box) s=err)
   (MAYCHANGE [PC;X0;X24;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(box,8)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CANCEL_MAIN_EXEC (1--4) THEN CONV_TAC WORD_RULE);;

let CANCEL_MAIN_OWNER_CALL=REWRITE_RULE[WORD_ADD_0] (cancel_owner_argument `0`);;

(* Conditional composition at the post-request caller cut. The opaque calls
   return normally on these actual ABI inputs and may write their own scratch,
   including boxed error storage. Their writable region excludes the live
   response allocation, descriptor and the selected instruction regions. *)
let CANCEL_SUBREGION = prove
 (`!a:int64. !n b m q k. contained (a,n) (b,m) /\ nonoverlapping (b,m) (q,k)
    ==> nonoverlapping (a,n) (q,k) /\ nonoverlapping (q,k) (a,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[contained;nonoverlapping;CONTAINED_MODULO_SETWISE;NONOVERLAPPING_MODULO_SETWISE] THEN SET_TAC[]);;

let CANCEL_AUTHENTICATED_OWNER_DISPOSAL =
 let codefacts=[aligned_bytes_loaded;bytes_loaded;fst CANCEL_MAIN_EXEC;fst CANCEL_BODY_EXEC;
                fst CANCEL_GUARD_EXEC;fst CLIENT_RESPONSE_DROP_EXEC] in
 let norm th=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)(REWRITE_RULE (DIVIDES_MOD::codefacts) th) in
 let step name th = MP_TAC(norm th) THEN ARM_BIGSTEP_TAC CANCEL_MAIN_EXEC name in
 let abi=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] in
 prove
 (`!d z cap tmp k.
    10<=cap /\ cap<2 EXP 63 /\ val z+cap<2 EXP 64 /\
    ALLPAIRS nonoverlapping [(tmp,k)]
       [(d,25);(z,cap);(word 3713744,68);(word 5322008,56);(word 3707048,28);(word 3708280,80)] /\
    nonoverlapping (d,25) (z,cap) /\
    ALLPAIRS nonoverlapping [(d,25);(z,cap)]
       [(word 3713744,68);(word 5322008,56);(word 3707048,28);(word 3708280,80)] ==>
    ensures arm
      (\s. read PC s=word 5403112 /\ read X30 s=word 3713780 /\ read X0 s=word 42 /\ read X1 s=word 2286088 /\
           read X2 s=word 41 /\ read X29 s=word_add d (word 48) /\
           read (memory :> bytes64 d) s=word cap /\
           read (memory :> bytes64(word_add d (word 8))) s=z /\
           read (memory :> bytes64(word_add d (word 16))) s=word 10)
      (\s. read PC s=word 3713780 /\ ~(read X0 s=word 0))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,, MAYCHANGE [memory :> bytes(tmp,k)])
    ==> (!err. ~(err=word 0) ==> ensures arm
      (\s. read PC s=word 3714092 /\ read X30 s=word 3713796 /\ read X0 s=word 8 /\
           read X25 s=err /\ read X29 s=word_add d (word 48) /\
           read (memory :> bytes64 d) s=word cap /\
           read (memory :> bytes64(word_add d (word 8))) s=z /\
           read (memory :> bytes64(word_add d (word 16))) s=word 10)
      (\s. read PC s=word 3713796 /\ contained (read X0 s,8) (tmp,k))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,, MAYCHANGE [memory :> bytes(tmp,k)]))
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word 3713744) cancel_main_mc /\
           aligned_bytes_loaded s (word 5322008) cancel_body_mc /\
           aligned_bytes_loaded s (word 3707048) cancel_guard_mc /\
           aligned_bytes_loaded s (word 3708280) client_response_drop_mc /\
           read PC s=word 3713744 /\ read X29 s=word_add d (word 48) /\
           read (memory :> bytes64 d) s=word cap /\ read (memory :> bytes64(word_add d (word 8))) s=z /\
           read (memory :> bytes64(word_add d (word 16))) s=word 10 /\
           read (memory :> bytes8(word_add d (word 24))) s=word 2 /\
           read (memory :> bytes8(word_add z (word 9))) s=word 2)
      (\s. read PC s=word 3715272 /\ read X0 s=z /\ read X1 s=word cap /\ read X2 s=word 1 /\
           read X30 s=word 3713812 /\ read (memory :> bytes64(word_add d (word 16))) s=word 0 /\
           read (memory :> bytes(z,cap)) s=0)
      (\s t. ?slot:int64. contained (slot,8) (tmp,k) /\
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X24;X25;X30] ,,
        MAYCHANGE [memory :> bytes(tmp,k);memory :> bytes(slot,8);
                   memory :> bytes(word_add d (word 16),8);memory :> bytes(z,cap)]) s t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  REWRITE_TAC abi THEN DISCH_THEN(LABEL_TAC "error") THEN DISCH_THEN(LABEL_TAC "box") THEN
  SUBGOAL_THEN `~(cap=0) /\ 10<2 EXP 63` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC (map norm ths)) THEN
  REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  step "s1" (SPECL[`3713744`;`d:int64`] CANCEL_MAIN_BODY_CALL) THEN
  step "s2" (REWRITE_RULE abi(SPECL[`5322008`;`d:int64`;`z:int64`;`word 3713756:int64`] CANCEL_BODY)) THEN
  step "s3" (SPECL[`3713744`;`z:int64`] CANCEL_MAIN_RELEASE_CALL) THEN
  step "s4" (REWRITE_RULE abi(SPECL[`3707048`;`word_add z (word 10):int64`;`word 3713780:int64`;
      `read events s3`] CANCEL_GUARD)) THEN
  USE_THEN "error" (step "s5") THEN
  ABBREV_TAC `err:int64=read X0 s5` THEN
  MP_TAC(SPECL[`3713744`;`err:int64`] CANCEL_MAIN_BOX_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(step "s6")] THEN
  USE_THEN "box" (MP_TAC o SPEC `err:int64`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(step "s7")] THEN
  ABBREV_TAC `box:int64=read X0 s7` THEN
  MAP_EVERY (fun (q,k) -> MP_TAC(SPECL [`box:int64`;`8`;`tmp:int64`;`k:num`;q;k] CANCEL_SUBREGION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC])
   [`word 3713744:int64`,`68`; `word 5322008:int64`,`56`; `word 3707048:int64`,`28`;
    `word 3708280:int64`,`80`; `d:int64`,`25`; `z:int64`,`cap:num`] THEN
  MP_TAC(SPECL[`3713744`;`d:int64`;`box:int64`;`err:int64`] CANCEL_MAIN_OWNER_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(step "s8")] THEN
  MP_TAC(SPECL[`d:int64`;`z:int64`;`10`;`cap:num`;`3708280`;`word 3713812:int64`] CLIENT_RESPONSE_COMPLETE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN(fun th -> step "s9" (REWRITE_RULE (ASSUME `~(cap=0)`::abi) th))] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `box:int64` THEN ASM_REWRITE_TAC[] THEN MONOTONE_MAYCHANGE_TAC);;


let reject_cancel name attempt = if can attempt () then failwith ("unexpected proof of "^name)
 else print_endline ("ZDR_CANCEL_REJECT "^name);;
reject_cancel "wrong_drop_descriptor" (fun () -> cancel_owner_argument `8`);;
reject_cancel "eligible_output_path" (fun () -> cancel_guard_target `28`);;
let () =
 List.iter(fun (n,th) ->
   if hyp th<>[] || frees(concl th)<>[] || type_vars_in_term(concl th)<>[]
   then failwith ("open theorem "^n);
   print_endline ("ZDR_CANCEL "^n); print_endline(string_of_thm th); print_endline "ZDR_END")
  ["CANCEL_BODY",CANCEL_BODY;"CANCEL_CONSTRUCTOR",CANCEL_CONSTRUCTOR;"CANCEL_GUARD",CANCEL_GUARD;
   "CANCEL_MAIN_BODY_CALL",CANCEL_MAIN_BODY_CALL;"CANCEL_MAIN_RELEASE_CALL",CANCEL_MAIN_RELEASE_CALL;
   "CANCEL_MAIN_BOX_CALL",CANCEL_MAIN_BOX_CALL;"CANCEL_MAIN_OWNER_CALL",CANCEL_MAIN_OWNER_CALL;
   "CANCEL_AUTHENTICATED_OWNER_DISPOSAL",CANCEL_AUTHENTICATED_OWNER_DISPOSAL];
 check_axioms(); print_endline "ZDR_CANCELLED_WIPE_COMPLETE";;
