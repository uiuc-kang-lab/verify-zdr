(* Loop head and return interface shared by the scalar iterator and the linked
   differential double/add. The two ten-limb points occupy disjoint slots.
   The fixed difference, scalar, code and saved iterator state stay live. *)
let dalek_loop_live = new_definition
 `dalek_loop_live pc sp seed raw peer s <=>
    aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\
    aligned_bytes_loaded s (word(pc+880)) candidate_dalek_black_box_mc /\
    read SP s = sp /\ read X21 s = word 0 /\ read X22 s = word_add sp (word 128) /\
    read X29 s = word_add sp (word 256) /\
    read (memory :> bytes256 seed) s = raw /\
    read (memory :> bytes64(word_add sp (word 208))) s = seed /\
    read (memory :> bytes64(word_add sp (word 216))) s = word 0 /\ dalek_peer_limbs sp peer s`;;
let dalek_loop_state = new_definition
 `dalek_loop_state pc sp seed raw peer b i (pq:(num->int64)#(num->int64)) s <=>
    dalek_loop_live pc sp seed raw peer s /\ read X20 s = word 0 /\
    read X23 s = word(bitval b) /\ read (memory :> bytes64(word_add sp (word 224))) s = word i /\
    dalek_ladder_point sp 48 (FST pq) s /\ dalek_ladder_point sp 128 (SND pq) s`;;
let dalek_loop_call = new_definition
 `dalek_loop_call pc sp seed raw peer b i pq s <=>
    read PC s = word_sub (word pc) (word 1756) /\ read X30 s = word(pc+520) /\
    C_ARGUMENTS [word_add sp (word 48);word_add sp (word 128);word_add sp (word 8)] s /\
    dalek_loop_state pc sp seed raw peer b i pq s`;;
let dalek_loop_return = new_definition
 `dalek_loop_return pc sp seed raw peer b i pq s <=>
    read PC s = word(pc+520) /\ dalek_loop_state pc sp seed raw peer b i pq s`;;
let dalek_loop_geometry = new_definition
 `dalek_loop_geometry pc (bb:int64) (sp:int64) (seed:int64) <=>
    aligned 16 sp /\ aligned 16 bb /\ word_add bb (word 16) = sp /\
    ALLPAIRS nonoverlapping [(sp,352);(bb,16)] [(word pc,716);(word(pc+880),20);(seed,32)] /\
    nonoverlapping (bb,16) (sp,352)`;;
let dalek_loop_caller_frame = new_definition
 `dalek_loop_caller_frame bb sp =
    MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
               X19;X20;X23;X24;X25;X26;X27;X28;X30] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes(word_add sp (word 48),160);memory :> bytes(word_add sp (word 224),8);
               memory :> bytes(bb,16)] ,, MAYCHANGE [events]`;;
let dalek_select_pair = new_definition
 `dalek_select_pair (old:bool) b (pq:A#A) = if old <=> b then pq else (SND pq,FST pq)`;;

let dalek_ladder_predicate th =
  let th = SPEC_ALL th in
  GEN_ALL(CONV_RULE (LAND_CONV ETA_CONV) (ABS (rand(lhs(concl th))) th));;

let CANDIDATE_DALEK_INTERCALL = prove
 (`!pc bb sp seed raw peer i old pq.
   i<256 /\ dalek_loop_geometry pc bb sp seed ==>
   ensures arm (dalek_loop_return pc sp seed raw peer old (i+1) pq)
               (dalek_loop_call pc sp seed raw peer (bit i raw) i (dalek_select_pair old (bit i raw) pq))
               (dalek_loop_caller_frame bb sp)`,
  let loaded = [CONJ(CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:byte list->num` candidate_dalek_mul_mc)) TRUTH;
    CONJ(fst CANDIDATE_DALEK_BLACK_BOX_EXEC) TRUTH] in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[dalek_loop_geometry;ALLPAIRS;ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`bb:int64`;`sp:int64`;`seed:int64`;`raw:int256`;`i:num`;`old:bool`;
                `FST(pq:(num->int64)#(num->int64))`;`SND(pq:(num->int64)#(num->int64))`]
                CANDIDATE_DALEK_LADDER_NEXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL];ALL_TAC] THEN
  REWRITE_TAC[dalek_ladder_predicate dalek_loop_return;dalek_ladder_predicate dalek_loop_call;dalek_loop_state;dalek_loop_live;
     dalek_loop_caller_frame;dalek_select_pair;dalek_ladder_point;dalek_peer_limbs;C_ARGUMENTS;SOME_FLAGS] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  BOOL_CASES_TAC `old <=> bit i (raw:int256)` THEN ASM_REWRITE_TAC[FST;SND] THEN
  ARM_ENSURES_SUBSUBLEMMA_TAC loaded "s0" "s1" THEN ASM_REWRITE_TAC[]);;

(* The surrounding ladder may overwrite its live caller registers and scratch.
   The differential call may also write its own lower stack frame and SIMD
   registers. The live state in its postcondition specifies the required ABI. *)
let dalek_full_loop_frame = new_definition
 `dalek_full_loop_frame bb sp scratch n =
   dalek_loop_caller_frame bb sp ,, MAYCHANGE [X1;X2;X21;X22;X29] ,,
   MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15;
              Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25;Q26;Q27;Q28;Q29;Q30;Q31] ,,
   MAYCHANGE [memory :> bytes(scratch,n)]`;;

let CANDIDATE_DALEK_INTERCALL_FRAMED = prove
 (`!pc bb sp seed raw peer i old pq domain scratch n.
     i<256 /\ dalek_loop_geometry pc bb sp seed /\
     (!s t. domain s /\ dalek_loop_caller_frame bb sp s t ==> domain t)
     ==> ensures arm (\s. dalek_loop_return pc sp seed raw peer old (i+1) pq s /\ domain s)
         (\s. dalek_loop_call pc sp seed raw peer (bit i raw) i (dalek_select_pair old (bit i raw) pq) s /\ domain s)
         (dalek_full_loop_frame bb sp scratch n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `dalek_loop_caller_frame bb sp` THEN CONJ_TAC THENL
   [REWRITE_TAC[dalek_full_loop_frame;dalek_loop_caller_frame;SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC;ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC CANDIDATE_DALEK_INTERCALL THEN ASM_REWRITE_TAC[]);;

let dalek_previous_bit = new_definition
 `dalek_previous_bit (raw:int256) j = if j=0 then F else bit(255-j) raw`;;

let dalek_ladder_trajectory = new_recursive_definition num_RECURSION
 `(dalek_ladder_trajectory (raw:int256) diff (initial:A#A) 0 = initial) /\
  (dalek_ladder_trajectory raw diff initial (SUC j) =
    diff(dalek_select_pair (dalek_previous_bit raw j) (bit(254-j) raw)
          (dalek_ladder_trajectory raw diff initial j)))`;;
let dalek_ladder_selected = new_definition
 `dalek_ladder_selected raw diff initial j =
    dalek_select_pair (dalek_previous_bit raw j) (bit(254-j) raw)
                      (dalek_ladder_trajectory raw diff initial j)`;;

let DALEK_LOOP_CHAIN = prove
 (`!call ret (frame:armstate->armstate->bool).
   frame ,, frame = frame /\
   (!j. j<255 ==> ensures arm (call j) (ret(SUC j)) frame) /\
   (!j. 0<j /\ j<255 ==> ensures arm (ret j) (call j) frame)
   ==> ensures arm (call 0) (ret 255) frame`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j<255 ==> ensures arm (call 0) (ret(SUC j)) frame` MP_TAC THENL
   [INDUCT_TAC THEN DISCH_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC `call(SUC j):armstate->bool` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC `ret(SUC j):armstate->bool` THEN
      ASM_SIMP_TAC[ARITH_RULE `SUC j<255 ==> j<255`;ARITH_RULE `0<SUC j`];
      ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `254`) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]]);;

(* The only external execution premise concerns differential_add_and_double.
   valid constrains its limb inputs; diff is its two-point result at the fixed
   peer difference. domain can supply the callee's own linked code and tables. *)
let dalek_differential_contract = new_definition
 `dalek_differential_contract pc bb sp seed raw peer domain valid diff scratch n <=>
    !b i pq. valid pq ==>
      ensures arm (\s. dalek_loop_call pc sp seed raw peer b i pq s /\ domain s)
        (\s. dalek_loop_return pc sp seed raw peer b i (diff pq) s /\ domain s)
        (dalek_full_loop_frame bb sp scratch n)`;;

let DALEK_PREVIOUS_SUCC = prove
 (`!raw j. dalek_previous_bit raw (SUC j) = bit(254-j) raw`,
  REWRITE_TAC[dalek_previous_bit;NOT_SUC;ARITH_RULE `255-SUC j = 254-j`]);;

let CANDIDATE_DALEK_LADDER_255 =
  let call = `\j s. dalek_loop_call pc sp seed raw peer (bit(254-j) raw) (254-j)
                        (dalek_ladder_selected raw diff initial j) s /\ domain s`
  and ret = `\j s. dalek_loop_return pc sp seed raw peer (dalek_previous_bit raw j) (255-j)
                         (dalek_ladder_trajectory raw diff initial j) s /\ domain s` in
  let frame = `dalek_full_loop_frame bb sp scratch n` in
  let chain = BETA_RULE(SPECL [call;ret;frame] DALEK_LOOP_CHAIN) in
  let contract = `dalek_differential_contract pc bb sp seed raw peer domain valid diff scratch n` in
  let guard = list_mk_conj [`dalek_loop_geometry pc (bb:int64) (sp:int64) (seed:int64)`;
    `!s t. domain s /\ dalek_loop_caller_frame bb sp s t ==> domain t`; contract;
    `!j. j<255 ==> valid(dalek_ladder_selected (raw:int256) diff (initial:(num->int64)#(num->int64)) j)`] in
  GEN_ALL(prove(mk_imp(guard,snd(dest_imp(concl chain))),
    STRIP_TAC THEN MATCH_MP_TAC chain THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[dalek_full_loop_frame;dalek_loop_caller_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[DALEK_PREVIOUS_SUCC;ARITH_RULE `255-SUC j = 254-j`;
                  dalek_ladder_trajectory;GSYM dalek_ladder_selected] THEN
      MATCH_MP_TAC(REWRITE_RULE[dalek_differential_contract] (ASSUME contract)) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `255-j = (254-j)+1` SUBST1_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      REWRITE_TAC[dalek_ladder_selected] THEN MATCH_MP_TAC CANDIDATE_DALEK_INTERCALL_FRAMED THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC]));;

let dalek_exhausted_points = new_definition
 `dalek_exhausted_points pc sp (pq:(num->int64)#(num->int64)) s <=>
    read PC s = word(pc+596) /\ read SP s = sp /\ read X8 s = word 0 /\ read X22 s = word_add sp (word 128) /\
    read Q2 s = read (memory :> bytes128(word_add sp (word 48))) s /\
    read Q3 s = read (memory :> bytes128(word_add sp (word 64))) s /\
    read Q1 s = read (memory :> bytes128(word_add sp (word 128))) s /\
    dalek_ladder_point sp 48 (FST pq) s /\ dalek_ladder_point sp 128 (SND pq) s`;;

let CANDIDATE_DALEK_RETURN_TO_SELECT = prove
 (`!pc bb sp seed seedvalue peer pq domain scratch n.
   dalek_loop_geometry pc bb sp seed ==>
   ensures arm (\s. dalek_loop_return pc sp seed (dalek_clamped_scalar seedvalue) peer F 0 pq s /\ domain s)
      (dalek_exhausted_points pc sp pq) (dalek_full_loop_frame bb sp scratch n)`,
  let loaded = [CONJ(CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:byte list->num` candidate_dalek_mul_mc)) TRUTH;
    CONJ(fst CANDIDATE_DALEK_BLACK_BOX_EXEC) TRUTH] in
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_loop_geometry;ALLPAIRS;ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`bb:int64`;`sp:int64`;`seedvalue:int256`] CANDIDATE_DALEK_CLAMPED_EXIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[dalek_loop_return;dalek_loop_state;dalek_loop_live;dalek_ladder_predicate dalek_exhausted_points;
              dalek_full_loop_frame;dalek_loop_caller_frame;dalek_ladder_point;dalek_peer_limbs;SOME_FLAGS;
              DALEK_CLAMPED_ENDPOINTS;BITVAL_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARM_ENSURES_SUBSUBLEMMA_TAC loaded "s0" "s1" THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_DALEK_CLAMPED_LADDER_255 =
  let clamp = `dalek_clamped_scalar(seedvalue:int256)` in
  let run = INST [clamp,`raw:int256`] (SPEC_ALL CANDIDATE_DALEK_LADDER_255) in
  let norm = CONV_RULE(RAND_CONV(REWRITE_CONV[dalek_ladder_selected;dalek_previous_bit;
      dalek_select_pair;CONJUNCT1 dalek_ladder_trajectory] THENC DEPTH_CONV NUM_RED_CONV THENC
      REWRITE_CONV[DALEK_CLAMPED_ENDPOINTS])) in
  let run = norm run in
  let guard,result = dest_imp(concl run) in let h,args = strip_comb result in
  let output = vsubst [clamp,`raw:int256`] `dalek_exhausted_points pc sp (dalek_ladder_trajectory raw diff initial 255)` in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd args;el 1 args;output;el 3 args])),
    STRIP_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (el 2 args) THEN CONJ_TAC THENL
     [REWRITE_TAC[dalek_full_loop_frame;dalek_loop_caller_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC run THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CANDIDATE_DALEK_RETURN_TO_SELECT THEN ASM_REWRITE_TAC[]]));;
