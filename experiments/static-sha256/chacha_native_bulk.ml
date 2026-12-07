(* Linked ApplyBlocksCtx from its ABI entry through return for n positive
   64-byte blocks. The invariant relates every finished output and every
   unread input to its original plaintext. In-place and disjoint buffers
   are both allowed; the 32-bit ChaCha counter wraps modulo 2^32. *)
let CHACHA20_ADVANCE_ZERO = prove
 (`!v. chacha20_advance 0 v=v`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_advance;WORD_ADD_0]);;

let CHACHA20_ADVANCE_STEP = prove
 (`!v i. chacha20_advance 1 (chacha20_advance i v)=chacha20_advance (i+1) v`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_advance;WORD_ADD;WORD_ADD_ASSOC]);;

let CHACHA20_COUNTER_ADVANCE = prove
 (`!v i. chacha20_counter (chacha20_advance i v) = word_add (chacha20_counter v) (word i)`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_advance;chacha20_counter]);;

let CHACHA20_CACHE_ADVANCE = prove
 (`!v sp i s. chacha20_bulk_cache sp (chacha20_advance i v) s <=> chacha20_bulk_cache sp v s`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_advance;chacha20_bulk_cache]);;

let CHACHA20_OUTER_COUNTER = prove
 (`!v s. chacha20_bulk_outer_regs v s ==> read X4 s = word_zx(chacha20_counter v)`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_bulk_outer_regs;chacha20_counter] THEN MESON_TAC[]);;

let chacha20_bulk_rows = new_definition
 `chacha20_bulk_rows src dst v msg n done_count first_unread s <=>
   (!j. j < done_count ==> chacha20_words_at (chacha20_bulk_address dst j)
         (chacha20_xor (msg j) (chacha20_block (chacha20_advance j v))) s) /\
   (!j. first_unread <= j /\ j<n ==> chacha20_words_at (chacha20_bulk_address src j) (msg j) s)`;;

let CHACHA20_ROWS_STABLE = prove
 (`!action safe. (!base v s t. safe base /\ chacha20_words_at base v s /\ action s t
                          ==> chacha20_words_at base v t)
   ==> !src dst v msg n done_count first_unread.
       (!j. j<done_count ==> safe (chacha20_bulk_address dst j)) /\
       (!j. first_unread<=j /\ j<n ==> safe (chacha20_bulk_address src j)) ==>
       !s t. chacha20_bulk_rows src dst v msg n done_count first_unread s /\ action s t ==>
             chacha20_bulk_rows src dst v msg n done_count first_unread t`,
   REWRITE_TAC[chacha20_bulk_rows] THEN MESON_TAC[]);;

let CHACHA20_ROWS_SPLIT = prove
 (`!src dst v msg n i s. i<n /\ chacha20_bulk_rows src dst v msg n i i s ==>
     chacha20_words_at (chacha20_bulk_address src i) (msg i) s /\
     chacha20_bulk_rows src dst v msg n i (i+1) s`,
   REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_bulk_rows] THEN STRIP_TAC THEN
   REPEAT CONJ_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL];
     FIRST_ASSUM ACCEPT_TAC;
     X_GEN_TAC `j:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let CHACHA20_ROWS_JOIN = prove
 (`!src dst v msg n i s.
     chacha20_words_at (chacha20_bulk_address dst i) (chacha20_xor (msg i) (chacha20_block (chacha20_advance i v))) s /\
     chacha20_bulk_rows src dst v msg n i (i+1) s ==>
     chacha20_bulk_rows src dst v msg n (i+1) (i+1) s`,
   REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_bulk_rows] THEN STRIP_TAC THEN CONJ_TAC THENL
    [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num=i` THEN ASM_REWRITE_TAC[] THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;FIRST_ASSUM ACCEPT_TAC]);;

(* A write in the current block preserves the rest of the plaintext and
   the ciphertext prefix. At function entry and return only the private
   stack frame and the core's counter, respectively, are written. *)
let chacha20_bulk_stable_words frame defs areas =
  let same32=dalek_framed_read frame defs areas `memory :> bytes32(p:int64)` `4` in
  let layout=dalek_region_layout areas `[(base:int64,64)]` in
  let action=list_mk_comb(frame,[`s:armstate`;`t:armstate`]) in
  let body=vsubst[action,`changed:bool`]
    `!v. chacha20_words_at base v s /\ changed ==> chacha20_words_at base v t` in
  GEN_ALL(prove(mk_imp(layout,body),
    REWRITE_TAC[CHACHA20_MEMORY_WORD_FIELDS;ALLPAIRS;ALL] THEN REPEAT(FIRST [GEN_TAC;DISCH_THEN STRIP_ASSUME_TAC]) THEN
    MAP_EVERY (fun k -> let a=if k=0 then `base:int64` else
        mk_binop `word_add:int64->int64->int64` `base:int64` (mk_comb(`word:num->int64`,mk_small_numeral k)) in
      MP_TAC(INST[a,`p:int64`] same32) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC]) (map (( * ) 4) (0--15)) THEN
    ASM_REWRITE_TAC[]));;

let chacha20_run_frame run =
  let _,ens = dest_imp(concl(SPEC_ALL run)) in el 3 (snd(strip_comb ens));;

let CANDIDATE_CHACHA20_ENTER_PRESERVES =
  chacha20_bulk_stable_words (chacha20_run_frame CANDIDATE_CHACHA20_BULK_ENTER) [] `[(sp:int64,176)]`;;
let CANDIDATE_CHACHA20_STEP_PRESERVES =
  GEN_ALL(INST [`chacha20_bulk_address dst i`,`dest:int64`] (SPEC_ALL
    (chacha20_bulk_stable_words `chacha20_bulk_one_frame dest` [chacha20_bulk_one_frame;SOME_FLAGS]
       `[(dest:int64,64)]`)));;
let CANDIDATE_CHACHA20_LEAVE_PRESERVES =
  chacha20_bulk_stable_words (chacha20_run_frame CANDIDATE_CHACHA20_BULK_LEAVE) [] `[(word_add core (word 48):int64,4)]`;;
let CANDIDATE_CHACHA20_BACK_PRESERVES =
  chacha20_bulk_stable_words (chacha20_run_frame CANDIDATE_CHACHA20_BULK_BACK) [] `[(word 0:int64,0)]`;;

let chacha20_add_rows run steady completed unread =
  let run=SPEC_ALL run and steady=SPEC_ALL steady in
  let g,ens=dest_imp(concl run) in let _,args=strip_comb ens in
  let action=el 3 args in
  let guard=fst(dest_imp(concl steady)) in
  let stable=BETA_RULE(ISPECL [action;mk_abs(`base:int64`,guard)] CHACHA20_ROWS_STABLE) in
  let readrule=prove(fst(dest_imp(concl stable)),
     REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (UNDISCH steady) THEN
     ASM_REWRITE_TAC[]) in
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let keep=BETA_RULE(SPECL [`src:int64`;`dst:int64`;v;mk_var("msg",mk_fun_ty `:num` (type_of v));
                            `n:num`;completed;unread] (MP stable readrule)) in
  let all=mk_conj(g,fst(dest_imp(concl keep))) in let l,r=CONJ_PAIR(ASSUME all) in
  GEN_ALL(DISCH all (BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ (MP keep r) (MP run l)))));;

let CANDIDATE_CHACHA20_ENTER_ROWS = chacha20_add_rows
  CANDIDATE_CHACHA20_BULK_ENTER CANDIDATE_CHACHA20_ENTER_PRESERVES `0` `0`;;
let CANDIDATE_CHACHA20_LEAVE_ROWS = chacha20_add_rows
  CANDIDATE_CHACHA20_BULK_LEAVE CANDIDATE_CHACHA20_LEAVE_PRESERVES `n:num` `n:num`;;
let CANDIDATE_CHACHA20_STEP_ROWS =
  let v = mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let vi=mk_comb(`chacha20_advance i`,v) and mi=mk_comb(mk_var("msg",mk_fun_ty `:num` (type_of v)),`i:num`) in
  chacha20_add_rows (INST[vi,v;mi,mk_var("plaintext",type_of v)] (SPEC_ALL CANDIDATE_CHACHA20_BULK_STEP))
    CANDIDATE_CHACHA20_STEP_PRESERVES `i:num` `i+1`;;
let CANDIDATE_CHACHA20_BACK_ROWS =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  chacha20_add_rows (INST[mk_comb(`chacha20_advance i`,v),v] (SPEC_ALL CANDIDATE_CHACHA20_BULK_BACK))
    CANDIDATE_CHACHA20_BACK_PRESERVES `i:num` `i:num`;;

let chacha20_bulk_geometry = new_definition
 `chacha20_bulk_geometry pc (sp:int64) core desc src dst n <=>
     0<n /\ 64*n<2 EXP 64 /\ aligned 16 sp /\
     ALLPAIRS nonoverlapping [(sp,176)] [(core,64);(desc,24);(word pc,872);(src,64*n);(dst,64*n)] /\
     nonoverlapping (dst,64*n) (word pc,872) /\
     nonoverlapping (word_add core (word 48),4) (word pc,872) /\
     nonoverlapping (word_add core (word 48),4) (dst,64*n) /\
     (src=dst \/ nonoverlapping (src,64*n) (dst,64*n))`;;

let CHACHA20_ROWS_EMPTY = prove
 (`!src dst v msg n s. chacha20_bulk_rows src dst v msg n 0 0 s <=>
     !j. j<n ==> chacha20_words_at (chacha20_bulk_address src j) (msg j) s`,
  REWRITE_TAC[chacha20_bulk_rows;LT;LE_0]);;
let CHACHA20_ROWS_FULL = prove
 (`!src dst v msg n s. chacha20_bulk_rows src dst v msg n n n s <=>
     !j. j<n ==> chacha20_words_at (chacha20_bulk_address dst j)
       (chacha20_xor (msg j) (chacha20_block (chacha20_advance j v))) s`,
  REWRITE_TAC[chacha20_bulk_rows;ARITH_RULE `~(n<=j /\ j<n)`]);;

let CANDIDATE_CHACHA20_BULK_BLOCKS =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let msg=mk_var("msg",mk_fun_ty `:num` (type_of v)) in
  let finish=INST [mk_binop `word_add:int32->int32->int32` (mk_comb(`chacha20_counter`,v)) `word n:int32`,`ctr:int32`]
                  (SPEC_ALL CANDIDATE_CHACHA20_LEAVE_ROWS) in
  let rows th i s = SPECL [`src:int64`;`dst:int64`;v;msg;`n:num`;i;s] th in
  let empty=prove(`!a b:int64 n. nonoverlapping (a,0) (b,n)`,SIMP_TAC[NONOVERLAPPING_TRIVIAL]) in
  let geometry=REWRITE_TAC[ALLPAIRS;ALL;empty] THEN REPEAT STRIP_TAC THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
    REWRITE_TAC[chacha20_bulk_address] THEN NONOVERLAPPING_TAC in
  let apply run before after =
    MP_TAC run THEN ANTS_TAC THENL [geometry;ALL_TAC] THEN
    REWRITE_TAC[chacha20_bulk_one_frame;SOME_FLAGS;CHACHA20_CACHE_ADVANCE;CHACHA20_ADVANCE_STEP;
                CHACHA20_ADVANCE_ZERO] THEN
    MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN CONJ_TAC THENL [before;ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[chacha20_bulk_address] THEN SUBSUMED_MAYCHANGE_TAC;after] in
  let straightforward = REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CHACHA20_ROWS_EMPTY;CHACHA20_ROWS_FULL] in
  prove
  (`!pc sp core desc src dst n v msg link. chacha20_bulk_geometry pc sp core desc src dst n ==>
     ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s=word pc /\
           read SP s=word_add sp (word 176) /\ read X0 s=core /\ read X1 s=desc /\ read X30 s=link /\
           read (memory :> bytes64 desc) s=src /\ read (memory :> bytes64(word_add desc (word 8))) s=dst /\
           read (memory :> bytes64(word_add desc (word 16))) s=word n /\ chacha20_words_at core v s /\
           (!j. j<n ==> chacha20_words_at (chacha20_bulk_address src j) (msg j) s))
      (\s. read PC s=link /\ read SP s=word_add sp (word 176) /\
           read (memory :> bytes32(word_add core (word 48))) s=word_add (chacha20_counter v) (word n) /\
           (!j. j<n ==> chacha20_words_at (chacha20_bulk_address dst j)
               (chacha20_xor (msg j) (chacha20_block (chacha20_advance j v))) s))
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                  X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,176);memory :> bytes(dst,64*n);memory :> bytes(word_add core (word 48),4)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[chacha20_bulk_geometry;ALLPAIRS;ALL;SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN SUBGOAL_THEN `~(n=0) /\ n<2 EXP 64` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `n:num` `pc+112` `pc+828`
    `\i s. read SP s=sp /\ read X20 s=word i /\ chacha20_bulk_outer_regs (chacha20_advance i v) s /\
           chacha20_bulk_cache sp v s /\ chacha20_bulk_saved sp core src dst n link s /\
           chacha20_bulk_rows src dst v msg n i i s /\ (i=0 \/ (read ZF s <=> i=n))` THEN
  ASM_REWRITE_TAC[CHACHA20_ADVANCE_ZERO] THEN REPEAT CONJ_TAC THENL
   [apply (SPEC_ALL CANDIDATE_CHACHA20_ENTER_ROWS) straightforward straightforward;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    apply (SPEC_ALL CANDIDATE_CHACHA20_STEP_ROWS)
     (X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN MP_TAC(rows CHACHA20_ROWS_SPLIT `i:num` `s:armstate`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[])
     (MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN STRIP_TAC THEN MP_TAC(rows CHACHA20_ROWS_JOIN `i:num` `t:armstate`) THEN ASM_REWRITE_TAC[]);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN apply (SPEC_ALL CANDIDATE_CHACHA20_BACK_ROWS)
     (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]) straightforward;
    apply finish
      (X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[chacha20_bulk_saved]) THEN
       MP_TAC(SPECL[mk_comb(`chacha20_advance n`,v);`s:armstate`] CHACHA20_OUTER_COUNTER) THEN
       ASM_REWRITE_TAC[CHACHA20_COUNTER_ADVANCE] THEN ASM_MESON_TAC[])
      (REWRITE_TAC[CHACHA20_ROWS_FULL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
       FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[])]);;
