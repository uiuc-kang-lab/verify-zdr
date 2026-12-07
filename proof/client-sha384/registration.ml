(* The row fields are the index in ossl_sha384_functions, the dispatch
   identifier, branch-table byte, EVP_MD offset, linked callback and
   number of instructions that process the row. *)
let sha384_registration_rows =
  [(0,1,10,128,0x4a2628,13); (1,3,54,144,0x45d360,13);
   (2,4,26,152,0x4a265c,13); (3,6,43,176,0x4a26c0,13);
   (4,7,49,192,0x4a26d4,12); (5,15,80,184,0x4a2758,13);
   (6,8,38,200,0x4a279c,12); (7,11,16,224,0x512114,12);
   (8,2,32,136,0x4a27ac,13)];;

let SHA384_PROVIDER_REGISTRATION =
  let s=`s:armstate` in
  let info (row,id,jump,slot,callback,_) =
    let put xs tm=vsubst(map (fun (n,v)->mk_small_numeral n,v) xs) tm in
    let base=0x5cc260+16*row in
    [put [base,`addr:num`;id,`id:num`] `read (memory :> bytes32(word addr)) s=word id`;
     put [base+8,`addr:num`;callback,`cb:num`] `read (memory :> bytes64(word addr)) s=word cb`;
     put [0x2f2358+id,`addr:num`;jump,`j:num`] `read (memory :> bytes8(word addr)) s=word j`;
     put [slot,`slot:num`] `read (memory :> bytes64(word_add method (word slot))) s=word 0`],
    put [slot,`slot:num`;callback,`cb:num`] `read (memory :> bytes64(word_add method (word slot))) s=word cb` in
  let initial,stored=unzip(map info sha384_registration_rows) in
  let before=list_mk_conj([`aligned_bytes_loaded s (word pc) sha384_selection_mc`;
    `read PC s=word pc`;`read X19 s=method`;`read X21 s=algorithm`;`read X24 s=word 0x5cc260`;
    `read (memory :> bytes64(word_add algorithm (word 24))) s=description`;
    `read (memory :> bytes32(word 0x5cc2f0)) s=word 0`;`read (memory :> bytes8(word 0x2f2358)) s=word 123`] @ flat initial) in
  let after=list_mk_conj([`read PC s=word(pc+524)`;`read (memory :> bytes64(word_add method (word 104))) s=description`;`read X8 s=word 5`;`read X9 s=word 0x5cc2f8`] @ stored) in
  let body=vsubst[mk_abs(s,before),`before:armstate->bool`;mk_abs(s,after),`after:armstate->bool`]
   `pc=0x3ebe94 /\ ALL (nonoverlapping (method,248))
        [(word pc,388);(word 0x5cc260,160);(word 0x2f2358,16)] ==>
       ensures arm before after
       (MAYCHANGE [PC;X8;X9;X10;X11;X12;X13;X21] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [memory :> bytes(word_add method (word 104),128)] ,, MAYCHANGE [events])` in
  let goal=list_mk_forall([`pc:num`;`method:int64`;`algorithm:int64`;`description:int64`],body) in
  let disjoint base off length =
    let t=vsubst[mk_small_numeral base,`base:num`;mk_small_numeral off,`off:num`;mk_small_numeral length,`n:num`]
        `nonoverlapping ((method:int64),248) (word_add (word base) (word off),n)` in
    SUBGOAL_THEN t (ASSUME_TAC o CONV_RULE WORD_REDUCE_CONV) THENL [NONOVERLAPPING_TAC;ALL_TAC] in
  let ranges=flat(map(fun(row,id,_,_,_,_)->
     [disjoint 0x5cc260 (16*row) 4;disjoint 0x5cc260 (16*row+8) 8;disjoint 0x2f2358 id 1]) sha384_registration_rows) @
     [disjoint 0x5cc260 144 4;disjoint 0x2f2358 0 1] in
  let step offset n=ARM_STEPS_TAC SHA384_SELECTION_EXEC ((offset+1)--(offset+7)) THEN
    RULE_ASSUM_TAC (fun th->if is_eq(concl th) && is_read_pc(lhand(concl th)) then
      CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[GSYM WORD_ADD;GSYM ADD_ASSOC] th) else th) THEN ARM_STEPS_TAC SHA384_SELECTION_EXEC ((offset+8)--(offset+n)) in
  let total,trace=List.fold_left
    (fun (offset,acc) (_,_,_,_,_,n)->offset+n,(step offset n)::acc)
    (8,[]) sha384_registration_rows in
  prove(goal, REPEAT GEN_TAC THEN DISCH_THEN(fun bounds->STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (CONJUNCT2 bounds)) THEN
    EVERY ranges THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC SHA384_SELECTION_EXEC (1--8) THEN
    RULE_ASSUM_TAC(fun th-> if is_eq(concl th) && lhand(concl th)=`read X10 s8` then
      CONV_RULE(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)(REWRITE_RULE[CONJUNCT1 bounds] th) else th) THEN EVERY(rev trace) THEN
    ARM_STEPS_TAC SHA384_SELECTION_EXEC ((total+1)--(total+7)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD;GSYM ADD_ASSOC] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;
