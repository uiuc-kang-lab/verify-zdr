(* The scalar implementation terminates each sixteen-round group by testing
   the prefetched constant. A zero word follows the 80 linked constants. *)
let sha512_scalar_cut name offset length =
  let _,mc,exec = mk_sublist_of_mc name client_sha512_scalar_mc
    (mk_small_numeral offset,mk_small_numeral length) scalar_dispatch_size in
  mc,exec,ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_scalar_mc mc offset;;
let scalar_loop_mc,SCALAR_LOOP_EXEC,SCALAR_LOOP_LOADED =
  sha512_scalar_cut "client_sha512_scalar_loop" 3516 4;;
let CLIENT_SHA512_SCALAR_LOOP = prove
 (`!pc k. ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_loop /\
         read PC s = word pc /\ read X19 s = k)
    (\s. read PC s = if k = word 0 then word(pc+4) else word_sub (word pc) (word 1984))
    (MAYCHANGE [PC] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC SCALAR_LOOP_EXEC [1] THEN
  REWRITE_TAC[VAL_EQ_0] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub x y = word_add x (word_neg y):int64`] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let SHA512_SCALAR_LOOP_CONSTANTS = prove
 (`~(sha512_fips_k 32 = word 0) /\ ~(sha512_fips_k 48 = word 0) /\
   ~(sha512_fips_k 64 = word 0)`,
  REWRITE_TAC[sha512_fips_k] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC WORD_REDUCE_CONV);;

let sha512_scalar_memory = new_definition
 `sha512_scalar_memory ctx ((a,b,c,d),(e,f,g,h)) s <=>
   read (memory :> bytes64 ctx) s = a /\ read (memory :> bytes64(word_add ctx (word 8))) s = b /\
   read (memory :> bytes64(word_add ctx (word 16))) s = c /\ read (memory :> bytes64(word_add ctx (word 24))) s = d /\
   read (memory :> bytes64(word_add ctx (word 32))) s = e /\ read (memory :> bytes64(word_add ctx (word 40))) s = f /\
   read (memory :> bytes64(word_add ctx (word 48))) s = g /\ read (memory :> bytes64(word_add ctx (word 56))) s = h`;;
let SHA512_SCALAR_MEMORY = prove
 (`!ctx initial s. sha512_state_at ctx initial s <=> sha512_scalar_memory ctx initial s`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_state_at;sha512_scalar_memory;
              el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);SHA512_PAIR_VIEWS;
              WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CONJ_ASSOC]);;
let scalar_feed_mc,SCALAR_FEED_EXEC,SCALAR_FEED_LOADED =
  sha512_scalar_cut "client_sha512_scalar_feed" 3520 120;;
let sha512_scalar_feed_tac =
  REWRITE_TAC[FORALL_PAIR_THM;SHA512_SCALAR_MEMORY;sha512_scalar_memory;sha512_scalar_state;sha512_feed_forward;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SCALAR_FEED_EXEC (1--30) THEN
  REWRITE_TAC[WORD_ADD_SYM];;

let CLIENT_SHA512_SCALAR_FEED_RETURN = prove
 (`!pc ctx sp src lr initial work.
    aligned 16 sp /\ nonoverlapping (ctx,64) (word pc,120) /\ nonoverlapping (ctx,64) (sp,160)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_feed /\ read PC s=word pc /\
         read X29 s=word_add sp (word 32) /\ read SP s=sp /\
         read (memory :> bytes64(word_add sp (word 40))) s=lr /\
         read (memory :> bytes64(word_add sp (word 128))) s=ctx /\
         read (memory :> bytes64(word_add sp (word 136))) s=word_add src (word 112) /\
         read (memory :> bytes64(word_add sp (word 144))) s=src /\
         sha512_state_at ctx initial s /\ sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 work s)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 160) /\
         sha512_state_at ctx (sha512_feed_forward initial work) s)
    (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X19;X20;X21;X22;X23;X24;
                X25;X26;X27;X28;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  sha512_scalar_feed_tac);;
