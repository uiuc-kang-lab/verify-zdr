(* The linked adapter copies the result method's 32 output bytes, wipes
   its local copy, then restores the saved registers. The first architectural
   load reads the digest. Every later load reads a saved-register pair. *)
let CANDIDATE_HASH_VALUE_HALVES = prove
 (`!p s. read (memory :> bytes(p,32)) (s:armstate) =
      val(word_join (read (memory :> bytes128(word_add p (word 16))) s)
                    (read (memory :> bytes128 p) s):int256)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT);
              BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_HASH_RETURN_VALUE_LOADS = prove
 (`!pc sp out digest e fp lr x24 x23 x22 x21 x20 x19.
     aligned 16 sp /\ nonoverlapping (sp,96) (word pc,272) /\
     nonoverlapping (out,32) (word pc,272) /\ nonoverlapping (out,32) (sp,96)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hash_mc /\
          read PC s = word(pc + 112) /\
          read SP s = sp /\
          read X24 s = out /\
          read (memory :> bytes(sp,32)) s = digest /\
          candidate_cleanup_loads (read events s) = e /\
          read (memory :> bytes64(word_add sp (word 32))) s = fp /\
          read (memory :> bytes64(word_add sp (word 40))) s = lr /\
          read (memory :> bytes64(word_add sp (word 48))) s = x24 /\
          read (memory :> bytes64(word_add sp (word 56))) s = x23 /\
          read (memory :> bytes64(word_add sp (word 64))) s = x22 /\
          read (memory :> bytes64(word_add sp (word 72))) s = x21 /\
          read (memory :> bytes64(word_add sp (word 80))) s = x20 /\
          read (memory :> bytes64(word_add sp (word 88))) s = x19)
       (\s. read PC s = lr /\
          read SP s = word_add sp (word 96) /\
          read X29 s = fp /\
          read X30 s = lr /\
          read X24 s = x24 /\
          read X23 s = x23 /\
          read X22 s = x22 /\
          read X21 s = x21 /\
          read X20 s = x20 /\
          read X19 s = x19 /\
          read (memory :> bytes(out,32)) s = digest /\
          read (memory :> bytes(sp,32)) s = 0 /\
          candidate_cleanup_loads (read events s) =
            CONS (EventLoad (word_add sp (word 32),16))
              (CONS (EventLoad (word_add sp (word 48),16))
                (CONS (EventLoad (word_add sp (word 64),16))
                  (CONS (EventLoad (word_add sp (word 80),16))
                    (CONS (EventLoad (sp,32)) e)))))
       (MAYCHANGE [PC; SP; X19; X20; X21; X22; X23; X24; X29; X30] ,,
        MAYCHANGE [Q0; Q1] ,, MAYCHANGE [memory :> bytes(sp,32); memory :> bytes(out,32)] ,,
        MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[CANDIDATE_HASH_VALUE_HALVES] THEN
  GHOST_INTRO_TAC `old:uarch_event list` `read events:armstate->uarch_event list` THEN
  GHOST_INTRO_TAC `lo:int128` `read (memory :> bytes128 sp):armstate->int128` THEN
  GHOST_INTRO_TAC `hi:int128` `read (memory :> bytes128(word_add sp (word 16))):armstate->int128` THEN
  ARM_SIM_TAC CANDIDATE_HASH_EXEC (1--40) THEN
  ASM_REWRITE_TAC[CANDIDATE_CLEANUP_LOADS_CLAUSES] THEN
  REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* Hide the initial load history when composing with a value-only callee. *)
let CANDIDATE_HASH_RETURN_VALUE =
  let th = SPEC_ALL CANDIDATE_HASH_RETURN_VALUE_LOADS in
  let guard,g = dest_imp(concl th) in
  let op,args = strip_comb g in
  let erase p = let s,b = dest_abs p in mk_abs(s,list_mk_conj
    (filter (fun t -> not (vfree_in `e:uarch_event list` t)) (conjuncts b))) in
  match args with
  | [step;pre;post;frame] ->
    GEN_ALL(prove(mk_imp(guard,list_mk_comb(op,[step;erase pre;erase post;frame])),
      DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN
      STRIP_TAC THEN MP_TAC(INST [`candidate_cleanup_loads (read events s0)`,`e:uarch_event list`] th) THEN
      ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
      SIMP_TAC[]))
  | _ -> failwith "expected adapter ensures";;
