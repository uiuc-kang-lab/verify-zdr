(* Concrete layout for a 120-byte message. Finalization sees a 56-byte
   remainder and takes its two-block padding path. *)
let candidate_example_subst =
  let pair (name,n) = parse_term(Printf.sprintf "word 0x%x:int64" n),mk_var(name,`:int64`) in
  map pair ["ms",0x400000;"result",0x500000;"receiver",0x600000;"key",0x700000;
            "data",0x800000;"obj",0x900000;"len",120;"lr",0x100000;"fp",0x600;
            "x19",19;"x20",20];;

let candidate_example_geometry = prove
 (vsubst candidate_example_subst candidate_linked_layout,
  REWRITE_TAC[ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let candidate_example_reads = prove
 (`(!s a. read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)) /\
   (!s a. read (memory :> bytes128 a) s = word(read (memory :> bytes(a,16)) s))`,
  REWRITE_TAC[bytes64;bytes128;READ_COMPONENT_COMPOSE;asword;through;read]);;

let candidate_example_write_code = prove
 (`!a:int64. !k l s. LENGTH l = k /\ k <= 2 EXP 64
    ==> read (memory :> bytes(a,k))
             (write (memory :> bytes(a,k)) (num_of_bytelist l) s) =
        num_of_bytelist l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE;WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  ASM_SIMP_TAC[READ_WRITE_BYTES; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[EXP_MULT; ARITH_RULE `2 EXP 8 = 256`] THEN ASM_MESON_TAC[NUM_OF_BYTELIST_BOUND]);;

let candidate_example_write_num = prove
 (`!a:int64. !k n s. k <= 2 EXP 64 /\ n < 2 EXP (8*k)
    ==> read (memory :> bytes(a,k)) (write (memory :> bytes(a,k)) n s) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE;WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  ASM_SIMP_TAC[READ_WRITE_BYTES; DIMINDEX_64;MOD_LT]);;

let candidate_example_other = prove
 (`!a:int64. !k b n. nonoverlapping (a,k) (b,n) ==> !v s.
    read (memory :> bytes(a,k)) (write (memory :> bytes(b,n)) v s) = read (memory :> bytes(a,k)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN READ_OVER_WRITE_ORTHOGONAL_TAC);;

let CANDIDATE_HMAC_ENTRY_INHABITED =
  let th = INST candidate_example_subst (SPEC_ALL CANDIDATE_HMAC_LINKED_CALLS) in
  let s,p = dest_abs(el 1 (snd(strip_comb(snd(dest_imp(concl th)))))) in
  let lengths = map (fun mc -> CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` mc))
    [candidate_hmac_mc;clear_bytes_mc;candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;
     candidate_memcpy_mc;candidate_memset_mc;candidate_compress_mc] in
  let norm = REWRITE_CONV (C_ARGUMENTS::ADD_CLAUSES::lengths) THENC
             DEPTH_CONV WORD_NUM_RED_CONV in
  let dirt = `read (memory :> bytes128(word 0x400210)) s = word 1 /\
              read (memory :> bytes128(word 0x400250)) s = word 2 /\
              read (memory :> bytes128(word 0x400290)) s = word 3` in
  let p = mk_conj(p, dirt) in
  let pre = rhs(concl(norm p)) in
  let fields = conjuncts pre in
  (* Install disjoint code and scalar memory cells, then set the incoming
     registers. The final theorem checks the original entry predicate. *)
  let cells = ref [] and regs = ref [] in
  let add clause =
    if not(is_eq clause) then
      let a = el 1 (snd(strip_comb clause)) and mc = rand clause in
      let k = rhs(concl(REWRITE_CONV lengths (mk_icomb(`LENGTH:byte list->num`,mc)))) in
      cells := (a,k,mk_icomb(`num_of_bytelist`,mc)) :: !cells
    else
      let rd,v = dest_eq clause in let c = rand(rator rd) in
      if is_comb c then
        let cell = rand c in
        let a = rand cell and k = if rator cell = `bytes64:int64->((int64->byte),int64)component`
                                  then `8` else `16` in
        cells := (a,k,rand v) :: !cells
      else regs := (c,v) :: !regs in
  do_list add fields;
  let put (a,k,v) old = vsubst [a,`a:int64`;k,`k:num`;v,`v:num`;old,`old:armstate`]
    `write (memory :> bytes(a,k)) v old` in
  let memory_state = itlist put !cells `@old:armstate. T` in
  let example = itlist (fun (c,v) -> fun old -> list_mk_icomb "write" [c;v;old]) !regs memory_state in
  let separate (a,k,_) (b,n,_) = if aconv a b then [] else
    let rule = SPECL[a;k;b;n] candidate_example_other in
    [MP rule (prove(lhand(concl rule),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV))] in
  let other = flat(allpairs separate !cells !cells) in
  let same = map (fun (a,k,v) ->
    if is_comb v && rator v = `num_of_bytelist` then
      let rule = SPECL [a;k;rand v] candidate_example_write_code in
      GEN_ALL(MP(SPEC_ALL rule) (prove(lhand(concl(SPEC_ALL rule)),REWRITE_TAC lengths THEN CONV_TAC NUM_REDUCE_CONV)))
    else let rule = SPECL [a;k;v] candidate_example_write_num in
      GEN_ALL(MP(SPEC_ALL rule) (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl(SPEC_ALL rule))))))) !cells in
  prove(mk_exists(s,p), EXISTS_TAC example THEN CONV_TAC norm THEN
    REWRITE_TAC[aligned_bytes_loaded_word;bytes_loaded;READ_BYTELIST_EQ_BYTES;candidate_example_reads] THEN
    REWRITE_TAC lengths THEN
    REPEAT(CHANGED_TAC (REWRITE_TAC(same @ other) THEN CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV))) THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* Apply the fully discharged native theorem to the same layout and state. *)
let CANDIDATE_HMAC_120_BYTE_EXECUTION =
  let native = INST candidate_example_subst (SPEC_ALL CANDIDATE_SHA256_HMAC_NATIVE) in
  let run = REWRITE_RULE[ensures] (MP native candidate_example_geometry) in
  let s,guarded = dest_forall(concl run) in
  let old,entry = dest_exists(concl CANDIDATE_HMAC_ENTRY_INHABITED) in
  let outcome = snd(dest_imp guarded) in
  prove(mk_exists(s,mk_conj(vsubst[s,old]entry,outcome)),
    MP_TAC CANDIDATE_HMAC_ENTRY_INHABITED THEN
    DISCH_THEN(X_CHOOSE_THEN s STRIP_ASSUME_TAC) THEN EXISTS_TAC s THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; MATCH_MP_TAC (SPEC s run) THEN ASM_REWRITE_TAC[]]);;
