(* Load after hmac_entry.ml with the native-wipe ARM proof base in scope.
   This development witness checks satisfiability of the HMAC caller contract.
   The hash callee executes only RET (0xd65f03c0) and computes no digest.
   WITNESS_HMAC_INSTANCE applies the entry theorem to concrete, disjoint
   addresses. WITNESS_HMAC_NONEMPTY exhibits an initial state satisfying its
   complete precondition, including the four loaded code images. *)

(* A single AArch64 RET at the hash entry witnesses the abstract call contract.
   This code image is deliberately synthetic. *)
let witness_ret_mc = define_word_list "witness_ret_mc"
  `[word 0xc0; word 0x03; word 0x5f; word 0xd6]:byte list`;;
let WITNESS_RET_EXEC = ARM_MK_EXEC_RULE witness_ret_mc;;

let witness_abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS];;

let WITNESS_RET_CALL = prove
 (`!pc sp receiver left right n dst ret hs ns hd nd.
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) witness_ret_mc /\ read PC s = word pc /\
           read SP s = sp /\ read X30 s = ret /\ read X8 s = dst /\
           C_ARGUMENTS [receiver;left;word 64;right;n] s)
      (\s. aligned_bytes_loaded s (word pc) witness_ret_mc /\ read PC s = ret)
      (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(dst,32); memory :> bytes(hs,ns); memory :> bytes(hd,nd)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC (C_ARGUMENTS::witness_abi) THEN
  ARM_SIM_TAC WITNESS_RET_EXEC [1]);;

let WITNESS_RET_STABLE = prove
 (`!addr sp. nonoverlapping (addr,4) (sp,192)
    ==> !s s'. aligned_bytes_loaded s addr witness_ret_mc /\
       (MAYCHANGE [SP; X19; X20; X29; X30] ,,
        MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,192)]) s s'
       ==> aligned_bytes_loaded s' addr witness_ret_mc`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC(witness_abi @ [MAYCHANGE;SEQ_ID]) THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  NONSELFMODIFYING_STATE_UPDATE_TAC (MATCH_MP aligned_bytes_loaded_update (fst WITNESS_RET_EXEC)) THEN
  ASM_REWRITE_TAC[]);;

let WITNESS_RET_INSTALL = prove
 (`!addr s. 4 divides addr ==> aligned_bytes_loaded
        (write (memory :> bytes(word addr,4)) 0xd65f03c0 s)
        (word addr) witness_ret_mc`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[aligned_bytes_loaded_word; bytes_loaded; READ_BYTELIST_EQ_BYTES;
                  witness_ret_mc; LENGTH; num_of_bytelist] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  SIMP_TAC[READ_WRITE_BYTES; DIMINDEX_64; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let WITNESS_RET_DOMAIN =
  let installed = SPEC_ALL (SPEC hmac_hash_offset WITNESS_RET_INSTALL) in
  let aligned = EQT_ELIM (DIVIDES_CONV (lhand (concl installed))) in
  GEN_ALL (MP installed aligned);;

(* Fully instantiate the HMAC theorem's addresses and domain. Both hash calls
   execute the RET above, while the caller and its two wipe helpers use the
   checked bytes. Regions have nonzero lengths and pairwise separated bases. *)
let WITNESS_HMAC_INSTANCE =
  let addr = hmac_hash_offset in
  let domain = vsubst [addr,`hashpc:num`]
      `\s:armstate. aligned_bytes_loaded s (word hashpc) witness_ret_mc` in
  let instantiate = BETA_RULE (SPECL
     [`0`; `word 0x100000:int64`; `word 0x200000:int64`; `word 0x300000:int64`;
      `word 0x400000:int64`; `word 0x500000:int64`; `word 8:int64`;
      `word 0x100100:int64`; `word 0x800000:int64`; `word 19:int64`; `word 20:int64`;
      `word 0x600000:int64`; `4096`; `word 0x700000:int64`; `256`; domain]
      HMAC_SUBROUTINE_PADS_ZERO) in
  let geometry,rest = dest_conj(lhand(concl instantiate)) in
  let stable,hash = dest_conj rest in
  let numeric =
    REWRITE_TAC[ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] in
  let geometry_thm = prove(geometry,numeric) in
  let stable_thm = prove(stable,MATCH_MP_TAC WITNESS_RET_STABLE THEN numeric) in
  let hash_thm = prove(hash,REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[ADD_CLAUSES] THEN MATCH_ACCEPT_TAC WITNESS_RET_CALL) in
  MP instantiate (CONJ geometry_thm (CONJ stable_thm hash_thm));;

(* An initial machine state exists with all real caller/wipe instructions, all
   entry registers and the synthetic hash code loaded at once. *)
let WITNESS_WRITE_CODE = prove
 (`!a:int64. !k l s. LENGTH l = k /\ k <= 2 EXP 64
    ==> read (memory :> bytes(a,k))
             (write (memory :> bytes(a,k)) (num_of_bytelist l) s) =
        num_of_bytelist l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  ASM_SIMP_TAC[READ_WRITE_BYTES; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[EXP_MULT; ARITH_RULE `2 EXP 8 = 256`] THEN
  ASM_MESON_TAC[NUM_OF_BYTELIST_BOUND]);;

let WITNESS_READ_OTHER_CODE = prove
 (`!a:int64. !k b n. nonoverlapping (a,k) (b,n) ==> !v s.
    read (memory :> bytes(a,k)) (write (memory :> bytes(b,n)) v s) =
    read (memory :> bytes(a,k)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN READ_OVER_WRITE_ORTHOGONAL_TAC);;

let WITNESS_HMAC_NONEMPTY =
  let s,p = dest_abs (el 1 (snd (strip_comb(concl WITNESS_HMAC_INSTANCE)))) in
  let pre = rhs (concl (REWRITE_CONV[C_ARGUMENTS;ADD_CLAUSES] p)) in
  let lengths = map fst [WITNESS_RET_EXEC;HMAC_EXEC;CLEAR_BYTES_EXEC;NOISE_WIPE_EXEC] in
  let region clause =
    let _,args = strip_comb clause in
    let a = el 1 args and l = el 2 args in
    let k = rhs (concl (REWRITE_CONV lengths (mk_icomb(`LENGTH:byte list->num`,l)))) in
    a,k,l in
  let regions = map region (filter (fun t -> not(is_eq t)) (conjuncts pre)) in
  let preserve (a,k,_) (b,n,_) =
    if aconv a b then [] else
    let rule = SPECL [a;k;b;n] WITNESS_READ_OTHER_CODE in
    let separated = prove(lhand(concl rule), REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV) in
    [MP rule separated] in
  let others = flat (allpairs preserve regions regions) in
  let put clause old =
    if is_eq clause then
      let r,v = dest_eq clause in let c = rand(rator r) in
      list_mk_icomb "write" [c;v;old]
    else
      let a,k,l = region clause in
      vsubst [a,`addr:int64`; k,`k:num`; l,`code:byte list`; old,`old:armstate`]
        `write (memory :> bytes(addr,k)) (num_of_bytelist code) old` in
  let installed = itlist put (conjuncts pre) `@old:armstate. T` in
  prove(mk_exists(s,p),
    EXISTS_TAC installed THEN REWRITE_TAC[C_ARGUMENTS;ADD_CLAUSES;aligned_bytes_loaded_word;
      bytes_loaded;READ_BYTELIST_EQ_BYTES] THEN REWRITE_TAC lengths THEN
    REPEAT (CHANGED_TAC (REWRITE_TAC others THEN
      CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV))) THEN
    CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN
    ASM_SIMP_TAC(WITNESS_WRITE_CODE::ARITH::lengths));;
