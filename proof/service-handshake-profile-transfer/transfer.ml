(* The parent term is the canonically printed kernel conclusion. Only its four
   state-independent parameters (geometry, protocol word, SHA and X25519) are
   schematic here. Its machine precondition, ARM step, result and frame are
   used without substitution. *)
let parameters = [
 `candidate_hash_pair_layout:int64->int64->int64->int64->int64->int64->bool`;
 `noise_handshake_public_hash:int256->int256->int256`;
 `noise_nk_protocol_name:int256`;`x25519_rfc7748_value:int256->int256->num`];;
if setify(frees parent_statement)<>setify parameters || type_vars_in_term parent_statement<>[]
then failwith "unexpected schematic parameters";;
Printf.printf "ZDR_PARENT_SCHEMA\n|- %s\nZDR_PARENT_END\n%!" (string_of_term parent_statement);;
let args,body = strip_forall parent_statement;;
let geometry,call = dest_imp body;;
let step,pre,post,frame = match snd(strip_comb call) with
 | [r;p;q;f] -> r,p,q,f | _ -> failwith "expected ensures";;
let state,entry = dest_abs pre;;
let size th = CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` th);;
let read256 = prove
 (`!s a. read (memory :> bytes256 a) (s:armstate) = word(read(memory :> bytes(a,32)) s)`,
  REWRITE_TAC[bytes256;READ_COMPONENT_COMPOSE;asword;through;read]);;
let normalization =
 REWRITE_CONV ([noise_writer_fixed_images;candidate_hmac_value_domain;
    candidate_hmac_domain;candidate_hmac_value_members;FORALL_PAIR_THM;MEM;
    SHA_STREAM_CODE_IMAGE;candidate_example_reads;read256;GSYM WORD_ADD_ASSOC;
    GSYM WORD_ADD;IMP_CLAUSES;FORALL_SIMP] @ map size image_definitions)
 THENC DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV);;
let normalized = rhs(concl(normalization entry));;

(* Enumerate every state-dependent observation in the actual precondition.
   Fail closed on any new source of state, nested predicate or memory lens. *)
let observations = find_terms (fun t ->
 let h,a=strip_comb t in is_const h && fst(dest_const h)="read" &&
 length a=2 && last a=state) normalized;;
let lens_of t = hd(snd(strip_comb t));;
let regs,memory_obs = partition (is_const o lens_of) observations;;
let decoded_read t =
 let h,cs=strip_comb(lens_of t) in
 if fst(dest_const h)<>":>" || hd cs <> `memory` then failwith ("memory component " ^ fst(dest_const h) ^ " " ^ string_of_term (hd cs));
 let b,arg=dest_comb(last cs) in
 if fst(dest_const b)<>"bytes" then failwith "unrecognized byte read" else dest_pair arg;;
let reads=setify(map decoded_read memory_obs);;
let without_reads = subst (map(fun t -> mk_var("seen",type_of t),t) observations) normalized;;
if vfree_in state without_reads then failwith "unaccounted entry-state observation";;
let fixed,dynamic=partition (fun (p,n) -> frees p=[] && frees n=[]) reads;;
let region_list xs=mk_list(map mk_pair xs,`:int64#num`);;
let apart r1 r2=list_mk_icomb "nonoverlapping" [mk_pair r1;mk_pair r2];;
let dyn_guard=list_mk_icomb "ALLPAIRS" [`nonoverlapping:(int64#num)->(int64#num)->bool`;
                                         region_list dynamic;region_list patch_ranges];;
let dyn_facts=CONJUNCTS(REWRITE_RULE[ALL;ALLPAIRS](ASSUME dyn_guard));;
let range_proof first second =
 let target=apart first second in
 if frees target=[] then prove(target,REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV)
 else find(fun th->aconv(concl th)target)dyn_facts;;
let unchanged = flat (allpairs (fun (r,n) (p,k) ->
 let ro=SPECL[r;n;p;k] candidate_example_other in
 [MP ro (range_proof (r,n) (p,k))]) reads patch_ranges);;
let reg_rule obs =
 let rd= lens_of obs in
 let write=`write(memory :> bytes(p:int64,n)) value (s:armstate)` in
 let lhs=list_mk_icomb "read"[rd;write] and rhs=list_mk_icomb "read"[rd;`s:armstate`] in
 GEN_ALL(prove(mk_eq(lhs,rhs),READ_OVER_WRITE_ORTHOGONAL_TAC));;
let values=mapi(fun i _->mk_var("patch"^string_of_int i,`:num`)) patch_ranges;;
let overlay=itlist2(fun (p,k) v s->vsubst[p,`p:int64`;k,`k:num`;v,`v:num`;s,`s:armstate`]
                       `write(memory :> bytes(p,k)) v s`) patch_ranges values state;;
let before=mk_comb(pre,state) and after=mk_comb(pre,overlay);;
let guarded_entry=prove(mk_imp(dyn_guard,mk_iff(after,before)),DISCH_TAC THEN
  CONV_TAC (LAND_CONV (BETA_CONV THENC normalization) THENC
            RAND_CONV (BETA_CONV THENC normalization)) THEN
  REWRITE_TAC(unchanged @ map reg_rule regs));;
let SERVICE_CONSTRUCTOR_OVERLAY_ENTRY = GEN_ALL guarded_entry;;
let entry_eq = MP guarded_entry (ASSUME dyn_guard);;

(* Apply the real parent at the *updated* incoming machine state. The frame
   compares the returning machine with that very state. *)
let run = MP (SPECL args (ASSUME parent_statement)) (ASSUME geometry);;
let at_overlay = SPEC overlay (REWRITE_RULE[ensures] run);;
let starts = EQ_MP(SYM entry_eq)(ASSUME before);;
let needed = fst(dest_imp(concl at_overlay));;
let start_match = TRANS (BETA_CONV(concl starts))
                        (SYM(DEPTH_CONV BETA_CONV needed));;
let result = MP at_overlay (EQ_MP start_match starts);;
let SERVICE_CONSTRUCTOR_OVERLAY_RETURN =
 GEN_ALL(DISCH parent_statement
    (GENL args (DISCH geometry (DISCH dyn_guard (GENL (state::values) (DISCH before result))))));;
(* Real differing value and range: if the binding points at the third
   diagnostic line, its 32-byte read changes (the remaining 28 bytes may be
   arbitrary). Both memories are constructed from any one incoming state. *)
let low4=prove
 (`!p s t. read(memory :> bytes(p,32)) (s:armstate) = read(memory :> bytes(p,32)) t
        ==> read(memory :> bytes(p,4)) s = read(memory :> bytes(p,4)) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:num. x MOD (2 EXP (8*4))`) THEN
  REWRITE_TAC[READ_BYTES_MOD;ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;
let SERVICE_CONSTRUCTOR_BINDING_ALIAS_CONTROL = prove
 (`!s. ~(read(memory :> bytes(word 0xbabd00,32))
                  (write(memory :> bytes(word 0xbabd00,4)) 213 (s:armstate)) =
          read(memory :> bytes(word 0xbabd00,32))
                  (write(memory :> bytes(word 0xbabd00,4)) 279 s))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP low4) THEN
  let at n=let th=SPECL[`word 0xbabd00:int64`;`4`;mk_small_numeral n]candidate_example_write_num in
   let s,p=dest_forall(concl th) in GEN s (MP (SPEC s th)
      (prove(fst(dest_imp p),CONV_TAC NUM_REDUCE_CONV))) in
  REWRITE_TAC[at 213;at 279] THEN CONV_TAC NUM_REDUCE_CONV);;
let show name th =
 if hyp th<>[] || frees(concl th)<>[] then failwith("open theorem "^name);
 Printf.printf "ZDR_THEOREM %s\n%s\nZDR_END_THEOREM %s\n%!" name (string_of_thm th) name;;
check_axioms();;
List.iter (fun (p,n)->Printf.printf "ZDR_FIXED %s | %s\n%!" (string_of_term p)(string_of_term n)) fixed;;
List.iter (fun (p,n)->Printf.printf "ZDR_RUNTIME %s | %s\n%!" (string_of_term p)(string_of_term n)) dynamic;;
List.iter (fun t->Printf.printf "ZDR_REGISTER %s\n%!" (string_of_term(lens_of t))) regs;;
show "SERVICE_CONSTRUCTOR_BINDING_ALIAS_CONTROL" SERVICE_CONSTRUCTOR_BINDING_ALIAS_CONTROL;;
show "SERVICE_CONSTRUCTOR_OVERLAY_ENTRY" SERVICE_CONSTRUCTOR_OVERLAY_ENTRY;;
show "SERVICE_CONSTRUCTOR_OVERLAY_RETURN" SERVICE_CONSTRUCTOR_OVERLAY_RETURN;;
print_endline "ZDR_TRANSFER_COMPLETE";;
