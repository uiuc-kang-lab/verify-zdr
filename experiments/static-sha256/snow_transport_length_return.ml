(* Compose the caller phases without decomposing the quantified output
   predicate of the second phase. Only its input needs to follow. *)
let snow_open_chain left right =
 let ga,ea=dest_imp(concl left) and gb,eb=dest_imp(concl right) in
 let h,a=strip_comb ea and _,b=strip_comb eb in let guard=mk_conj(ga,gb) in
 let x,y=CONJ_PAIR(ASSUME guard) in
 let next=TAC_PROOF(([],list_mk_comb(h,[hd b;el 2 a;el 2 b;el 3 b])),
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC(MP right y)]) in
 DISCH guard(MATCH_MP ENSURES_TRANS(CONJ(MP left x)next));;

(* Forget the numerical snapshot that the public epilogues preserve. This
   lets a caller carry a block-indexed plaintext on those same ARM states. *)
let snow_open_forget_snapshot th =
 let guard,e=dest_imp(concl th) in let h,args=strip_comb e in
 let s=`s:armstate` and before=`before:num` in
 let observation=`read(memory :> bytes(dst,clen))(s:armstate)=before` in
 let drop p=let x,b=dest_abs p in mk_abs(x,rand(concl(REWRITE_CONV[] (subst[`T`,vsubst[x,s]observation]b)))) in
 let pure=ASSUME guard in let run=MP th pure in
 let pre=el 1 args and post=el 2 args in let goals p q=list_mk_comb(h,[hd args;p;q;el 3 args]) in
 let weak=TAC_PROOF((["run",run],goals pre (drop post)),
   MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
    [BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];FIRST_ASSUM ACCEPT_TAC]) in
 let chosen=lhs(vsubst[`x:armstate`,s]observation) in
 DISCH guard(TAC_PROOF(([],goals (drop pre) (drop post)),REWRITE_TAC[ensures] THEN
   X_GEN_TAC `x:armstate` THEN DISCH_TAC THEN MATCH_MP_TAC(SPEC `x:armstate` (REWRITE_RULE[ensures](INST[chosen,before]weak))) THEN
   BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN ASM_REWRITE_TAC[]));;

(* Both EPILOGUES write the stream object, the public scratch or the result.
   Frame all output blocks and the final partial bytes through those writes. *)
let snow_open_carry_ranges th writes rows text =
 let frame=chacha20_run_frame th in
 let each=SPEC_ALL(chacha20_bulk_stable_words frame [SOME_FLAGS] writes) in
 let output=`chacha20_stream_prefix_blocks dst q rows` in
 let pred s=mk_comb(output,s) in let s=`s:armstate` and t=`t:armstate` in
 let goal=list_mk_forall([s;t],mk_imp(mk_conj(pred s,list_mk_comb(frame,[s;t])),pred t)) in
 let geom=dalek_region_layout writes `[(dst:int64,64*q)]` in
 let stable=GEN_ALL(prove(mk_imp(geom,goal),REWRITE_TAC[chacha20_stream_prefix_blocks;ALL;ALLPAIRS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(INST[`chacha20_bulk_address dst j`,`base:int64`]each) THEN ANTS_TAC THENL
     [REWRITE_TAC[ALL;ALLPAIRS;chacha20_bulk_address] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]])) in
 let run=chacha20_apply_stable th stable in
 let tail=chacha20_stream_bytes_stable run [SOME_FLAGS] writes `out:int64` `r:num` in
 let result=chacha20_apply_stable run tail in
 REWRITE_RULE[chacha20_stream_prefix_blocks] (INST
   [rows,mk_var("rows",type_of rows);`chacha20_bulk_address dst q`,`out:int64`;
    text,`text:num->byte`]
   (SPEC_ALL result));;

let CANDIDATE_SNOW_TRANSPORT_STREAM_PUBLIC =
 let sp=`word_sub (outer:int64)(word 176)` and obj=`word_add (outer:int64)(word 132)` in
 let streamsp=mk_binop `word_sub:int64->int64->int64` sp `word 96:int64`
 and core=mk_binop `word_add:int64->int64->int64` obj `word 56:int64` in
 let n=`64*q+r` in
 let endrun=snow_open_forget_snapshot(snow_transport_call_normalize(REWRITE_RULE snow_open_cleanup_images
        (INST[`T`,`ok:bool`] (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_COMPLETE_RETURN)))) in
 let endrun=INST[n,`clen:num`]endrun in
 let last=snow_transport_call_normalize(snow_open_carry_ranges endrun
      (vsubst[core,`core:int64`] `[(core:int64,129);(outer:int64,132);(result:int64,16)]`)
      `\j. chacha20_xor (msg j) (chacha20_block (chacha20_advance j v))`
      `\j. word_xor (plain j) (chacha20_stream_block_byte (chacha20_block(chacha20_advance q v)) j)`) in
 let fields=filter(fun t->snow_open_byte_field t<>None)(aead_auth_region_all_fields last) in
 let areas=map(fun t->match snow_open_byte_field t with Some a->a|None->failwith "byte field expected") fields in
 let sub=[streamsp,`sp:int64`;core,`core:int64`;obj,`saved19:int64`;`word 0:int64`,`saved22:int64`;
          `word 0xb44a18:int64`,`lr:int64`] in
 let writes=vsubst sub `[(sp:int64,96);(word_sub sp (word 176),176);(word_sub sp (word 16),16);
    (word_add (core:int64)(word 48),4);(word_add core (word 64),64);(word_add core (word 128),1);
    (dst:int64,64*q);(chacha20_bulk_address dst q,r:num)]` in
 let stream=INST sub(SPEC_ALL CANDIDATE_SNOW_STREAM_PARTS) in
 (* The frame solver treats the computed byte pointer as one address. Restore
    its definition before composing the execution judgments. *)
 let p=`chacha20_bulk_address dst q` and x=`out:int64` in
 let local=ASSUME(mk_eq(p,x)) in
 let brief=aead_auth_carry (subst[x,p]writes) (REWRITE_RULE[local]stream) fields [] [] areas [] [] in
 let left=snow_transport_call_normalize(PROVE_HYP(REFL p)(INST[p,x]brief)) in
 let valid=map(fun n->prove(mk_comb(`(divides) 4`,mk_comb(`val:int64->num`,mk_comb(`word:num->int64`,mk_small_numeral n))),
       CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC DIVIDES_CONV)) [0xb446c0;0xb43d40] in
 GEN_ALL(snow_open_chain left (REWRITE_RULE valid last));;
