(* The linked 396-byte symbol is defined in snow_public_open.ml.  The copy loop
   stores the preceding eight words while loading its next eight words. *)
let MUSL_COPY_EXEC=ARM_MK_EXEC_RULE snow_public_memcpy_mc;;
let MUSL_COPY_IMAGE = AEAD_FINAL_CODE_IMAGE `snow_public_memcpy_mc:byte list` MUSL_COPY_EXEC;;
let musl_offset base j=if j=0 then base else mk_binop `word_add:int64->int64->int64` base (mk_comb(`word:num->int64`,mk_small_numeral j));;
let musl_read_word p s = list_mk_icomb "read" [mk_binop `(:>):(armstate,int64->byte)component ->
      ((int64->byte),int64)component -> (armstate,int64)component` `memory` (mk_comb(`bytes64:int64->((int64->byte),int64)component`,p));s];;
let musl_eight base vars = list_mk_conj(map2(fun i v->mk_eq(musl_read_word (musl_offset base (8*i)) `s:armstate`,v))(0--7) vars);;
let musl_regs regs vars = list_mk_conj(map2(fun r v->mk_eq(list_mk_icomb "read" [r;`s:armstate`],v))regs vars);;
let musl_vals stem=map(fun i->mk_var(stem^string_of_int i,`:int64`)) (0--7);;
let musl_pending=[`X6`;`X7`;`X8`;`X9`;`X10`;`X11`;`X12`;`X13`];;
let musl_last=[`X14`;`X15`;`X6`;`X7`;`X8`;`X9`;`X10`;`X11`];;
let musl_phase mid =
 let s=`s:armstate` and a=musl_vals "a" and b=musl_vals "b" in
 let f=if mid then 304 else 344 and last=if mid then 336 else 376 in
 let result=if mid then `read X1 s=word_add src1 (word 48) /\ read X3 s=word_add dst1 (word 48)` else `T` in
 let pointers=if mid then `read X1 s=word_sub src1 (word 16)` else `read X4 s=word_add src1 (word 64)` in
 let abstract t=mk_abs(s,t) in
 let sub=[mk_small_numeral f,`f:num`;mk_small_numeral last,`last:num`;abstract pointers,`ptrs:armstate->bool`;
      abstract result,`result:armstate->bool`;abstract(musl_regs musl_pending a),`pending:armstate->bool`;
      abstract(musl_eight `src1:int64` b),`source:armstate->bool`;
      abstract(musl_eight `dst1:int64` a),`output:armstate->bool`;
      abstract(musl_regs (if mid then musl_pending else musl_last) b),`next:armstate->bool`] in
 let goal=vsubst sub
 `nonoverlapping (dst1,64) (word pc,396) /\ nonoverlapping (dst1,64) (src1,64)
   ==> ensures arm (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=word(pc+f) /\
                         read X3 s=word_sub dst1 (word 16) /\ ptrs s /\ pending s /\ source s)
       (\s. read PC s=word(pc+last) /\ result s /\ output s /\ next s)
       (MAYCHANGE[PC;X1;X3;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15] ,, MAYCHANGE[events] ,, MAYCHANGE[memory :> bytes(dst1,64)])` in
 let normalize=[WORD_RULE `word_add (word_sub p (word 16)) (word 16):int64=p`] @
   map(fun j->WORD_RULE(mk_eq(mk_binop `word_add:int64->int64->int64` `word_sub p (word 16):int64`
     (mk_comb(`word:num->int64`,mk_small_numeral(16+j))),musl_offset `p:int64` j))) (map(fun n->8*n)(0--7)) in
 GEN_ALL(prove(goal,BETA_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   MAP_EVERY(fun n->let name="s"^string_of_int n in
     ARM_VERBOSE_STEP_TAC MUSL_COPY_EXEC name THEN RULE_ASSUM_TAC(REWRITE_RULE normalize) THEN
     (fun (asl,w)->let saved=map snd asl in
        let newread th=let l,r=dest_eq(concl th) in
          if aconv(rand l)(mk_var(name,`:armstate`)) && can(find_term(fun t->is_const t && fst(dest_const t)="memory")) r
          then CONV_RULE(RAND_CONV(REWRITE_CONV saved))th else failwith "unchanged" in
        MAP_EVERY ASSUME_TAC(mapfilter newread saved)(asl,w)) THEN DISCARD_OLDSTATE_TAC name)
       (1--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC normalize));;
let MUSL_COPY_BODY64=musl_phase true;;
let MUSL_COPY_TAIL64=musl_phase false;;
