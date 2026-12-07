(* The failed RFC tag comparison takes the detached epilogue directly.
   The epilogue drops the 129-byte stream state and returns the ciphertext
   unchanged. Its original link and caller registers come from the prologue. *)
let CANDIDATE_SNOW_TRANSPORT_REJECT =
 let pc=`0xb446c0` in
 let auth=INST[pc,`pc:num`] (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_AUTHENTICATE) in
 let restore=SPECL [`sp:int64`;`obj:int64`;`word 1:int32`;`lr:int64`;`saved19:int64`;`saved20:int64`] CANDIDATE_SNOW_DECRYPT_RESTORE in
 let images=[AEAD_FINAL_CODE_IMAGE `aead_detached_decrypt_mc:byte list` AEAD_DETACHED_DECRYPT_EXEC;
             AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC] in
 let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE[WORD_ZX_1] in
 let restore=norm(REWRITE_RULE images restore) in
 let preserved=aead_auth_carry `[(word_add (obj:int64)(word 56),129)]` restore
      [`read(memory :> bytes(ct,clen))(s:armstate)=cipher`] [] [] [`ct:int64`,`clen:num`] [] [] in
 let loaded=[`word 0xb446c0:int64`,`964`,`num_of_bytelist aead_detached_decrypt_mc`;
             `word 0xb43d40:int64`,`264`,`num_of_bytelist aead_stream_drop_mc`] in
 let fields=map(fun (p,n,v)->vsubst[p,`p:int64`;n,`n:num`;v,`v:num`]
             `read(memory :> bytes(p,n))(s:armstate)=v`) loaded in
 let frame=`[(sp:int64,176);(word_sub sp (word 80),80);(sp,80);(sp,16);
    (word_add (obj:int64) (word 36),20);(word_add(word_sub sp (word 16))(word 12),1)]` in
 let ready=aead_auth_carry frame auth fields [] [] (map(fun (p,n,_)->p,n) loaded) [] [] in
 let guard,e=dest_imp(concl ready) in let op,a=strip_comb e in let s,q=dest_abs(el 2 a) in
 let decision,_=dest_cond(find_term is_cond q) in let reject=mk_neg decision in
 let assuming=mk_conj(guard,reject) in let g,no=CONJ_PAIR(ASSUME assuming) in
 let use=DISCH assuming (norm(REWRITE_RULE[no] (MP ready g))) in
 let mainalign=prove(`4 divides val(word 0xb446c0:int64) /\ 4 divides val(word 0xb43d40:int64)`,
                     CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[divides] THEN CONJ_TAC THENL
                      [EXISTS_TAC `2953648`;EXISTS_TAC `2953040`] THEN CONV_TAC NUM_REDUCE_CONV) in
 GEN_ALL(aead_auth_region_chain use (REWRITE_RULE(CONJUNCTS mainalign)preserved));;

(* Both status values now cross the detached epilogue and the enclosing
   public epilogue in one run. The ciphertext or decrypted output snapshot
   at the start of cleanup is preserved to the original public return. *)
let snow_transport_public_return return frame ok contents carry_output =
 let outer=`outer:int64` in
 let last=INST [`0xb41eac`,`pc:num`;outer,`sp:int64`;`word clen:int64`,`payload:int64`;
                `clen:num`,`n:num`;ok,`ok:bool`;contents,`before:num`] (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_RETURN) in
 let ptr off=mk_binop `word_add:int64->int64->int64` outer (mk_comb(`word:num->int64`,off)) in
 let saved=(ptr `520`,`8`,`val(lr:int64)`)::
     map(fun (_,v,off)->ptr off,`8`,mk_comb(`val:int64->num`,v)) snow_open_saved in
 let areas=(if carry_output then [`dst:int64`,`clen:num`,contents] else []) @
    ((`word 0xb41eac:int64`,`1156`,`num_of_bytelist aead_noise_decrypt_mc`)::saved) in
 let props=map(fun (p,n,v)->vsubst[p,`p:int64`;n,`n:num`;v,`v:num`]
             `read(memory :> bytes(p,n))(s:armstate)=v`) areas in
 let left=aead_auth_carry frame return props [] []
                 (map(fun (p,n,_)->p,n) areas) [] [] in
 let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE[SNOW_OPEN_BYTES64;VAL_EQ;
       WORD_RULE `word_add (word_sub (x:int64)(word 176))(word 176)=x`;
       prove(`word_zx (if ok then word 0:int32 else word 1):int64 = (if ok then word 0 else word 1)`,
             COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0;WORD_ZX_1])] in
 let image=AEAD_FINAL_CODE_IMAGE `aead_noise_decrypt_mc:byte list` AEAD_NOISE_DECRYPT_EXEC in
 let aligned=prove(`4 divides val(word 0xb41eac:int64)`,CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
                   REWRITE_TAC[divides] THEN EXISTS_TAC `2951083` THEN CONV_TAC NUM_REDUCE_CONV) in
 GEN_ALL(aead_auth_region_chain (norm left) (norm(REWRITE_RULE[image;aligned]last)));;


let CANDIDATE_SNOW_TRANSPORT_COMPLETE_RETURN =
 let finish=SPECL [`word_sub (outer:int64)(word 176)`;`word_add (outer:int64) (word 132)`;
       `if ok then word 0:int32 else word 1`;`word 0xb421c0:int64`;`result:int64`;`word clen:int64`]
       CANDIDATE_SNOW_DECRYPT_RESTORE in
 snow_transport_public_return finish `[(word_add (word_add (outer:int64)(word 132))(word 56),129)]`
                 `ok:bool` `before:num` true;;

(* A failed tag from the detached entry needs no payload callback. With real
   nested stack offsets it returns Snow's public error to its original caller. *)
let CANDIDATE_SNOW_TRANSPORT_REJECT_PUBLIC_RETURN =
 let sp=`word_sub (outer:int64)(word 176)` and obj=`word_add (outer:int64)(word 132)` in
 let substitutions=[sp,`sp:int64`;obj,`obj:int64`;`dst:int64`,`ct:int64`;
                    `word 0xb421c0:int64`,`lr:int64`;`result:int64`,`saved19:int64`;`word clen:int64`,`saved20:int64`] in
 let reject=INST substitutions (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_REJECT) in
 let frame=vsubst substitutions `[(sp:int64,176);(word_sub sp (word 80),80);(sp,80);(sp,16);
    (word_add (obj:int64)(word 36),20);(word_add(word_sub sp (word 16))(word 12),1);(word_add obj (word 56),129)]` in
 snow_transport_public_return reject frame `F` `cipher:num` false;;
