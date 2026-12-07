(* Both numerical outcomes use the shared path that wipes the temporary
   shared secret and transcript before restoring the caller's register file. *)
let noise_reader_public_return_contract th =
  let native=INST [`originalX30:int64`,`lr:int64`] (SPEC_ALL th) in
  let guard,ens=dest_imp(concl native) in let h,a=strip_comb ens in
  let add pred facts=let s,b=dest_abs pred in mk_abs(s,mk_conj(b,vsubst[s,`s:armstate`] facts)) in
  mk_imp(guard,list_mk_comb(h,[hd a;add (el 1 a) noise_reader_public_slots;add (el 2 a) noise_reader_public_regs;el 3 a]));;

let CANDIDATE_NOISE_READER_SHARED_DROP_ABI =
  GEN_ALL(prove(noise_reader_public_return_contract CANDIDATE_NOISE_READER_SHARED_DROP_RETURN,
    REPEAT STRIP_TAC THEN ARM_SIM_TAC NOISE_READER_SHARED_DROP_EXEC (1--72) THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC (READ_MEMORY_SPLIT_CONV 5)) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV));;

let noise_reader_public_exit accepted =
  let pc=`0xb06660` in
  let first=if accepted then SPEC_ALL(SPEC pc CANDIDATE_NOISE_READER_AUTH_COMMIT)
    else INST [`F`,`ok:bool`] (SPEC_ALL CANDIDATE_NOISE_READER_AUTH_RETIRE) in
  let key=SPEC_ALL(SPEC pc (if accepted then CANDIDATE_NOISE_READER_ACCEPT_DROP_KEY else CANDIDATE_NOISE_READER_REJECT_DROP_KEY)) in
  let ret=INST [pc,`pc:num`] (SPEC_ALL CANDIDATE_NOISE_READER_SHARED_DROP_ABI) in
  let original=if accepted then CANDIDATE_NOISE_READER_AUTH_ACCEPT_RETURN else CANDIDATE_NOISE_READER_AUTH_REJECT_RETURN in
  noise_reader_exit_compose (noise_reader_public_return_contract original) [first;key;ret];;

let CANDIDATE_NOISE_READER_AUTH_ACCEPT_ABI = noise_reader_public_exit true;;
let CANDIDATE_NOISE_READER_AUTH_REJECT_ABI = noise_reader_public_exit false;;
