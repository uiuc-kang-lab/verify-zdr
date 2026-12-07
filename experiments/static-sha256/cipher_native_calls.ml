(* Linked indirect calls at the static Noise handshake's cipher sites. *)
let NATIVE_CIPHER_SET_IMAGE = AEAD_FINAL_CODE_IMAGE `cipher_set_mc:byte list` CIPHER_SET_EXEC;;

let cipher_native_entry writer =
  let pc = `pc:num` in
  let mc,off,target,old = if writer then
    cipher_write_handshake_mc,488,`0xb42330`,CANDIDATE_NOISE_WRITER_CIPHER_CALL
   else cipher_read_handshake_mc,800,`0xb41eac`,CANDIDATE_NOISE_READER_CIPHER_CALL in
  let name = if writer then "native_cipher_writer_call_mc" else "native_cipher_reader_call_mc" in
  let exec = cipher_caller_exec mc name off 44 in
  let _,body = strip_forall(concl old) in
  let h,args=strip_comb body in let s,q=dest_abs(el 2 args) in
  let pcval=mk_comb(`word:num->int64`,target) in
  let remainder=tl(conjuncts q) in
  let endpc=mk_eq(mk_icomb(`read PC`,s),pcval)
  and lr=mk_eq(mk_icomb(`read X30`,s),list_mk_comb(`word:num->int64`,
    [list_mk_comb(`(+):num->num->num`,[pc;mk_small_numeral(off+44)])])) in
  let result=list_mk_comb(h,[hd args;el 1 args;mk_abs(s,list_mk_conj(endpc::lr::remainder));el 3 args]) in
  GEN_ALL(prove(result,
    REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC exec (1--11) THEN CONV_TAC WORD_RULE));;

let CANDIDATE_NOISE_WRITER_CIPHER_ENTRY = cipher_native_entry true;;
let CANDIDATE_NOISE_READER_CIPHER_ENTRY = cipher_native_entry false;;

(* Each retirement site computes the address of the zero key, invokes Snow's
   real setter and returns to the next instruction with the receiver cleared. *)
let cipher_native_retirement writer =
  let pc,off,mc,reg,objreg,name = if writer then
    0xb06eb8,540,cipher_write_handshake_mc,`X25`,`X22`,"writer"
   else 0xb06660,844,cipher_read_handshake_mc,`X28`,`X23`,"reader" in
  let exec=cipher_caller_exec mc ("native_cipher_"^name^"_retirement_mc") off 16 in
  let form=vsubst [mk_small_numeral pc,`imagepc:num`;
    mk_small_numeral (if writer then 1364 else 2136),`size:num`;mk_small_numeral off,`off:num`;lhs(concl mc),`image:byte list`;reg,`method:(armstate,int64)component`;
    objreg,`receiver:(armstate,int64)component`]
    `!pc obj. pc = imagepc /\ nonoverlapping (word 0xb41e90,12) (obj,32) /\
           nonoverlapping (word pc,size) (obj,32)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) image /\
           aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
           read PC s = word(pc+off) /\ read receiver s=obj /\ read (method:(armstate,int64)component) s=word 0xb41e90 /\
           read (memory :> bytes128(word 0x202d38)) s=word 0 /\
           read (memory :> bytes128(word 0x202d48)) s=word 0)
      (\s. read PC s=word(pc+off+16) /\ read (memory :> bytes256 obj) s=word 0)
      (MAYCHANGE [PC;X0;X1;X30] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [memory :> bytes(obj,32)] ,, MAYCHANGE [events])` in
  prove(form,
    REPEAT GEN_TAC THEN REWRITE_TAC[NATIVE_CIPHER_SET_IMAGE] THEN DISCH_THEN(fun h -> let addr=CONJUNCT1 h in
    STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC exec (1--4) THEN
    SUBGOAL_THEN `read X1 s4 = word 0x202d38` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[addr] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV);ALL_TAC] THEN
    MP_TAC(SPECL [`0xb41e90`;`obj:int64`;
         list_mk_comb(`word:num->int64`,[list_mk_comb(`(+):num->num->num`,[ `pc:num`;mk_small_numeral(off+16)])])] CANDIDATE_NOISE_CIPHER_RETIRED) THEN
    ASM_REWRITE_TAC[NATIVE_CIPHER_SET_IMAGE] THEN ARM_BIGSTEP_TAC exec "s5" THEN
    TRY (ASM_REWRITE_TAC[] THEN REWRITE_TAC[addr] THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC WORD_RULE));;

let CANDIDATE_NOISE_WRITER_CIPHER_CLEAR = cipher_native_retirement true;;
let CANDIDATE_NOISE_READER_CIPHER_CLEAR = cipher_native_retirement false;;
