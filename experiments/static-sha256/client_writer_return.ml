(* After hashing the authentication tag, the client emits [public,tag] and
   calls the real 64-byte destructor before installing the new CK and H. *)
let client_writer_split256 data =
 FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=data then
  STRIP_ASSUME_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV 1 THENC NUM_REDUCE_CONV)th) else failwith "word");;

let CLIENT_NOISE_WRITER_RECORD = prove
 (`!pc sp state dst pub tag ck. aligned 16 sp /\
    ALLPAIRS nonoverlapping [(dst,48);(word_add sp(word 224),32)] [(word pc,784)] /\
    nonoverlapping(dst,48)(sp,368)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+308) /\ read SP s=sp /\
          read X29 s=word_add sp(word 304) /\ read X19 s=state /\ read X20 s=dst /\
          read(memory :> bytes256(word_add sp(word 16))) s=pub /\ read(memory :> bytes128(word_add sp(word 208))) s=tag /\
          read(memory :> bytes256(word_add sp(word 144))) s=ck)
     (\s. read PC s=word_sub (word pc) (word 8724) /\ read X30 s=word(pc+340) /\ read X0 s=state /\
          read(memory :> bytes256 dst) s=pub /\ read(memory :> bytes128(word_add dst(word 32))) s=tag /\
          read(memory :> bytes256(word_add sp(word 224))) s=ck)
     (MAYCHANGE [PC;X0;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(dst,48);memory :> bytes(word_add sp(word 224),32)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY client_writer_split256 [`pub:int256`;`ck:int256`] THEN ARM_STEPS_TAC CLIENT_NOISE_WRITER_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  ((REWRITE_TAC[GSYM WORD_ADD;WORD_RULE `word_sub x y = word_add x (word_neg y)`] THEN
     CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN NO_TAC) ORELSE (CONV_TAC(READ_MEMORY_SPLIT_CONV 1) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[])));;

let CLIENT_NOISE_WRITER_COMMIT = prove
 (`!pc sp state ck h. aligned 16 sp /\ nonoverlapping(state,64)(word pc,784) /\ nonoverlapping(state,64)(sp,368)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+340) /\
            read X19 s=state /\ read X29 s=word_add sp(word 304) /\
            read(memory :> bytes256(word_add sp(word 224))) s=ck /\ read(memory :> bytes256(word_add sp(word 256))) s=h)
       (\s. read PC s=word(pc+360) /\ read X0 s=word 1 /\ read(memory :> bytes256 state) s=ck /\
            read(memory :> bytes256(word_add state(word 32))) s=h)
       (MAYCHANGE [PC;X0] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [memory :> bytes(state,64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN MAP_EVERY client_writer_split256 [`ck:int256`;`h:int256`] THEN
  ARM_STEPS_TAC CLIENT_NOISE_WRITER_EXEC (1--5) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 1) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CLIENT_NOISE_WRITER_WIPE_RETURN = prove
 (`!pc sp lr. aligned 16 sp /\ nonoverlapping(sp,368)(word pc,784) ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+360) /\
           read SP s=sp /\ read(memory :> bytes64(word_add sp(word 312))) s=lr)
      (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 368) /\
           read(memory :> bytes512(word_add sp(word 48))) s=word 0 /\
           read(memory :> bytes256(word_add sp(word 112))) s=word 0)
      (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X28;X29;X30] ,,
       MAYCHANGE [memory :> bytes(word_add sp(word 48),96)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_NOISE_WRITER_EXEC (1--103) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC(READ_MEMORY_SPLIT_CONV 6);CONV_TAC(READ_MEMORY_SPLIT_CONV 5)] THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_CLIENT_WRITER_EMIT_RETURN =
 let pc=`0x3849a4` and sp=`sp:int64` and state=`state:int64` and dst=`dst:int64` in
 let seq=[SPECL[pc;sp;state;dst;`pub:int256`;`tag:int128`;`ck:int256`]CLIENT_NOISE_WRITER_RECORD;
          SPECL[`0x382790`;state;`word(0x3849a4+340):int64`]CLIENT_NOISE_WRITER_DROP;
          SPECL[pc;sp;state;`ck:int256`;`h:int256`]CLIENT_NOISE_WRITER_COMMIT;SPECL[pc;sp;`lr:int64`]CLIENT_NOISE_WRITER_WIPE_RETURN] in
 let rules=[SHA_STREAM_CODE_IMAGE;fst CLIENT_NOISE_WRITER_EXEC;fst CLIENT_NOISE_DROP_EXEC;ALL;ALLPAIRS] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let call n th=MP_TAC(CONV_RULE red(REWRITE_RULE rules th)) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
 prove(`!sp state dst pub tag ck h lr. aligned 16 sp /\
      ALLPAIRS nonoverlapping [(sp,368);(state,64);(dst,48)] [(word 0x3849a4,784);(word 0x382790,260)] /\
      nonoverlapping(dst,48)(sp,368) /\ nonoverlapping(state,64)(sp,368) /\ nonoverlapping(state,64)(dst,48)
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ aligned_bytes_loaded s (word 0x382790) client_noise_drop_mc /\
            read PC s=word(0x3849a4+308) /\ read SP s=sp /\ read X29 s=word_add sp(word 304) /\ read X19 s=state /\ read X20 s=dst /\
            read(memory :> bytes64(word_add sp(word 312))) s=lr /\ read(memory :> bytes256(word_add sp(word 16))) s=pub /\
            read(memory :> bytes128(word_add sp(word 208))) s=tag /\ read(memory :> bytes256(word_add sp(word 144))) s=ck /\
            read(memory :> bytes256(word_add sp(word 256))) s=h)
       (\s. read PC s=lr /\ read X30 s=lr /\ read X0 s=word 1 /\ read SP s=word_add sp(word 368) /\
            read(memory :> bytes256 dst) s=pub /\ read(memory :> bytes128(word_add dst(word 32))) s=tag /\
            read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state(word 32))) s=h /\
            read(memory :> bytes512(word_add sp(word 48))) s=word 0 /\ read(memory :> bytes256(word_add sp(word 112))) s=word 0)
       (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(dst,48);memory :> bytes(state,64);memory :> bytes(word_add sp(word 224),32);
                   memory :> bytes(word_add sp(word 48),96)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MAP_EVERY (fun(n,t)->call n t)(zip ["s1";"s2";"s3";"s4"] seq) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
