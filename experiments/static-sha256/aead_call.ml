(* Application-facing Snow ChaChaPoly calls in the selected ARM64 image. *)
let aead_noise_encrypt_mc = define_assert_word_list "aead_noise_encrypt_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_AEAD_NOISE_ENCRYPT_BIN")))
  [
    0xa9ba7bfd; 0xf9000bfc; 0xa90267fa; 0xa9035ff8; 0xa90457f6; 0xa9054ff4;
    0x910003fd; 0xd10803ff; 0xaa0503f3; 0xeb0500f5; 0x54001ca3; 0xaa0203f7;
    0xaa0103f9; 0xaa0003f8; 0xaa0603e0; 0xaa0403e1; 0xaa1303e2; 0xaa0603f4;
    0xaa0303f6; 0x910203fa; 0x94012ba8; 0x39400308; 0x39400709; 0x6f00e400;
    0xd10303a0; 0xd100c3a1; 0x52800402; 0x3901f3e8; 0x381503a8; 0x39400b08;
    0x3901e3e9; 0x3901d3e8; 0x381523a8; 0x39401308; 0x381513a9; 0x39400f09;
    0x3901b3e8; 0x381543a8; 0x39401b08; 0x3901c3e9; 0x381533a9; 0x39401709;
    0x390193e8; 0x381563a8; 0x39402308; 0x3901a3e9; 0x381553a9; 0x39401f09;
    0x390173e8; 0x381583a8; 0x39402b08; 0x390183e9; 0x381573a9; 0x39402709;
    0x390153e8; 0x3815a3a8; 0x39403308; 0x390163e9; 0x381593a9; 0x39402f09;
    0x390133e8; 0x3815c3a8; 0x39403b08; 0x390143e9; 0x3815b3a9; 0x39403709;
    0x390113e8; 0x3815e3a8; 0x39404308; 0x390123e9; 0x3815d3a9; 0x39403f09;
    0x3900f3e8; 0x381603a8; 0x39404b08; 0x390103e9; 0x3815f3a9; 0x39404709;
    0x3900d3e8; 0x381623a8; 0x39405308; 0x3900e3e9; 0x381613a9; 0x39404f09;
    0x3900b3e8; 0x381643a8; 0x39405b08; 0x3900c3e9; 0x381633a9; 0x39405709;
    0x390093e8; 0x381663a8; 0x39406308; 0x3900a3e9; 0x381653a9; 0x39405f09;
    0x390073e8; 0x381683a8; 0x39406b08; 0x390083e9; 0x381673a9; 0x39406709;
    0x390053e8; 0x3816a3a8; 0x39407308; 0x390063e9; 0x381693a9; 0x39406f09;
    0x390033e8; 0x3816c3a8; 0x39407b08; 0x390043e9; 0x3816b3a9; 0x39407709;
    0x390013e8; 0x3816e3a8; 0xd0ffb5e8; 0x910bc108; 0x390023e9; 0x3dc00101;
    0x3816d3a9; 0x39407f09; 0xa93767bf; 0x390003e9; 0xad3c03a0; 0x3816f3a9;
    0xad3d03a0; 0x3c9403a1; 0x381c03bf; 0xad3e83a0; 0x940009e7; 0x910203e8;
    0xd100c3a0; 0x94000b69; 0x381d03bf; 0x52800028; 0x910203e0; 0x381d13bf;
    0xaa1703e1; 0xaa1603e2; 0x381d23bf; 0xaa1403e3; 0xaa1303e4; 0x381d33bf;
    0x381d43bf; 0x381d53bf; 0x381d63bf; 0x381d73bf; 0x381d83bf; 0x381d93bf;
    0x381da3bf; 0x381db3bf; 0x381dc3bf; 0x381dd3bf; 0x381de3bf; 0x381df3bf;
    0x381e03bf; 0x381e13bf; 0x381e23bf; 0x381e33bf; 0x381e43bf; 0x381e53bf;
    0x381e63bf; 0x381e73bf; 0x381e83bf; 0x381e93bf; 0x381ea3bf; 0x381eb3bf;
    0x381ec3bf; 0x381ed3bf; 0x381ee3bf; 0x381ef3bf; 0xad7c07a0; 0xb81703a8;
    0x381c03bf; 0x3c878340; 0xb85c03a8; 0x3c888341; 0xad7d07a0; 0xb9013be8;
    0xd10303a8; 0x3c898340; 0x3c8a8341; 0xad7a07a0; 0x3c838340; 0x3c848341;
    0xad7b07a0; 0x3c858340; 0x3c868341; 0x94000918; 0x385403a8; 0x350006c8;
    0x3ccc1340; 0xf1003ebf; 0x3d8023e0; 0x3901f3ff; 0x3901e3ff; 0x3901d3ff;
    0x3901c3ff; 0x3901b3ff; 0x3901a3ff; 0x390193ff; 0x390183ff; 0x390173ff;
    0x390163ff; 0x390153ff; 0x390143ff; 0x390133ff; 0x390123ff; 0x390113ff;
    0x390103ff; 0x3900f3ff; 0x3900e3ff; 0x3900d3ff; 0x3900c3ff; 0x3900b3ff;
    0x3900a3ff; 0x390093ff; 0x390083ff; 0x390073ff; 0x390063ff; 0x390053ff;
    0x390043ff; 0x390033ff; 0x390023ff; 0x390013ff; 0x390003ff; 0x54000369;
    0x3dc023e0; 0x91004260; 0x3cb36a80; 0x910803ff; 0xa9454ff4; 0xf9400bfc;
    0xa94457f6; 0xa9435ff8; 0xa94267fa; 0xa8c67bfd; 0xd65f03c0; 0xd503201f;
    0x1035e403; 0xaa1f03e0; 0xaa1303e1; 0xaa0703e2; 0x94014b0c; 0xd503201f;
    0x50c938c0; 0xd503201f; 0x1035de43; 0xd503201f; 0x1035e384; 0xd10007a2;
    0x52800561; 0x94014769; 0xd503201f; 0x1035e3a3; 0xaa1f03e0; 0x52800201;
    0xaa1503e2; 0x94014afd;
  ];;
let AEAD_NOISE_ENCRYPT_EXEC = ARM_MK_EXEC_RULE aead_noise_encrypt_mc;;

let aead_noise_decrypt_mc = define_assert_word_list "aead_noise_decrypt_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_AEAD_NOISE_DECRYPT_BIN")))
  [
    0xa9ba7bfd; 0xa9016ffc; 0xa90267fa; 0xa9035ff8; 0xa90457f6; 0xa9054ff4;
    0x910003fd; 0xd10803ff; 0xf1003cbf; 0xd10040b4; 0x54002169; 0xeb07029f;
    0x540021e8; 0xaa0203f8; 0xaa0103fa; 0xaa0003f9; 0xaa0603e0; 0xaa0403e1;
    0xaa1403e2; 0xaa0603f5; 0xaa0403f7; 0xaa0303f6; 0xaa0803f3; 0xd10303bc;
    0x910213fb; 0x94012cc4; 0x39400328; 0x39400729; 0x6f00e400; 0xd10303a0;
    0xd100c3a1; 0x52800402; 0x390203e8; 0x381503a8; 0x39400b28; 0x3901f3e9;
    0x3901e3e8; 0x381523a8; 0x39401328; 0x381513a9; 0x39400f29; 0x3901c3e8;
    0x381543a8; 0x39401b28; 0x3901d3e9; 0x381533a9; 0x39401729; 0x3901a3e8;
    0x381563a8; 0x39402328; 0x3901b3e9; 0x381553a9; 0x39401f29; 0x390183e8;
    0x381583a8; 0x39402b28; 0x390193e9; 0x381573a9; 0x39402729; 0x390163e8;
    0x3815a3a8; 0x39403328; 0x390173e9; 0x381593a9; 0x39402f29; 0x390143e8;
    0x3815c3a8; 0x39403b28; 0x390153e9; 0x3815b3a9; 0x39403729; 0x390123e8;
    0x3815e3a8; 0x39404328; 0x390133e9; 0x3815d3a9; 0x39403f29; 0x390103e8;
    0x381603a8; 0x39404b28; 0x390113e9; 0x3815f3a9; 0x39404729; 0x3900e3e8;
    0x381623a8; 0x39405328; 0x3900f3e9; 0x381613a9; 0x39404f29; 0x3900c3e8;
    0x381643a8; 0x39405b28; 0x3900d3e9; 0x381633a9; 0x39405729; 0x3900a3e8;
    0x381663a8; 0x39406328; 0x3900b3e9; 0x381653a9; 0x39405f29; 0x390083e8;
    0x381683a8; 0x39406b28; 0x390093e9; 0x381673a9; 0x39406729; 0x390063e8;
    0x3816a3a8; 0x39407328; 0x390073e9; 0x381693a9; 0x39406f29; 0x390043e8;
    0x3816c3a8; 0x39407b28; 0x390053e9; 0x3816b3a9; 0x39407729; 0x390023e8;
    0x3816e3a8; 0xd0ffb5e8; 0x910bc108; 0x390033e9; 0x3dc00101; 0x3816d3a9;
    0x39407f29; 0xf80f437a; 0x390013e9; 0x3c8fc360; 0xad028380; 0x3816f3a9;
    0x3d801f80; 0x3d800381; 0xf81703bf; 0x381c03bf; 0xad048380; 0x94000b01;
    0x910213e8; 0xd100c3a0; 0x94000c83; 0x52800028; 0x381d03bf; 0x910213e0;
    0x381d13bf; 0x8b1402e5; 0xaa1803e1; 0x381d23bf; 0xaa1603e2; 0xaa1503e3;
    0x381d33bf; 0xaa1403e4; 0x381d43bf; 0x381d53bf; 0x381d63bf; 0x381d73bf;
    0x381d83bf; 0x381d93bf; 0x381da3bf; 0x381db3bf; 0x381dc3bf; 0x381dd3bf;
    0x381de3bf; 0x381df3bf; 0x381e03bf; 0x381e13bf; 0x381e23bf; 0x381e33bf;
    0x381e43bf; 0x381e53bf; 0x381e63bf; 0x381e73bf; 0x381e83bf; 0x381e93bf;
    0x381ea3bf; 0x381eb3bf; 0x381ec3bf; 0x381ed3bf; 0x381ee3bf; 0x381ef3bf;
    0xb81703a8; 0xad420780; 0x381c03bf; 0xb85c03a8; 0x3c878360; 0x3c888361;
    0xad430780; 0xb9013fe8; 0x3c898360; 0x3c8a8361; 0xad400780; 0x3c838360;
    0x3c848361; 0xad410780; 0x3c858360; 0x3c868361; 0x94000941; 0x340004a0;
    0x528000c8; 0x39000668; 0x52800028; 0x390203ff; 0x3901f3ff; 0x3901e3ff;
    0x3901d3ff; 0x3901c3ff; 0x3901b3ff; 0x3901a3ff; 0x390193ff; 0x390183ff;
    0x390173ff; 0x390163ff; 0x390153ff; 0x390143ff; 0x390133ff; 0x390123ff;
    0x390113ff; 0x390103ff; 0x3900f3ff; 0x3900e3ff; 0x3900d3ff; 0x3900c3ff;
    0x3900b3ff; 0x3900a3ff; 0x390093ff; 0x390083ff; 0x390073ff; 0x390063ff;
    0x390053ff; 0x390043ff; 0x390033ff; 0x390023ff; 0x390013ff; 0x14000023;
    0x2a1f03e8; 0x390203ff; 0x3901f3ff; 0x3901e3ff; 0x3901d3ff; 0x3901c3ff;
    0x3901b3ff; 0x3901a3ff; 0x390193ff; 0x390183ff; 0x390173ff; 0x390163ff;
    0x390153ff; 0x390143ff; 0x390133ff; 0x390123ff; 0x390113ff; 0x390103ff;
    0x3900f3ff; 0x3900e3ff; 0x3900d3ff; 0x3900c3ff; 0x3900b3ff; 0x3900a3ff;
    0x390093ff; 0x390083ff; 0x390073ff; 0x390063ff; 0x390053ff; 0x390043ff;
    0x390033ff; 0x390023ff; 0x390013ff; 0xf9000674; 0x39000268; 0x910803ff;
    0xa9454ff4; 0xa94457f6; 0xa9435ff8; 0xa94267fa; 0xa9416ffc; 0xa8c67bfd;
    0xd65f03c0; 0xd503201f; 0x103602a3; 0xd10040a1; 0xaa1f03e0; 0xaa0503e2;
    0x94014c07; 0xd503201f; 0x10360123; 0xaa1f03e0; 0xaa1403e1; 0xaa0703e2;
    0x94014c01;
  ];;
let AEAD_NOISE_DECRYPT_EXEC = ARM_MK_EXEC_RULE aead_noise_decrypt_mc;;

(* The detached decryptor returns zero for success and one for failure.
   Snow writes the Rust Result discriminant and the corresponding payload.
   Its epilogue writes only the temporary key slots and the Result object. *)
let aead_noise_decrypt_return failed =
  let status = mk_small_numeral (if failed then 1 else 0) in
  let field = if failed then `read (memory :> bytes8(word_add result (word 1))) s = word 6`
              else `read (memory :> bytes64(word_add result (word 8))) s = n` in
  let goal = vsubst [status,`status:num`;mk_abs(`s:armstate`,field),`field:armstate->bool`]
    `aligned 16 sp /\ nonoverlapping (sp,608) (word pc,1156) /\
     nonoverlapping (result,16) (word pc,1156) /\ nonoverlapping (result,16) (sp,608)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_noise_decrypt_mc /\ read PC s = word(pc+788) /\
            read SP s = sp /\ read X0 s = word status /\ read X19 s = result /\ read X20 s = n /\
            read (memory :> bytes64(word_add sp (word 520))) s = lr)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 608) /\
            read (memory :> bytes8 result) s = word status /\ field s)
       (MAYCHANGE [PC;SP;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,132);memory :> bytes(result,16)])` in
  GEN_ALL(prove(goal,BETA_TAC THEN STRIP_TAC THEN
    ARM_SIM_TAC AEAD_NOISE_DECRYPT_EXEC (1--(if failed then 46 else 44)) THEN CONV_TAC WORD_RULE));;

let CANDIDATE_AEAD_NOISE_AUTH_ERROR = aead_noise_decrypt_return true;;
let CANDIDATE_AEAD_NOISE_AUTH_SUCCESS = aead_noise_decrypt_return false;;

(* CipherChaChaPoly::encrypt has checked the remaining space for the tag.
   The tag goes after the encrypted payload, and the returned length includes
   all 16 tag bytes. *)
let CANDIDATE_AEAD_NOISE_ENCRYPT_TAG_RETURN = prove
 (`!pc sp dst n tag lr.
    aligned 16 sp /\ nonoverlapping (word_add dst n,16) (word pc,1040) /\
    nonoverlapping (word_add dst n,16) (sp,608)
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_noise_encrypt_mc /\ read PC s = word(pc+912) /\
            read SP s = sp /\ read X20 s = dst /\ read X19 s = n /\
            read (memory :> bytes128(word_add sp (word 128))) s = tag /\
            read (memory :> bytes64(word_add sp (word 520))) s = lr)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 608) /\ read X0 s = word_add n (word 16) /\
            read (memory :> bytes128(word_add dst n)) s = tag)
       (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X28;X29;X30] ,, MAYCHANGE [Q0] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add dst n,16)])`,
  let code = prove
   (`!p pc. nonoverlapping (p,16) (word pc,1040) ==> !tag e r (s:armstate).
        read (memory :> bytelist(word pc,1040))
           (write events e (write (memory :> bytes128 p) tag (write PC r s))) =
        read (memory :> bytelist(word pc,1040)) s`,
    REPEAT STRIP_TAC THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
  let saved = prove
   (`!p sp. nonoverlapping (p,16) (sp,608) ==> !tag e r (s:armstate).
        read (memory :> bytes64(word_add sp (word 520)))
           (write events e (write (memory :> bytes128 p) tag (write PC r s))) =
        read (memory :> bytes64(word_add sp (word 520))) s`,
    REPEAT STRIP_TAC THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun guards ->
  let keep = MATCH_MP (SPECL [`word_add dst n:int64`;`pc:num`] code) (el 1 (CONJUNCTS guards)) in
  let save = MATCH_MP (SPECL [`word_add dst n:int64`;`sp:int64`] saved) (el 2 (CONJUNCTS guards)) in
  STRIP_ASSUME_TAC guards THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (1--2) THEN
  ARM_BASIC_STEP_TAC (snd AEAD_NOISE_ENCRYPT_EXEC) "s3" None THEN
  DISCH_THEN(fun upd ->
    MP_TAC upd THEN FIRST_X_ASSUM(MP_TAC o SPEC (lhand(concl upd)) o MATCH_MP
      (MATCH_MP aligned_bytes_loaded_update (fst AEAD_NOISE_ENCRYPT_EXEC))) THEN
    ANTS_TAC THENL [MATCH_ACCEPT_TAC keep;
     GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [upd] THEN DISCH_TAC]) THEN
  DISCH_THEN(fun upd ->
    SUBGOAL_THEN `read (memory :> bytes64(word_add sp (word 520))) s3 = lr` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM upd;save] THEN ASM_REWRITE_TAC[];MP_TAC upd]) THEN
  ASSUMPTION_STATE_UPDATE_TAC THEN MAYCHANGE_STATE_UPDATE_TAC THEN
  DISCH_THEN(fun upd -> MP_TAC(end_itlist CONJ (STATE_UPDATE_NEW_RULE upd)) THEN
    ASSEMBLER_SIMPLIFY_TAC THEN STRIP_TAC) THEN DISCARD_OLDSTATE_TAC "s3" THEN
  ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (4--11) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE));;

(* At the return from the initial payload copy the live callee-saved
   registers hold the Noise key address and unsigned 64-bit sequence number.
   Both wrappers build the RFC 8439 block-zero state: four sigma words,
   32 key bytes, zero block counter, zero nonce prefix and the sequence number
   in little-endian order. Its first 32 keystream bytes feed Poly1305. *)
let aead_noise_block_zero ?(key_ready=false) decrypt =
  let mc,exec,pc,start,stop,literal,live =
    if decrypt then
      `aead_noise_decrypt_mc:byte list`,AEAD_NOISE_DECRYPT_EXEC,0xb41eac,104,548,484,
      `read X25 s = key /\ read X26 s = nonce /\ read X27 s = word_add sp (word 132) /\
       read X28 s = word_add sp (word 320)`
    else
      `aead_noise_encrypt_mc:byte list`,AEAD_NOISE_ENCRYPT_EXEC,0xb42330,84,520,464,
      `read X24 s = key /\ read X25 s = nonce` in
  let size = if decrypt then 1156 else 1040 in
  let subst = [mc,`mc:byte list`;mk_small_numeral pc,`fixed:num`;
               mk_small_numeral size,`size:num`;mk_small_numeral start,`start:num`;
               mk_small_numeral(0xb44cd4-pc),`target:num`;mk_small_numeral(stop+4),`resume:num`;
               mk_abs(`s:armstate`,live),`live:armstate->bool`] in
  let goal = vsubst subst
    `pc = fixed /\ aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,512)]
       [(word pc,size);(key,32);(word 0x2002f0,16)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s = word(pc+start) /\
           read SP s = sp /\ read X29 s = word_add sp (word 512) /\ live s /\
           read (memory :> bytes256 key) s = k /\
           read (memory :> bytes128(word 0x2002f0)) s = word 0x6b20657479622d323320646e61707865)
      (\s. read PC s = word(pc+target) /\ read X30 s = word(pc+resume) /\
           C_ARGUMENTS [word_add sp (word 320);word_add sp (word 464);word 32] s /\
           read (memory :> bytes128(word_add sp (word 320))) s = word 0x6b20657479622d323320646e61707865 /\
           read (memory :> bytes256(word_add sp (word 336))) s = k /\
           read (memory :> bytes64(word_add sp (word 368))) s = word 0 /\
           read (memory :> bytes64(word_add sp (word 376))) s = nonce)
      (MAYCHANGE [PC;X0;X1;X2;X8;X9;X10;X30] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,512)])` in
  let goal = if not key_ready then goal else
    let guard,body = dest_imp goal in
    let head,args = strip_comb body in
    match args with [arm;pre;post;frame] ->
      let st,returned = dest_abs post in
      let ready = vsubst[st,`s:armstate`]
        `read (memory :> bytes8(word_add sp (word 448))) s = word 0 /\
         read (memory :> bytes256(word_add sp (word 464))) s = word 0` in
      mk_imp(guard,list_mk_comb(head,[arm;pre;mk_abs(st,mk_conj(returned,ready));frame]))
    | _ -> failwith "expected block-zero setup triple" in
  let count = (stop-start)/4+1 and locate = (literal-start)/4+2 in
  let split = REWRITE_RULE[READ_MEMORY_BYTESIZED_UNSPLIT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  GEN_ALL(prove(goal,
    BETA_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS] THEN
    DISCH_THEN(fun pre -> STRIP_ASSUME_TAC(CONJUNCT2 pre) THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `k:int256`
      then STRIP_ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (split th)) else failwith "key bytes") THEN
    ARM_STEPS_TAC exec (1--locate) THEN (let addr = CONJUNCT1 pre in
      FIRST_ASSUM(fun th -> if is_eq(concl th) && rator(lhs(concl th)) = `read X8`
        then ASSUME_TAC(CONV_RULE (RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
                     (REWRITE_RULE[addr] th)) else failwith "sigma address")) THEN
    ARM_STEPS_TAC exec ((locate+1)--count) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    (CONV_TAC WORD_RULE ORELSE
     (CONV_TAC (READ_MEMORY_SPLIT_CONV 1) THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
     (CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN BITBLAST_TAC)))));;

let CANDIDATE_AEAD_NOISE_ENCRYPT_BLOCK_ZERO = aead_noise_block_zero false;;
let CANDIDATE_AEAD_NOISE_DECRYPT_BLOCK_ZERO = aead_noise_block_zero true;;
