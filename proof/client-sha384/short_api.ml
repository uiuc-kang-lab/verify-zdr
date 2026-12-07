let sha384_initial_state = new_definition
 `sha384_initial_state =
    ((word 0xcbbb9d5dc1059ed8:int64,word 0x629a292a367cd507:int64,
      word 0x9159015a3070dd17:int64,word 0x152fecd8f70e5939:int64),
     (word 0x67332667ffc00b31:int64,word 0x8eb44a8768581511:int64,
      word 0xdb0c2e0d64f98fa7:int64,word 0x47b5481dbefa4fa4:int64))`;;

let sha384_short_context = new_definition
 `sha384_short_context ctx (msg:byte list) s <=>
    sha512_state_at ctx sha384_initial_state s /\
    read (memory :> bytes64(word_add ctx (word 64))) s=word(8*LENGTH msg) /\
    read (memory :> bytes64(word_add ctx (word 72))) s=word((8*LENGTH msg) DIV 2 EXP 64) /\
    read (memory :> bytes(word_add ctx (word 80),LENGTH msg)) s=num_of_bytelist msg /\
    read (memory :> bytes32(word_add ctx (word 208))) s=word(LENGTH msg) /\
    read (memory :> bytes32(word_add ctx (word 212))) s=word 48`;;

let sha384_change_post initial newpost improve =
  let vs,b=strip_forall(concl initial) in
  let guard,run=dest_imp b in
  let _,args=strip_comb run in
  let pre,post,frame=el 1 args,el 2 args,el 3 args in
  let s,_=dest_abs post in
  let imply=prove(mk_forall(s,mk_imp(mk_comb(post,s),mk_comb(newpost,s))),BETA_TAC THEN improve) in
  let core=UNDISCH(SPECL vs initial) in
  let transfer=ISPECL[pre;frame;post;newpost] ENSURES_POSTCONDITION_THM in
  GENL vs (DISCH guard (MATCH_MP transfer (CONJ imply core)));;

let CLIENT_SHA384_INIT_SHORT_CONTEXT =
  let init=REWRITE_RULE[ARITH] (SPEC `0x45cf3c` CLIENT_SHA384_INIT) in
  let next=`\s. read PC s=lr /\ read X0 s=word 1 /\ sha384_short_context ctx [] s` in
  sha384_change_post init next
    (REPEAT STRIP_TAC THEN
     FIRST_X_ASSUM(fun th->if not(vfree_in `ctx:int64` (concl th)) ||
        not(aconv (rhs(concl th)) `word 0x3000000000:int64`) then failwith "cursor and digest length" else
        STRIP_ASSUME_TAC(CONV_RULE (DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC WORD_REDUCE_CONV)
          (REWRITE_RULE[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] th))) THEN
     REWRITE_TAC[sha384_short_context;sha384_initial_state;sha512_state_at;sha512_pair;
       LENGTH;num_of_bytelist;READ_MEMORY_BYTES_TRIVIAL] THEN
     CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[]);;

let SHA384_SHORT_APPEND = prove
 (`!prefix chunk:byte list.
    num_of_bytelist (APPEND prefix chunk) =
    num_of_bytelist prefix + 2 EXP (8*LENGTH prefix) * num_of_bytelist chunk`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;LENGTH;num_of_bytelist;MULT_CLAUSES;EXP;ADD_CLAUSES;
     ARITH_RULE `8*SUC n=8*n+8`;EXP_ADD;ARITH_RULE `2 EXP 8=256`] THEN ARITH_TAC);;

let CLIENT_SHA384_UPDATE_SHORT_CONTEXT =
  let required=concl CLIENT_SHA384_UPDATE_FITS in
  let core=SPECL[`sp:int64`;`ctx:int64`;`buf:int64`;`lr:int64`;`LENGTH(prefix:byte list)`;`LENGTH(chunk:byte list)`;
                 `8*LENGTH(prefix:byte list)`;`num_of_bytelist prefix`;`num_of_bytelist chunk`] (ASSUME required) in
  let guard,run=dest_imp(concl core) in
  let h,args=strip_comb run in
  let pre=`\s. aligned_bytes_loaded s (word 0x45d360) client_sha384_update_mc /\ read PC s=word 0x45d360 /\
            aligned_bytes_loaded s (word 0x56c2f0) client_copy_mc /\ read SP s=word_add sp (word 64) /\
            read X0 s=ctx /\ read X1 s=buf /\ read X2 s=word(LENGTH(chunk:byte list)) /\ read X30 s=lr /\
            sha384_short_context ctx prefix s /\ bytes_loaded s buf chunk` in
  let post=`\s. read PC s=lr /\ read SP s=word_add sp (word 64) /\ read X0 s=word 1 /\
               sha384_short_context ctx (APPEND prefix chunk) s` in
  let goal=mk_imp(guard,list_mk_comb(h,[hd args;pre;post;el 3 args])) in
  let abi=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let link=prove(mk_imp(required,list_mk_forall(frees goal,goal)),
    DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC(ALL::ALLPAIRS::abi) THEN STRIP_TAC THEN
    REWRITE_TAC[sha384_short_context;sha384_initial_state;sha512_state_at;bytes_loaded;READ_BYTELIST_EQ_BYTES] THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE(ALL::ALLPAIRS::abi) core) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC (client_sha384_update_size,[||]) "s1" THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;SHA384_SHORT_APPEND;LEFT_ADD_DISTRIB]) in
  MP link CLIENT_SHA384_UPDATE_FITS;;

let sha384_chunk_bytes = new_definition
 `sha384_chunk_bytes (chunks:(byte list)list) = ITLIST APPEND chunks []`;;

let SHA384_CHUNK_JOIN = prove
 (`!prior remaining. sha384_chunk_bytes (APPEND prior remaining) =
     APPEND (sha384_chunk_bytes prior) (sha384_chunk_bytes remaining)`,
  REWRITE_TAC[sha384_chunk_bytes] THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;ITLIST;APPEND_ASSOC]);;

let SHA384_SHORT_CHUNK_BOUND = prove
 (`!chunks prior chunk remaining.
    chunks=APPEND prior (CONS chunk remaining) /\ LENGTH(sha384_chunk_bytes chunks)<128 ==>
    LENGTH(sha384_chunk_bytes prior)+LENGTH chunk<128`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->MP_TAC(REWRITE_RULE[CONJUNCT1 h](CONJUNCT2 h))) THEN
  REWRITE_TAC[SHA384_CHUNK_JOIN] THEN REWRITE_TAC[sha384_chunk_bytes;ITLIST;LENGTH_APPEND] THEN ARITH_TAC);;

(* Lift the updater’s shared context contract to every position in any
   partition. Empty chunks and an empty message use the same predicate. *)
let CLIENT_SHA384_UPDATE_SHORT_CHUNK =
  let core=INST[`sha384_chunk_bytes prior`,`prefix:byte list`] (SPEC_ALL CLIENT_SHA384_UPDATE_SHORT_CONTEXT) in
  let guard,_=dest_imp(concl core) in
  let within,mapped=dest_conj guard in
  let part=`chunks=APPEND prior (CONS (chunk:byte list) remaining) /\ LENGTH(sha384_chunk_bytes chunks)<128` in
  let need=mk_conj(part,mapped) in
  let supplied=ASSUME need in
  let size=MATCH_MP SHA384_SHORT_CHUNK_BOUND (CONJUNCT1 supplied) in
  if not(aconv (concl size) within) then failwith "unexpected partial-block bound";
  let result=MATCH_MP core (CONJ size (CONJUNCT2 supplied)) in
  GEN_ALL(DISCH need result);;

(* Output octet i is counted from the most significant octet of each
   of the first six SHA-384 chaining words, as in FIPS 180-4. *)
let sha384_digest_octet = new_definition
 `sha384_digest_octet ((a:int64,b:int64,c:int64,d:int64),(e:int64,f:int64,g:int64,h:int64)) i =
    word_subword (EL (i DIV 8) [a;b;c;d;e;f]) (56-8*(i MOD 8),8):byte`;;

let SHA384_DIGEST_WORD_OCTETS = prove
 (`!p w s. read (memory :> bytes64 p) s=word_bytereverse w ==>
      !j. j<8 ==> read (memory :> bytes8(word_add p (word j))) s=word_subword (w:int64) (56-8*j,8):byte`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th->
    let all=CONJUNCTS(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[READ_MEMORY_BYTESIZED_UNSPLIT;WORD_ADD_ASSOC_CONSTS;WORD_ADD_0] th)) in
    let at i eq=
      let result=vsubst[mk_small_numeral(56-8*i),`k:num`] `word_subword (w:int64) (k,8):byte` in
      TRANS eq (BITBLAST_RULE(mk_eq(rhs(concl eq),result))) in
    let leaves=mapi at all in CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC(WORD_ADD_0::leaves)));;

let SHA384_DIGEST_OCTETS = prove
 (`!out st s. sha384_digest_at out st s ==>
       !i. i<48 ==> read (memory :> bytes8(word_add out (word i))) s=sha384_digest_octet st i`,
  REWRITE_TAC[FORALL_PAIR_THM;sha384_digest_at;sha384_digest_octet;FST;SND] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun facts ->
    let wordbytes th =
      let rows=MATCH_MP SHA384_DIGEST_WORD_OCTETS th in
      map(fun i-> REWRITE_RULE[WORD_ADD_0] (CONV_RULE NUM_REDUCE_CONV
        (REWRITE_RULE[WORD_ADD_ASSOC_CONSTS](SPEC(mk_small_numeral i) rows))))(0--7) in
    let data=flat(map wordbytes (CONJUNCTS facts)) in
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC (DEPTH_CONV EL_CONV) THEN REWRITE_TAC(WORD_ADD_0::data)));;

let SHA384_READ_OCTETS = prove
 (`!n p f s. (!i. i<n ==> read (memory :> bytes8(word_add p (word i))) s=f i)
       ==> read (memory :> bytelist(p,n)) s=list_of_seq f n`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;BYTES8_ELEMENT;READ_ELEMENT] THEN INDUCT_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIST_OF_SEQ;bytelist_clauses;CONS_11] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun h->MP_TAC(SPEC `0` h)) THEN REWRITE_TAC[LT_0;WORD_ADD_0];
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun h->MP_TAC(SPEC `SUC j` h)) THEN ASM_REWRITE_TAC[LT_SUC;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `1+j=SUC j`;o_THM]]);;

let SHA384_DIGEST_BUFFER = prove
 (`!out st s. sha384_digest_at out st s ==>
    read (memory :> bytelist(out,48)) s=list_of_seq (sha384_digest_octet st) 48`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SHA384_READ_OCTETS THEN ASM_MESON_TAC[SHA384_DIGEST_OCTETS]);;

let sha384_short_digest = new_definition
 `sha384_short_digest msg = list_of_seq
    (sha384_digest_octet (sha384_reference_final sha384_initial_state msg 0)) 48`;;

let CLIENT_SHA384_FINAL_SHORT_DIGEST =
  let required=concl CLIENT_SHA384_FINAL_FIPS_SUFFIX in
  let base=REWRITE_RULE[MULT_CLAUSES;ADD_CLAUSES] (INST
     [`sha384_initial_state`,`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)`;
      `msg:byte list`,`tail:byte list`;`0`,`k:num`] (SPEC_ALL (ASSUME required))) in
  let guard,run=dest_imp(concl base) in
  let h,args=strip_comb run in
  let s,_=dest_abs(el 1 args) in
  let newpre=`\s. aligned_bytes_loaded s (word 0x45d274) client_sha384_final_mc /\ read PC s=word 0x45d274 /\
     aligned_bytes_loaded s (word 0x45cfc4) client_sha512_final_mc /\
     aligned_bytes_loaded s (word 0x56c480) client_clear_mc /\
     aligned_bytes_loaded s (word 0x45d480) client_sha512_scalar_mc /\
     aligned_bytes_loaded s (word 0x45e2c0) client_sha512_hardware_mc /\
     read (memory :> bytes(word 0x2ff200,648)) s=sha512_constant_image /\
     read (memory :> bytes32(word 0x609528)) s=caps /\ read SP s=word_add sp (word 208) /\
     read X0 s=out /\ read X1 s=ctx /\ read X30 s=lr /\ sha384_short_context ctx msg s` in
  let post=`\s. read PC s=lr /\ read X0 s=word 1 /\ read SP s=word_add sp (word 208) /\
                  read (memory :> bytelist(out,48)) s=sha384_short_digest msg` in
  let goal=mk_imp(guard,list_mk_comb(h,[hd args;newpre;post;el 3 args])) in
  let imply pre post tac=prove(mk_forall(s,mk_imp(mk_comb(pre,s),mk_comb(post,s))),BETA_TAC THEN tac) in
  let start=imply newpre (el 1 args) (REWRITE_TAC[sha384_short_context] THEN MESON_TAC[]) in
  let finish=imply (el 2 args) post (REWRITE_TAC[sha384_short_digest] THEN MESON_TAC[SHA384_DIGEST_BUFFER]) in
  let bridge=MATCH_MP ENSURES_PREPOSTCONDITION_THM (CONJ start (CONJ finish (UNDISCH base))) in
  let result=GENL(frees goal)(DISCH guard bridge) in
  MP (DISCH required result) CLIENT_SHA384_FINAL_FIPS_SUFFIX;;
