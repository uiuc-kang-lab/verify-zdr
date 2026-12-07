(* The word component and the byte-list component read the same 32
   little-endian octets, including truncation modulo 2^256. *)
let EDWARDS_FIXED_WORD_BYTES = prove
 (`!s out n. read(memory :> bytes256 out)(s:armstate) = word n ==>
    read(memory :> bytelist(out,32)) s=bytelist_of_num 32 n`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int256->num`) THEN
  REWRITE_TAC[bytelist;BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;through;read;
    VAL_WORD;DIMINDEX_256;ARITH_RULE `256 DIV 8=32`;ARITH_RULE `2 EXP 256=256 EXP 32`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_MOD]);;
let CANDIDATE_FIXED_BASE_CALLABLE_BYTES =
 let th=SPEC_ALL CANDIDATE_FIXED_BASE_CALLABLE in let guard,en=dest_imp(concl th) in let h,[step;pre;post;frame]=strip_comb en in
 let s,p=dest_abs post in let old=ASSUME p in let valth=MATCH_MP EDWARDS_FIXED_WORD_BYTES(CONJUNCT2 old) in
 let lift=GEN s(DISCH p(CONJ old valth)) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[step;pre;mk_abs(s,mk_conj(p,concl valth));frame])),
   DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
    [BETA_TAC THEN MATCH_ACCEPT_TAC lift;
     ACCEPT_TAC(MP th(ASSUME guard))]));;
