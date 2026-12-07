(* The entire 48-byte message has one wire representation. A reader of that
   list obtains exactly the public key and authentication tag the writer stored. *)
let noise_handshake_wire = new_definition
 `noise_handshake_wire (pub:int256) (tag:int128) =
    APPEND (bytelist_of_num 32 (val pub)) (bytelist_of_num 16 (val tag))`;;

let NOISE_HANDSHAKE_WIRE_FIELDS =
  let split = prove
   (`!a b c d n. a < n /\ c < n /\ ~(n = 0)
      ==> (a+n*b = c+n*d <=> a=c /\ b=d)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(fun h -> MP_TAC(AP_TERM `\x:num. x MOD n` h) THEN MP_TAC(AP_TERM `\x:num. x DIV n` h)) THEN
      BETA_TAC THEN ASM_SIMP_TAC[MOD_MULT_ADD;DIV_MULT_ADD;MOD_LT;DIV_LT;ADD_CLAUSES] THEN MESON_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  let packed = prove
   (`!a:int256. !b:int256. !c d. val a + 2 EXP 256 * d = val b + 2 EXP 256 * c <=>
     a=b /\ d=c`,
    REPEAT GEN_TAC THEN MP_TAC(SPECL [`val(a:int256)`;`d:num`;`val(b:int256)`;`c:num`;`2 EXP 256`] split) THEN
    SIMP_TAC[VAL_BOUND_256;ARITH_RULE `~(2 EXP 256=0)`;VAL_EQ]) in
  let bytes = CONV_RULE NUM_REDUCE_CONV (ISPECL [`p:int64`;`32`;`16`;`read memory (s:armstate)`] READ_BYTES_COMBINE) in
  let join = prove
   (`!p s. read (memory :> bytes(p,48)) (s:armstate) =
           read (memory :> bytes(p,32)) s + 2 EXP 256 * read (memory :> bytes(word_add p (word 32),16)) s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN ACCEPT_TAC bytes) in
  prove
   (`!p pub tag s. read (memory :> bytelist(p,48)) s = noise_handshake_wire pub tag <=>
                  read (memory :> bytes256 p) s = pub /\ read (memory :> bytes128(word_add p (word 32))) s = tag`,
    REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES;noise_handshake_wire;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;
      SHA256_BYTELIST_APPEND;NUM_OF_BYTELIST_OF_NUM;join;HASH_TRANSCRIPT_READ_WORDS;
      ARITH_RULE `32+16=48`;ARITH_RULE `256 EXP 32 = 2 EXP 256`;ARITH_RULE `256 EXP 16 = 2 EXP 128`] THEN
    SIMP_TAC[MOD_LT;VAL_BOUND_256;VAL_BOUND_128;packed;CONV_RULE NUM_REDUCE_CONV packed;VAL_EQ]);;

let CANDIDATE_NOISE_WRITER_WIRE_RETURN =
  let native = SPEC_ALL CANDIDATE_NOISE_WRITER_EMIT_RETURN in
  let guard,j = dest_imp(concl native) in
  let head,args = strip_comb j in
  let s,b = dest_abs(el 2 args) in
  let wire = SPECL [`dst:int64`;`pub:int256`;`tag:int128`;s] NOISE_HANDSHAKE_WIRE_FIELDS in
  let remains = filter (fun p -> not(mem p (conjuncts(rhs(concl wire))))) (conjuncts b) in
  let post = mk_abs(s,list_mk_conj(lhs(concl wire)::remains)) in
  let goal = mk_imp(guard,list_mk_comb(head,[hd args;el 1 args;post;el 3 args])) in
  GEN_ALL(prove(goal,DISCH_TAC THEN ENSURES_POSTCONDITION_TAC (el 2 args) THEN BETA_TAC THEN CONJ_TAC THENL
    [REWRITE_TAC[NOISE_HANDSHAKE_WIRE_FIELDS] THEN MESON_TAC[];ACCEPT_TAC(MP native (ASSUME guard))]));;
