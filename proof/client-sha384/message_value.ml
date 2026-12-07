let SHA384_UPDATE_SPLIT_INPUT = prove
 (`!src n input s. read (memory :> bytes(src,n)) s = input
    ==> read (memory :> bytes(src,128*(n DIV 128))) s = input MOD 2 EXP (8*(128*(n DIV 128))) /\
        read (memory :> bytes(word_add src (word(128*(n DIV 128))),n MOD 128)) s =
          input DIV 2 EXP (8*(128*(n DIV 128)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_MOD;READ_BYTES_DIV] THEN
  SUBGOAL_THEN `MIN n (128*(n DIV 128)) = 128*(n DIV 128) /\ n - 128*(n DIV 128) = n MOD 128`
    STRIP_ASSUME_TAC THENL
    [MP_TAC(SPECL [`n:num`;`128`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC;
     ASM_REWRITE_TAC[]]);;

let SHA384_UPDATE_BLOCK_COUNT = prove
 (`!n. 128<=n /\ n<2 EXP 64 ==>
       0<n DIV 128 /\ n DIV 128<2 EXP 57 /\ 128*(n DIV 128)<=n /\
       n-n MOD 128=128*(n DIV 128) /\ n MOD 128<128`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL[`n:num`;`128`] DIVISION) THEN
  REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC);;

let SHA384_UPDATE_NONOVERLAPPING_SLICE = prove
 (`!p plen src n off len. nonoverlapping ((p:int64),plen) (src,n) /\ off+len<=n ==>
    nonoverlapping (p,plen) (word_add src (word off),len)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REWRITE_TAC[NOT_EXISTS_THM;DE_MORGAN_THM] THEN
  MESON_TAC[ARITH_RULE `j<len /\ off+len<=n ==> off+j<n`]);;
let SHA384_MESSAGE_PARTS = prove
 (`!msg:byte list. !a b. LENGTH msg=a+b ==>
   APPEND (bytelist_of_num a (num_of_bytelist msg))
          (bytelist_of_num b (num_of_bytelist msg DIV (256 EXP a))) = msg /\
   num_of_bytelist (bytelist_of_num b (num_of_bytelist msg DIV (256 EXP a))) =
      num_of_bytelist msg DIV (256 EXP a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `num_of_bytelist msg DIV (256 EXP a) < 256 EXP b` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ;EXP_EQ_0;ARITH_EQ] THEN MP_TAC(SPEC `msg:byte list` NUM_OF_BYTELIST_BOUND) THEN
    ASM_REWRITE_TAC[EXP_ADD;MULT_SYM];ALL_TAC] THEN
  ASM_SIMP_TAC[NUM_OF_BYTELIST_OF_NUM_EQ] THEN
  let both=`APPEND (bytelist_of_num a (num_of_bytelist msg)) (bytelist_of_num b (num_of_bytelist msg DIV (256 EXP a)))` in
  MP_TAC(SPEC both BYTELIST_OF_NUM_OF_BYTELIST) THEN
  REWRITE_TAC[LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;SHA384_SHORT_APPEND;EXP_MULT;ARITH_RULE `2 EXP 8=256`] THEN
  ASM_SIMP_TAC[NUM_OF_BYTELIST_OF_NUM_EQ;NUM_OF_BYTELIST_OF_NUM;MOD_LT] THEN
  MP_TAC(SPECL[`num_of_bytelist msg`;`256 EXP a`] DIVISION) THEN
  SIMP_TAC[EXP_EQ_0;ARITH_EQ] THEN DISCH_THEN(fun d->
    REWRITE_TAC[GSYM(ASSUME `LENGTH(msg:byte list)=a+b`);
                MATCH_MP(ARITH_RULE `n=q*k+r ==> r+k*q=n`) (CONJUNCT1 d);BYTELIST_OF_NUM_OF_BYTELIST]) THEN DISCH_THEN(ACCEPT_TAC o SYM));;
let sha384_message_prefix = new_definition
 `sha384_message_prefix (msg:byte list) =
    bytelist_of_num (128*(LENGTH msg DIV 128)) (num_of_bytelist msg)`;;

let sha384_message_tail = new_definition
 `sha384_message_tail (msg:byte list) =
    bytelist_of_num (LENGTH msg MOD 128)
      (num_of_bytelist msg DIV 256 EXP (128*(LENGTH msg DIV 128)))`;;

let SHA384_MESSAGE_SPLIT = prove
 (`!msg:byte list.
     APPEND (sha384_message_prefix msg) (sha384_message_tail msg)=msg /\
     LENGTH(sha384_message_prefix msg)=128*(LENGTH msg DIV 128) /\
     LENGTH(sha384_message_tail msg)=LENGTH msg MOD 128 /\
     num_of_bytelist(sha384_message_tail msg)=num_of_bytelist msg DIV 2 EXP(8*(128*(LENGTH msg DIV 128)))`,
  GEN_TAC THEN REWRITE_TAC[sha384_message_prefix;sha384_message_tail;LENGTH_BYTELIST_OF_NUM;REWRITE_RULE[ARITH_RULE `2 EXP 8=256`](SPECL[`2`;`8`;`k:num`]EXP_MULT)] THEN
  MATCH_MP_TAC SHA384_MESSAGE_PARTS THEN MP_TAC(SPECL[`LENGTH(msg:byte list)`;`128`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC);;

let sha384_message_state = new_definition
 `sha384_message_state (msg:byte list) =
    sha512_stream_state (\i. sha512_packed_msg(sha512_bulk_word (num_of_bytelist(sha384_message_prefix msg)) i))
                        sha384_initial_state (LENGTH msg DIV 128)`;;

let sha384_message_context = new_definition
 `sha384_message_context ctx (msg:byte list) s <=>
    sha512_state_at ctx (sha384_message_state msg) s /\
    read (memory :> bytes64(word_add ctx (word 64))) s=word(8*LENGTH msg) /\
    read (memory :> bytes64(word_add ctx (word 72))) s=word((8*LENGTH msg) DIV 2 EXP 64) /\
    read (memory :> bytes(word_add ctx (word 80),LENGTH(sha384_message_tail msg))) s=num_of_bytelist(sha384_message_tail msg) /\
    read (memory :> bytes32(word_add ctx (word 208))) s=word(LENGTH(sha384_message_tail msg)) /\
    read (memory :> bytes32(word_add ctx (word 212))) s=word 48`;;

let SHA384_SHORT_MESSAGE_CONTEXT = prove
 (`!ctx msg s. LENGTH msg<128 ==> (sha384_message_context ctx msg s <=> sha384_short_context ctx msg s)`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `sha384_message_tail msg=msg` ASSUME_TAC THENL
   [ASM_SIMP_TAC[sha384_message_tail;DIV_LT;MOD_LT;MULT_CLAUSES;EXP;DIV_1;BYTELIST_OF_NUM_OF_BYTELIST];ALL_TAC] THEN
  ASM_SIMP_TAC[sha384_message_context;sha384_message_state;sha384_short_context;DIV_LT;sha512_stream_state]);;
let SHA384_READ_MESSAGE_PARTS = prove
 (`!buf msg s. bytes_loaded s buf msg ==>
    read (memory :> bytes(buf,128*(LENGTH msg DIV 128))) s=num_of_bytelist(sha384_message_prefix msg) /\
    read (memory :> bytes(word_add buf (word(LENGTH msg-LENGTH msg MOD 128)),LENGTH msg MOD 128)) s=
      num_of_bytelist(sha384_message_tail msg)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes_loaded;READ_BYTELIST_EQ_BYTES] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHA384_UPDATE_SPLIT_INPUT) THEN
  MP_TAC(SPEC `msg:byte list` SHA384_MESSAGE_SPLIT) THEN
  SUBGOAL_THEN `LENGTH(msg:byte list)-LENGTH msg MOD 128=128*(LENGTH msg DIV 128)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`LENGTH(msg:byte list)`;`128`]DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC;ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[sha384_message_prefix;NUM_OF_BYTELIST_OF_NUM;
    REWRITE_RULE[ARITH_RULE `2 EXP 8=256`](SPECL[`2`;`8`;`k:num`]EXP_MULT)]);;
let CLIENT_SHA384_INIT_MESSAGE_CONTEXT =
  let empty=REWRITE_RULE[LENGTH;ARITH] (SPECL[`ctx:int64`;`[]:byte list`;`s:armstate`] SHA384_SHORT_MESSAGE_CONTEXT) in
  REWRITE_RULE[GSYM empty] CLIENT_SHA384_INIT_SHORT_CONTEXT;;
