(* Contiguous input blocks and the FIPS chaining state after a prefix. *)
let SHA512_BULK_ADDRESS_EQ = prove
 (`!src:int64. !i n. i<=n /\ n<2 EXP 57 ==>
    (word_add src (word(128*i))=word_add src (word(128*n)) <=> i=n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add s x=word_add s y <=> x=y:int64`] THEN
  ASM_SIMP_TAC[WORD_EQ_IMP;DIMINDEX_64;ARITH_RULE
    `i<=n /\ n<2 EXP 57 ==> 128*i<2 EXP 64 /\ 128*n<2 EXP 64`;
    ARITH_RULE `128*i=128*n <=> i=n`]);;

let sha512_bulk_word = new_definition
 `sha512_bulk_word input i = (input DIV 2 EXP(8*(128*i))) MOD 2 EXP 1024`;;

let SHA512_BULK_BLOCK_READ = prove
 (`!src i n s. i<n ==>
    read (memory :> bytes(word_add src (word(128*i)),128)) s =
      sha512_bulk_word (read (memory :> bytes(src,128*n)) s) i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sha512_bulk_word;READ_COMPONENT_COMPOSE;
    GSYM(ARITH_RULE `8*128=1024`);READ_BYTES_DIV;READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i<n ==> MIN (128*n-128*i) 128=128`]);;

let sha512_stream_state = new_recursive_definition num_RECURSION
 `(sha512_stream_state blocks initial 0 = initial) /\
  (sha512_stream_state blocks initial (SUC i) =
     sha512_fips_block (sha512_stream_state blocks initial i) (blocks i))`;;

let SHA512_TABLE_PAIR_READ = prove
 (`!a off n s. off+16<=n ==>
   read (memory :> bytes128(word_add a (word off))) s =
   word((read (memory :> bytes(a,n)) s) DIV 2 EXP (8*off)):int128`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[BYTES128_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;VAL_WORD;DIMINDEX_128;ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[READ_BYTES_DIV;
    GSYM(ARITH_RULE `2 EXP(8*16)=340282366920938463463374607431768211456`);READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `a+16<=n ==> MIN (n-a) 16=16`] THEN W(fun(_,g)->failwith("pair: "^string_of_term g)));;
let SHA512_FIPS_TABLE_UNCHANGED = prove
 (`!s t. sha512_fips_constants_at s /\
   read (memory :> bytes(word 0x2ff200,640)) t=read (memory :> bytes(word 0x2ff200,640)) s
   ==> sha512_fips_constants_at t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sha512_fips_constants_at] THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check(is_forall o concl)) THEN ASM_REWRITE_TAC[WORD_ADD] THEN
  let b=MATCH_MP(ARITH_RULE `j<40 ==> 16*j+16<=640`)(ASSUME `j<40`) in
  let rule=GEN `z:armstate` (MATCH_MP(SPECL[`word 0x2ff200:int64`;`16*j`;`640`;`z:armstate`] SHA512_TABLE_PAIR_READ)b) in
  ASM_REWRITE_TAC[rule] THEN W(fun(_,g)->failwith("table span: "^string_of_term g)));;

let SHA512_BULK_READ_INPUT = prove
 (`!src n input i s. i<n /\ read (memory :> bytes(src,128*n)) s=input ==>
    sha512_input_at (word_add src (word(128*i))) (sha512_packed_msg(sha512_bulk_word input i)) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SHA512_PACKED_INPUT THEN
  let rule=MATCH_MP(SPECL[`src:int64`;`i:num`;`n:num`;`s:armstate`] SHA512_BULK_BLOCK_READ)(ASSUME `i<n`) in
  ASM_REWRITE_TAC[rule] THEN W(fun(_,g)->failwith("contiguous block: "^string_of_term g)));;

let SHA512_BULK_IMAGE = prove
 (`!x y src n input. read memory x=read memory y /\ sha512_fips_constants_at y /\
   read (memory :> bytes(src,128*n)) y=input ==>
   sha512_fips_constants_at x /\ !j. j<n ==> sha512_input_at (word_add src (word(128*j)))
          (sha512_packed_msg(sha512_bulk_word input j)) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->
   let eq=CONJUNCT1 h in let tab=CONJUNCT1(CONJUNCT2 h) and src=CONJUNCT2(CONJUNCT2 h) in
   CONJ_TAC THENL
    [REWRITE_TAC[sha512_fips_constants_at;READ_COMPONENT_COMPOSE;eq;REWRITE_RULE[sha512_fips_constants_at;READ_COMPONENT_COMPOSE]tab];
     X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC(SPECL[`src:int64`;`n:num`;`input:num`;`j:num`;`x:armstate`] SHA512_BULK_READ_INPUT) THEN
     ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;eq;REWRITE_RULE[READ_COMPONENT_COMPOSE] src]]));;
