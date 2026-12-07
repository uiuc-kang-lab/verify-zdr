(* The checker authenticates these 80 little-endian words against the first
   64 fractional cube-root bits of the first 80 primes in FIPS 180-4. *)
let sha512_fips_k =
  let bytes = load_file(Sys.getenv "ZDR_CLIENT_SHA512_CONSTANTS") in
  if Bytes.length bytes <> 640 then failwith "SHA-512 round constant table length";
  let value i = let acc = ref (Num.num_of_int 0) in
    for j=7 downto 0 do
      acc := !acc */ Num.num_of_int 256 +/ Num.num_of_int(Char.code(Bytes.get bytes (8*i+j)))
    done; mk_numeral !acc in
  new_definition(vsubst [mk_list(map value (0--79),`:num`),`constants:num list`]
    `sha512_fips_k i = word(EL i constants):int64`);;

let sha512_state_at = new_definition
 `sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) s <=>
    read (memory :> bytes128 ctx) s = sha512_pair a b /\
    read (memory :> bytes128(word_add ctx (word 16))) s = sha512_pair c d /\
    read (memory :> bytes128(word_add ctx (word 32))) s = sha512_pair e f /\
    read (memory :> bytes128(word_add ctx (word 48))) s = sha512_pair g h`;;
let sha512_input_at = new_definition
 `sha512_input_at src (msg:num->int64) s <=> !j. j<8 ==>
   read (memory :> bytes128(word_add src (word(16*j)))) s =
     sha512_pair (word_bytereverse(msg(2*j))) (word_bytereverse(msg(2*j+1)))`;;
let sha512_fips_constants_at = new_definition
 `sha512_fips_constants_at s <=> !j. j<40 ==>
   read (memory :> bytes128(word (0x2ff200+16*j))) s =
     sha512_pair (sha512_fips_k (2*j)) (sha512_fips_k (2*j+1))`;;
let sha512_feed_forward = new_definition
 `sha512_feed_forward ((a,b,c,d),(e,f,g,h)) ((p,q,r,t),(u,v,w,x)) =
    ((word_add a p,word_add b q,word_add c r,word_add d t),
     (word_add e u,word_add f v,word_add g w,word_add h x))`;;
let sha512_fips_block = new_definition
 `sha512_fips_block initial msg =
     sha512_feed_forward initial (sha512_pair_work sha512_fips_k msg initial 40)`;;

let sha512_hw_slice name offset length =
  let _,mc,exec = mk_sublist_of_mc name client_sha512_hardware_mc
    (mk_small_numeral offset,mk_small_numeral length) sha512_hardware_size in
  mc,exec,ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_hardware_mc mc offset;;
let sha512_hw_entry_mc,SHA512_HW_ENTRY_EXEC,SHA512_HW_ENTRY_LOADED =
  sha512_hw_slice "sha512_hw_entry" 0 96;;
let sha512_hw_feed_mc,SHA512_HW_FEED_EXEC,SHA512_HW_FEED_LOADED =
  sha512_hw_slice "sha512_hw_feed" 1984 32;;

let SHA512_HW_FEED_RETURN = prove
 (`!pc ctx sp lr initial final.
    aligned 16 sp /\ nonoverlapping (ctx,64) (word pc,32) /\ nonoverlapping (ctx,64) (sp,16)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_hw_feed /\ read PC s = word pc /\
         read X0 s = ctx /\ read X2 s = word 0 /\ read X30 s = lr /\ read SP s = sp /\
         sha512_registers Q26 Q27 Q28 Q29 initial s /\ sha512_registers Q0 Q1 Q2 Q3 final s)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 16) /\
         sha512_state_at ctx (sha512_feed_forward initial final) s)
    (MAYCHANGE [PC;SP;X29] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
     MAYCHANGE [memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_registers;sha512_state_at;sha512_feed_forward] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SHA512_HW_FEED_EXEC (1--8) THEN
  REWRITE_TAC[SHA512_PAIR_VIEWS;GSYM sha512_pair;WORD_ADD_SYM]);;

let SHA512_HW_REV_PAIR = prove
 (`!a b. usimd8 (\x. word_join (word_subword x (0,8):byte) (word_subword x (8,8):byte):int16)
   (usimd4 (\x. word_join (word_subword x (0,16):int16) (word_subword x (16,16):int16):int32)
    (usimd2 (\x. word_join (word_subword x (0,32):int32) (word_subword x (32,32):int32):int64)
     (sha512_pair a b))) = sha512_pair (word_bytereverse a) (word_bytereverse b)`,
  REWRITE_TAC[usimd8;usimd4;usimd2;sha512_pair;DIMINDEX_64;DIMINDEX_32;DIMINDEX_16] THEN
  CONV_TAC WORD_BLAST);;

let SHA512_HW_INPUT_ENTRY = prove
 (`!pc ctx src sp lr initial msg.
    pc=0x45e2c0 /\ aligned 16 sp /\ nonoverlapping (sp,16) (word pc,96) /\
    nonoverlapping (sp,16) (ctx,64) /\ nonoverlapping (sp,16) (src,128) /\
    nonoverlapping (sp,16) (word 0x2ff200,640)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_hw_entry /\ read PC s = word pc /\
         read X0 s = ctx /\ read X1 s = src /\ read X2 s = word 1 /\
         read X30 s = lr /\ read SP s = word_add sp (word 16) /\
         sha512_state_at ctx initial s /\ sha512_input_at src msg s /\ sha512_fips_constants_at s)
    (\s. read PC s = word(pc+96) /\ read X0 s = ctx /\ read X1 s = src /\
         read X2 s = word 0 /\ read X3 s = word 0x2ff210 /\ read X30 s = lr /\ read SP s = sp /\
         sha512_registers Q0 Q1 Q2 Q3 initial s /\ sha512_registers Q26 Q27 Q28 Q29 initial s /\
         read Q24 s = sha512_pair (sha512_fips_k 0) (sha512_fips_k 1) /\
         read Q16 s = sha512_pair (msg 0) (msg 1) /\ read Q17 s = sha512_pair (msg 2) (msg 3) /\
         read Q18 s = sha512_pair (msg 4) (msg 5) /\ read Q19 s = sha512_pair (msg 6) (msg 7) /\
         read Q20 s = sha512_pair (msg 8) (msg 9) /\ read Q21 s = sha512_pair (msg 10) (msg 11) /\
         read Q22 s = sha512_pair (msg 12) (msg 13) /\ read Q23 s = sha512_pair (msg 14) (msg 15))
    (MAYCHANGE [PC;SP;X1;X2;X3;X4;X29] ,,
     MAYCHANGE [Q0;Q1;Q2;Q3;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q26;Q27;Q28;Q29] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,16)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_registers;sha512_state_at;sha512_input_at;sha512_fips_constants_at;
              SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
  STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN
  REPEAT (FIRST_X_ASSUM (fun th ->
    let v,b=dest_forall(concl th) in let bound=dest_small_numeral(rand(fst(dest_imp b))) in
    MAP_EVERY (fun i -> ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] (CONV_RULE NUM_REDUCE_CONV
      (SPEC(mk_small_numeral i) th)))) (0--(if bound=8 then 7 else 0)))) THEN
  ARM_STEPS_TAC SHA512_HW_ENTRY_EXEC (1--7) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X3`
    then ASSUME_TAC(CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
      (REWRITE_RULE[CONJUNCT1 h] th)) else failwith "expected linked K table") THEN
  ARM_STEPS_TAC SHA512_HW_ENTRY_EXEC (8--24) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[SHA512_HW_REV_PAIR;WORD_BYTEREVERSE_BYTEREVERSE] THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[sha512_pair] THEN CONV_TAC WORD_BLAST));;
