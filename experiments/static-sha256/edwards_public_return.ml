(* Each initial state has the authentic fixed-base snapshots, the ordinary
   call ABI and an aligned return-to-observer address. *)
let edwards_observed_entry = new_definition
 `edwards_observed_entry raw s <=> edwards_public_observer s /\
    noise_writer_fixed_images s /\ read PC s=word 0xb4555c /\
    read SP s=word_add (word 0x10000000) (word 4864) /\
    read X0 s=word_add (word 0x10000000) (word 4896) /\
    read X8 s=word_add (word 0x10000000) (word 4928) /\ read X30 s=word 0x10000 /\
    read(memory :> bytes256(word_add (word 0x10000000) (word 4896))) s=raw`;;

let edwards_observed_call theorem =
  INST [`word 0x10000000:int64`,`base:int64`; `word 0x10000:int64`,`returnaddress:int64`;
        `raw:int256`,`scalar:int256`] (SPEC_ALL theorem);;

let EDWARDS_OBSERVED_STACK =
  let guard = fst(dest_imp(concl(edwards_observed_call CANDIDATE_EDWARDS_PROVIDER_PUBLIC_BYTES))) in
  prove(guard,REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_QFREE;DIMINDEX_64;aligned] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_EDWARDS_OBSERVED_ENTRY =
  let available = MP (edwards_observed_call CANDIDATE_EDWARDS_PROVIDER_ENTRY_EXISTS) EDWARDS_OBSERVED_STACK in
  let initial = `before:armstate` in
  let var,pre = dest_exists(concl available) in
  let fact = ASSUME(vsubst[initial,var]pre) in
  let stub = `word 0x10000:int64` in
  let state = `write(memory :> bytes(word 0x10000,4)) 0 before` in
  let zero = MP (SPECL[stub;`4`;`0`;initial] candidate_example_write_num)
    (prove(`4<=2 EXP 64 /\ 0<2 EXP (8*4)`,CONV_TAC NUM_REDUCE_CONV)) in
  let length_of mc = CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc) in
  let unfold = noise_writer_fixed_images::DALEK_CODE_AS_MEMORY::map length_of[candidate_snow_set_mc;candidate_memcpy_mc] in
  let separate region =
    let a,n = dest_pair region in
    let same = SPECL [a;n;stub;`4`] candidate_example_other in
    MP same(prove(fst(dest_imp(concl same)),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV)) in
  let images = map separate(dest_list noise_writer_fixed_regions) in
  let scalar = `memory :> bytes256(word_add (word 0x10000000) (word 4896))` in
  let prior = SPECL[`0`;initial] (separate `(word_add (word 0x10000000) (word 4896):int64,32)`) in
  let seed = prove(mk_eq(list_mk_icomb "read"[scalar;state],list_mk_icomb "read"[scalar;initial]),
    ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;
      VAL_READ_WBYTES;DIMINDEX_256;ARITH_RULE `256 DIV 8=32`] THEN
    ACCEPT_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE] prior)) in
  let witnessed = prove(mk_imp(concl fact,`?s. edwards_observed_entry raw s`),
    DISCH_TAC THEN EXISTS_TAC state THEN REWRITE_TAC(edwards_observed_entry::edwards_public_observer::unfold) THEN
    CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV) THEN
    REWRITE_TAC(zero::seed::images @ CONJUNCTS(REWRITE_RULE unfold fact))) in
  GEN_ALL(CHOOSE(initial,available)(MP witnessed fact));;

(* All terminal observations arise on an actual finite execution from the
   arbitrary initial state. None of the observation predicates mentions the
   predicted output when it selects a run. *)
let edwards_return_reached = new_definition
 `edwards_return_reached s t <=> RTC arm s t /\ read PC t=word 0x10000 /\ ~(?u. arm t u)`;;

let edwards_return_memory = new_definition
 `edwards_return_memory t = read(memory :> bytelist(word_add (word 0x10000000) (word 4928),32)) t`;;

let CANDIDATE_EDWARDS_OBSERVED_RETURNS =
  let native = MP (edwards_observed_call CANDIDATE_EDWARDS_PROVIDER_PUBLIC_BYTES) EDWARDS_OBSERVED_STACK in
  let frame = rand(concl native) in
  let generic = rand(snd(dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_PROVIDER_PUBLIC_BYTES)))) in
  let writes = `[(base:int64,4864);(word_add base (word 4896),64)]` in
  let same = INST[`word 0x10000000:int64`,`base:int64`;`word 0x10000:int64`,`p:int64`;`4`,`n:num`]
    (dalek_framed_read generic dalek_power_abi writes `memory :> bytes(p:int64,n)` `n:num`) in
  let separation = prove(fst(dest_conj(fst(dest_imp(concl same)))),
    REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV) in
  let stable = prove(vsubst[frame,`fr:armstate->armstate->bool`]
    `!s t. edwards_public_observer s /\ fr s t ==> edwards_public_observer t`,
    REWRITE_TAC[edwards_public_observer] THEN MESON_TAC[GEN_ALL same;separation]) in
  let run = BETA_RULE(REWRITE_RULE[ensures](MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable native))) in
  let start = SPEC `s:armstate` run in
  let pre,post = dest_imp(concl start) in
  let _,[step;terminal;_] = strip_comb post in
  let no_step = prove(mk_forall(`v:armstate`,mk_imp(mk_comb(terminal,`v:armstate`),`~(?u. arm v u)`)),
    GEN_TAC THEN BETA_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MATCH_MP_TAC EDWARDS_PUBLIC_OBSERVER_HALTS THEN ASM_REWRITE_TAC[]) in
  let endpoint = MP (SPEC `s:armstate` (MP (ISPECL[step;terminal] EDWARDS_PUBLIC_TERMINAL_RETURNS) no_step))
    (MP start(ASSUME pre)) in
  let guarantee = DISCH pre endpoint in
  let target = `edwards_observed_entry raw s ==>
    (?t. edwards_return_reached s t) /\
    (!t. edwards_return_reached s t ==>
         edwards_return_memory t = bytelist_of_num 32 (x25519_rfc7748_value raw (word 9)))` in
  let project = prove(mk_imp(concl guarantee,target),
    REWRITE_TAC[edwards_observed_entry;edwards_return_reached;edwards_return_memory] THEN
    BETA_TAC THEN MESON_TAC[EDWARDS_PUBLIC_OBSERVER_HALTS]) in
  GEN_ALL(MP project guarantee);;
