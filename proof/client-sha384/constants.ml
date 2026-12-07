(* FIPS 180-4 section 4.2.3. The table extracted from the ELF has the
   64 leading fractional cube-root bits of the first eighty primes.
   Multiplication by 2^192 removes cube roots from the comparison. *)
let SHA512_FIPS_ROUND_CONSTANTS = prove
 (`!t. t < 80 ==>
     ?n. let p = EL t (FILTER prime (list_of_seq (\i. i) 410)) in
         let f = n * 2 EXP 64 + val(sha512_fips_k t) in
         f EXP 3 <= p * 2 EXP 192 /\ p * 2 EXP 192 < (f + 1) EXP 3`,
  let numbers = (LIST_OF_SEQ_CONV THENC DEPTH_CONV BETA_CONV)
    `list_of_seq (\i:num. i) 410` in
  let sieve i tail =
    let n = mk_small_numeral i in
    let test = PRIME_CONV(mk_comb(`prime:num->bool`,n)) in
    let old = rand(lhs(concl tail)) in
    let expr = vsubst [n,`n:num`;old,`l:num list`] `FILTER prime (CONS n l)` in
    (GEN_REWRITE_CONV I [FILTER] THENC REWRITE_CONV[test;tail]) expr in
  let filtered = itlist sieve (0--409) (REWRITE_CONV[FILTER] `FILTER prime []`) in
  let primes = TRANS(AP_TERM `FILTER prime` numbers) filtered in
  let values = map dest_small_numeral (dest_list(rhs(concl primes))) in
  if length values <> 80 then failwith "Expected the first eighty primes" else
  let check prime =
    let rec whole n = if (n+1)*(n+1)*(n+1) > prime then n else whole(n+1) in
    EXISTS_TAC(mk_small_numeral(whole 0)) THEN REWRITE_TAC[LET_DEF;LET_END_DEF;sha512_fips_k;primes] THEN
    CONV_TAC (DEPTH_CONV EL_CONV) THEN REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV in
  CONV_TAC EXPAND_CASES_CONV THEN
  REPEAT CONJ_TAC THENL (map check values));;
