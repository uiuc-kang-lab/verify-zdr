(* Use the same little-endian byte encoding as the extracted native theorems. *)
needs "Library/words.ml";;
needs "Library/bitmatch.ml";;
loadt "common/for_hollight.ml";;
loadt "common/words2.ml";;

let RFC7748_FIXED_BASE_ORDER = prove
 (`n_25519 = 2 * 2 EXP 251 + 27742317777372353535851937790883648493`,
  REWRITE_TAC[n_25519] THEN CONV_TAC NUM_REDUCE_CONV);;

let RFC7748_FIXED_BASE_FIELD_BOUND = prove
 (`!s. rfcx25519(s,9) < 256 EXP 32`,
  GEN_TAC THEN REWRITE_TAC[rfcx25519] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p_25519` THEN
  REWRITE_TAC[PUREX25519_BOUND; p_25519] THEN CONV_TAC NUM_REDUCE_CONV);;

let RFC7748_FIXED_BASE_BYTE_EQUALITY = prove
 (`!s t. bytelist_of_num 32 (rfcx25519(s,9)) =
         bytelist_of_num 32 (rfcx25519(t,9)) <=>
         rfcx25519(s,9) = rfcx25519(t,9)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
    SIMP_TAC[NUM_OF_BYTELIST_OF_NUM; MOD_LT; RFC7748_FIXED_BASE_FIELD_BOUND];
    SIMP_TAC[]]);;

let RFC7748_FIXED_BASE_ENCODED_QUOTIENT = prove
 (`!i j. i < 2 EXP 251 /\ j < 2 EXP 251 ==>
     (bytelist_of_num 32
        (rfcx25519(num_of_bytelist(bytelist_of_num 32 (8*(2 EXP 251+i))),9)) =
      bytelist_of_num 32
        (rfcx25519(num_of_bytelist(bytelist_of_num 32 (8*(2 EXP 251+j))),9)) <=>
      (2 EXP 251+i) MOD n_25519 = (2 EXP 251+j) MOD n_25519 \/
      ((2 EXP 251+i)+(2 EXP 251+j)) MOD n_25519 = 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `8*(2 EXP 251+i) < 256 EXP 32 /\ 8*(2 EXP 251+j) < 256 EXP 32`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RFC7748_FIXED_BASE_BYTE_EQUALITY; NUM_OF_BYTELIST_OF_NUM; MOD_LT;
               RFC7748_FIXED_BASE_REMAINDERS]);;

let RFC7748_RAW_BYTE_FIXED_BASE_REMAINDERS = prove
 (`!(s:byte list) t. LENGTH s = 32 /\ LENGTH t = 32 ==>
      let i = (num_of_bytelist s MOD 2 EXP 254) DIV 8 in
      let j = (num_of_bytelist t MOD 2 EXP 254) DIV 8 in
      (bytelist_of_num 32 (rfcx25519(num_of_bytelist s,9)) =
       bytelist_of_num 32 (rfcx25519(num_of_bytelist t,9)) <=>
       (2 EXP 251+i) MOD n_25519 = (2 EXP 251+j) MOD n_25519 \/
       ((2 EXP 251+i)+(2 EXP 251+j)) MOD n_25519 = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`num_of_bytelist s`; `num_of_bytelist t`] RFC7748_RAW_FIXED_BASE_REMAINDERS) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[RFC7748_FIXED_BASE_BYTE_EQUALITY]);;

let RFC7748_FIXED_BASE_SIGN_WITNESSES = prove
 (`let n = 2 EXP 251 in let c = 27742317777372353535851937790883648493 in
    rfcx25519(8*n,9) = rfcx25519(8*(n+c),9) /\
    ~(rfcx25519(8*n,9) = rfcx25519(8*(n+1),9))`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`0`; `27742317777372353535851937790883648493`]
               RFC7748_FIXED_BASE_REMAINDERS) THEN
  MP_TAC(SPECL [`0`; `1`] RFC7748_FIXED_BASE_REMAINDERS) THEN
  REWRITE_TAC[n_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;
