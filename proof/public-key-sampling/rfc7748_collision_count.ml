(* Count ordered pairs of clamped scalars with identical RFC 7748 public bytes. *)
let RFC7748_INDEX_REMAINDERS = prove
 (`!n c i j. 0 < n /\ i < n /\ j < n ==>
      ((n+i) MOD (2*n+c) = (n+j) MOD (2*n+c) \/
       ((n+i)+(n+j)) MOD (2*n+c) = 0 <=> i=j \/ i+j=c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n+i < 2*n+c /\ n+j < 2*n+c` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_ADD_CASES; MOD_LT] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let RFC7748_FIXED_BASE_BYTE_CLASSIFICATION = prove
 (`!i j. i < 2 EXP 251 /\ j < 2 EXP 251 ==>
      (bytelist_of_num 32 (rfcx25519(8*(2 EXP 251+i),9)) =
       bytelist_of_num 32 (rfcx25519(8*(2 EXP 251+j),9)) <=>
       i=j \/ i+j=27742317777372353535851937790883648493)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RFC7748_FIXED_BASE_BYTE_EQUALITY;
    RFC7748_FIXED_BASE_REMAINDERS; RFC7748_FIXED_BASE_ORDER;
    RFC7748_INDEX_REMAINDERS; ARITH_RULE `0 < 2 EXP 251`]);;

let RFC7748_REFLECTED_PAIR_SET = prove
 (`!n c:num. c<n ==>
    {(i,j) | i<n /\ j<n /\ (i=j \/ i+j=c)} =
    IMAGE (\i. (i,i)) {i | i<n} UNION IMAGE (\i. (i,c-i)) {i | i<=c}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
    IN_UNION; IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN EQ_TAC THENL
   [STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN EXISTS_TAC `a:num` THEN ASM_ARITH_TAC;
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC)) THEN ASM_ARITH_TAC]);;
let RFC7748_REFLECTED_PAIR_COUNT = prove
 (`!n k:num. 2*k+1<n ==>
   {(i,j) | i<n /\ j<n /\ (i=j \/ i+j=2*k+1)} HAS_SIZE (n+((2*k+1)+1))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RFC7748_REFLECTED_PAIR_SET] THEN
  MATCH_MP_TAC HAS_SIZE_UNION THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN SIMP_TAC[PAIR_EQ; HAS_SIZE_NUMSEG_LT];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN SIMP_TAC[PAIR_EQ; HAS_SIZE_NUMSEG_LE];
    SUBGOAL_THEN `!x:num. x<=2*k+1 ==> ~((2*k+1)-x=x)` ASSUME_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `(x:num)<=k` THEN ASM_ARITH_TAC;
      REWRITE_TAC[DISJOINT; EXTENSION; FORALL_PAIR_THM; IN_INTER; NOT_IN_EMPTY;
                  IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN ASM_MESON_TAC[]]]);;
let RFC7748_FIXED_BASE_COLLISION_COUNT = prove
 (`{(i,j) | i < 2 EXP 251 /\ j < 2 EXP 251 /\
     bytelist_of_num 32 (rfcx25519(8*(2 EXP 251+i),9)) =
     bytelist_of_num 32 (rfcx25519(8*(2 EXP 251+j),9))}
   HAS_SIZE (2 EXP 251 + 27742317777372353535851937790883648493 + 1)`,
  let reflected = SPECL [`2 EXP 251`; `13871158888686176767925968895441824246`]
                        RFC7748_REFLECTED_PAIR_COUNT in
  MP_TAC(CONV_RULE (DEPTH_CONV NUM_RED_CONV) reflected) THEN
  CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MESON_TAC[CONV_RULE (DEPTH_CONV NUM_RED_CONV) RFC7748_FIXED_BASE_BYTE_CLASSIFICATION]);;

(* The five bits discarded by clamping label 32 raw seeds in each fibre. *)
let rfc7748_seed_index = new_definition
 `rfc7748_seed_index s = (s MOD 2 EXP 254) DIV 8`;;

let rfc7748_seed_bits = new_definition
 `rfc7748_seed_bits s = 8 * (s DIV 2 EXP 254) + s MOD 8`;;

let rfc7748_seed_from_index = new_definition
 `rfc7748_seed_from_index i b = (b DIV 8) * 2 EXP 254 + 8*i + b MOD 8`;;

let RFC7748_SEED_DIGIT_VALUES = prove
 (`!h i l. h<4 /\ i<2 EXP 251 /\ l<8 ==>
    let s = h*2 EXP 254 + (8*i+l) in
    s<2 EXP 256 /\ rfc7748_seed_index s=i /\ rfc7748_seed_bits s=8*h+l /\
    rfc7748_seed_from_index i (8*h+l)=s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `8*i+l < 2 EXP 254` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(h*2 EXP 254+(8*i+l)) MOD 8 = l` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `h*2 EXP 254+(8*i+l)=8*(h*2 EXP 251+i)+l`] THEN
    ASM_SIMP_TAC[MOD_MULT_ADD; MOD_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[rfc7748_seed_index; rfc7748_seed_bits; rfc7748_seed_from_index;
    MOD_MULT_ADD; DIV_MULT_ADD; MOD_LT; DIV_LT; ARITH_RULE `~(2 EXP 254=0)`;
    ARITH_RULE `~(8=0)`; ADD_CLAUSES; ADD_ASSOC] THEN ASM_ARITH_TAC);;

let RFC7748_SEED_INDEX_INVERSES = prove
 (`(!s. s<2 EXP 256 ==>
        rfc7748_seed_index s < 2 EXP 251 /\ rfc7748_seed_bits s < 32 /\
        rfc7748_seed_from_index (rfc7748_seed_index s) (rfc7748_seed_bits s) = s) /\
   (!i b. i<2 EXP 251 /\ b<32 ==>
        rfc7748_seed_from_index i b < 2 EXP 256 /\
        rfc7748_seed_index (rfc7748_seed_from_index i b) = i /\
        rfc7748_seed_bits (rfc7748_seed_from_index i b) = b)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `s DIV 2 EXP 254 < 4 /\ (s MOD 2 EXP 254) DIV 8 < 2 EXP 251 /\
                  (s MOD 2 EXP 254) MOD 8 < 8` STRIP_ASSUME_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; ARITH_RULE `~(8=0)`; ARITH_RULE `~(2 EXP 254=0)`] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`s DIV 2 EXP 254`; `(s MOD 2 EXP 254) DIV 8`; `(s MOD 2 EXP 254) MOD 8`]
                 RFC7748_SEED_DIGIT_VALUES) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; DIVISION_SIMP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `b DIV 8 < 4 /\ b MOD 8 < 8` STRIP_ASSUME_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; ARITH_RULE `~(8=0)`] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`b DIV 8`; `i:num`; `b MOD 8`] RFC7748_SEED_DIGIT_VALUES) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; DIVISION_SIMP] THEN MESON_TAC[]]);;

let RFC7748_SEED_INDEX_FIBRE = prove
 (`!i. i<2 EXP 251 ==> {s | s<2 EXP 256 /\ rfc7748_seed_index s=i} HAS_SIZE 32`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{s | s<2 EXP 256 /\ rfc7748_seed_index s=i} =
          IMAGE (rfc7748_seed_from_index i) {b | b<32}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RFC7748_SEED_INDEX_INVERSES];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[RFC7748_SEED_INDEX_INVERSES];
      MATCH_ACCEPT_TAC (SPEC `32` HAS_SIZE_NUMSEG_LT)]]);;

let RFC7748_COUNT_DISJOINT_FIBRES = prove
 (`!(s:A->bool) (f:A->B) t m n.
    (!x. x IN s ==> f x IN t) /\ t HAS_SIZE m /\
    (!y. y IN t ==> {x | x IN s /\ f x=y} HAS_SIZE n) ==> s HAS_SIZE (m*n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s:A->bool = UNIONS {(\y:B. {x | x IN s /\ (f:A->B) x=y}) y | y IN t}`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_UNIONS THEN ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let RFC7748_SEED_PAIR_FIBRE = prove
 (`!p i j. i<2 EXP 251 /\ j<2 EXP 251 /\ p(i,j) ==>
    {x | x IN {(s,t) | s<2 EXP 256 /\ t<2 EXP 256 /\
                          p(rfc7748_seed_index s,rfc7748_seed_index t)} /\
          (rfc7748_seed_index(FST x),rfc7748_seed_index(SND x))=(i,j)} HAS_SIZE (32*32)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN {(s,t) | s<2 EXP 256 /\ t<2 EXP 256 /\
                          p(rfc7748_seed_index s,rfc7748_seed_index t)} /\
          (rfc7748_seed_index(FST x),rfc7748_seed_index(SND x))=(i,j)} =
    {s | s<2 EXP 256 /\ rfc7748_seed_index s=i} CROSS
    {t | t<2 EXP 256 /\ rfc7748_seed_index t=j}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_ELIM_PAIR_THM;
     IN_CROSS; PAIR_EQ; FST; SND] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HAS_SIZE_CROSS THEN ASM_SIMP_TAC[RFC7748_SEED_INDEX_FIBRE]]);;

let RFC7748_SEED_PAIR_EVENT_COUNT = prove
 (`!p m. {(i,j) | i<2 EXP 251 /\ j<2 EXP 251 /\ p(i,j)} HAS_SIZE m ==>
    {(s,t) | s<2 EXP 256 /\ t<2 EXP 256 /\
             p(rfc7748_seed_index s,rfc7748_seed_index t)} HAS_SIZE (m * (32*32))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (INST_TYPE [`:num#num`,`:B`] RFC7748_COUNT_DISJOINT_FIBRES) THEN
  MAP_EVERY EXISTS_TAC [`\x:num#num. (rfc7748_seed_index(FST x),rfc7748_seed_index(SND x))`;
                         `{(i,j) | i<2 EXP 251 /\ j<2 EXP 251 /\ p(i,j)}`] THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; FST; SND] THEN
  CONJ_TAC THENL [MESON_TAC[RFC7748_SEED_INDEX_INVERSES];
                  SIMP_TAC[RFC7748_SEED_PAIR_FIBRE]]);;

let RFC7748_RAW_PUBLIC_BYTE_COLLISION_COUNT = prove
 (`{(s,t) | s<2 EXP 256 /\ t<2 EXP 256 /\
    bytelist_of_num 32 (rfcx25519(s,9)) = bytelist_of_num 32 (rfcx25519(t,9))}
   HAS_SIZE ((2 EXP 251 + 27742317777372353535851937790883648493 + 1) * (32*32))`,
  let public = `\x:num#num.
     bytelist_of_num 32 (rfcx25519(8*(2 EXP 251+FST x),9)) =
     bytelist_of_num 32 (rfcx25519(8*(2 EXP 251+SND x),9))` in
  let lift = BETA_RULE (SPEC public RFC7748_SEED_PAIR_EVENT_COUNT) in
  MP_TAC(MATCH_MP (REWRITE_RULE[FST; SND] (SPEC_ALL lift)) RFC7748_FIXED_BASE_COLLISION_COUNT) THEN
  REWRITE_TAC[rfc7748_seed_index; GSYM RFC7748_FIXED_BASE_INPUT_INDEX]);;

let RFC7748_RAW_SEED_ENCODING = prove
 (`(!s. s<2 EXP 256 ==> LENGTH(bytelist_of_num 32 s)=32 /\
          num_of_bytelist(bytelist_of_num 32 s)=s) /\
   (!bs:byte list. LENGTH bs=32 ==> num_of_bytelist bs < 2 EXP 256 /\
          bytelist_of_num 32 (num_of_bytelist bs)=bs)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[LENGTH_BYTELIST_OF_NUM];
    ASM_SIMP_TAC[NUM_OF_BYTELIST_OF_NUM; MOD_LT; ARITH_RULE `256 EXP 32=2 EXP 256`];
    MP_TAC(SPEC `bs:byte list` NUM_OF_BYTELIST_BOUND) THEN
    ASM_REWRITE_TAC[ARITH_RULE `256 EXP 32=2 EXP 256`];
    ASM_MESON_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;

let RFC7748_SEED_BYTELIST_EVENT_COUNT = prove
 (`!p m. {(s,t) | s<2 EXP 256 /\ t<2 EXP 256 /\ p(s,t)} HAS_SIZE m ==>
    {(a,b) | LENGTH a=32 /\ LENGTH b=32 /\ p(num_of_bytelist a,num_of_bytelist b)} HAS_SIZE m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{(a,b) | LENGTH a=32 /\ LENGTH b=32 /\ p(num_of_bytelist a,num_of_bytelist b)} =
      IMAGE (\x:num#num. (bytelist_of_num 32 (FST x),bytelist_of_num 32 (SND x)))
        {(s,t) | s<2 EXP 256 /\ t<2 EXP 256 /\ p(s,t)}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM;
                FST; SND; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:byte list`; `b:byte list`] THEN EQ_TAC THENL
     [STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`num_of_bytelist a`; `num_of_bytelist b`] THEN
      ASM_MESON_TAC[RFC7748_RAW_SEED_ENCODING];
      MESON_TAC[RFC7748_RAW_SEED_ENCODING]];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
       FST; SND; PAIR_EQ] THEN MESON_TAC[RFC7748_RAW_SEED_ENCODING]]);;

let RFC7748_TWO_DRAW_BYTE_COLLISION_COUNT = prove
 (`{(a,b) | LENGTH a=32 /\ LENGTH b=32 /\
    bytelist_of_num 32 (rfcx25519(num_of_bytelist a,9)) =
    bytelist_of_num 32 (rfcx25519(num_of_bytelist b,9))}
   HAS_SIZE ((2 EXP 251 + 27742317777372353535851937790883648493 + 1) * (32*32))`,
  let event = `\x:num#num. bytelist_of_num 32 (rfcx25519(FST x,9)) =
                           bytelist_of_num 32 (rfcx25519(SND x,9))` in
  MATCH_ACCEPT_TAC(MATCH_MP (REWRITE_RULE[FST; SND] (SPEC_ALL(BETA_RULE(SPEC event
      RFC7748_SEED_BYTELIST_EVENT_COUNT)))) RFC7748_RAW_PUBLIC_BYTE_COLLISION_COUNT));;

let RFC7748_TWO_DRAW_BYTE_SAMPLE_SPACE = prove
 (`{(a:byte list,b:byte list) | LENGTH a=32 /\ LENGTH b=32}
   HAS_SIZE (2 EXP 256 * 2 EXP 256)`,
  MATCH_MP_TAC(REWRITE_RULE[] (BETA_RULE(SPEC `\x:num#num. T` RFC7748_SEED_BYTELIST_EVENT_COUNT))) THEN
  MP_TAC(ISPECL [`{s:num | s<2 EXP 256}`; `{t:num | t<2 EXP 256}`;
                 `2 EXP 256`; `2 EXP 256`] HAS_SIZE_CROSS) THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT; CROSS; IN_ELIM_THM]);;

let RFC7748_TWO_DRAW_BYTE_COLLISION_PROBABILITY = prove
 (`&(CARD {(a,b) | LENGTH a=32 /\ LENGTH b=32 /\
     bytelist_of_num 32 (rfcx25519(num_of_bytelist a,9)) =
     bytelist_of_num 32 (rfcx25519(num_of_bytelist b,9))}) /
   &(CARD {(a:byte list,b:byte list) | LENGTH a=32 /\ LENGTH b=32}) =
   &(2 EXP 251 + 27742317777372353535851937790883648493 + 1) / &((2 EXP 251) EXP 2)`,
  REWRITE_TAC[CONJUNCT2(REWRITE_RULE[HAS_SIZE] RFC7748_TWO_DRAW_BYTE_COLLISION_COUNT);
              CONJUNCT2(REWRITE_RULE[HAS_SIZE] RFC7748_TWO_DRAW_BYTE_SAMPLE_SPACE)] THEN
  CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC REAL_RAT_REDUCE_CONV);;
