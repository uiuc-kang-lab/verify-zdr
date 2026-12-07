(* SHA-256, FIPS 180-4 sections 4.1.2, 4.2.2 and 6.2.2.
   msg indexes 32-bit little-endian reads of the 64-byte input block. *)
let sha256_K = new_definition
 `sha256_K = MAP (word:num->int32)
    [0x428a2f98;0x71374491;0xb5c0fbcf;0xe9b5dba5;0x3956c25b;0x59f111f1;0x923f82a4;0xab1c5ed5;
     0xd807aa98;0x12835b01;0x243185be;0x550c7dc3;0x72be5d74;0x80deb1fe;0x9bdc06a7;0xc19bf174;
     0xe49b69c1;0xefbe4786;0x0fc19dc6;0x240ca1cc;0x2de92c6f;0x4a7484aa;0x5cb0a9dc;0x76f988da;
     0x983e5152;0xa831c66d;0xb00327c8;0xbf597fc7;0xc6e00bf3;0xd5a79147;0x06ca6351;0x14292967;
     0x27b70a85;0x2e1b2138;0x4d2c6dfc;0x53380d13;0x650a7354;0x766a0abb;0x81c2c92e;0x92722c85;
     0xa2bfe8a1;0xa81a664b;0xc24b8b70;0xc76c51a3;0xd192e819;0xd6990624;0xf40e3585;0x106aa070;
     0x19a4c116;0x1e376c08;0x2748774c;0x34b0bcb5;0x391c0cb3;0x4ed8aa4a;0x5b9cca4f;0x682e6ff3;
     0x748f82ee;0x78a5636f;0x84c87814;0x8cc70208;0x90befffa;0xa4506ceb;0xbef9a3f7;0xc67178f2]`;;
let sha256_ch = new_definition
 `sha256_ch (x:int32) y z = word_xor (word_and x y) (word_and (word_not x) z)`;;
let sha256_maj = new_definition
 `sha256_maj (x:int32) y z = word_xor (word_and x y)
                               (word_xor (word_and x z) (word_and y z))`;;
let sha256_big0 = new_definition
 `sha256_big0 (x:int32) = word_xor (word_ror x 2) (word_xor (word_ror x 13) (word_ror x 22))`;;
let sha256_big1 = new_definition
 `sha256_big1 (x:int32) = word_xor (word_ror x 6) (word_xor (word_ror x 11) (word_ror x 25))`;;
let sha256_small0 = new_definition
 `sha256_small0 (x:int32) = word_xor (word_ror x 7) (word_xor (word_ror x 18) (word_ushr x 3))`;;
let sha256_small1 = new_definition
 `sha256_small1 (x:int32) = word_xor (word_ror x 17) (word_xor (word_ror x 19) (word_ushr x 10))`;;
let sha256_w = define
 `sha256_w (msg:num->int32) t =
    if t < 16 then word_bytereverse (msg t)
    else word_add (sha256_small1 (sha256_w msg (t-2)))
           (word_add (sha256_w msg (t-7))
             (word_add (sha256_small0 (sha256_w msg (t-15))) (sha256_w msg (t-16))))`;;
let sha256_step = new_definition
 `sha256_step k w ((a,b,c,d),(e,f,g,h)) =
    let t1 = word_add h (word_add (sha256_big1 e) (word_add (sha256_ch e f g) (word_add k w))) in
    let t2 = word_add (sha256_big0 a) (sha256_maj a b c) in
    ((word_add t1 t2,a,b,c),(word_add d t1,e,f,g))`;;
let sha256_work = new_recursive_definition num_RECURSION
 `(sha256_work (iv:num->int32) msg 0 = ((iv 0,iv 1,iv 2,iv 3),(iv 4,iv 5,iv 6,iv 7))) /\
  (sha256_work iv msg (SUC t) =
     sha256_step (EL t sha256_K) (sha256_w msg t) (sha256_work iv msg t))`;;
let sha256_feed = new_definition
 `sha256_feed (iv:num->int32) ((a,b,c,d),(e,f,g,h)) =
    ((word_add (iv 0) a,word_add (iv 1) b,word_add (iv 2) c,word_add (iv 3) d),
     (word_add (iv 4) e,word_add (iv 5) f,word_add (iv 6) g,word_add (iv 7) h))`;;
let sha256_compress_block = new_definition
 `sha256_compress_block iv msg = sha256_feed iv (sha256_work iv msg 64)`;;

(* Evaluate a concrete compression through the reference schedule and round equations. *)
let SHA256_COMPRESS_CONV word_defs =
  let evaluate = DEPTH_CONV (FIRST_CONV
    [EL_CONV;WORD_RED_CONV;NUM_RED_CONV;BETA_CONV;CHANGED_CONV GEN_BETA_CONV;
     CHANGED_CONV (PURE_REWRITE_CONV [COND_CLAUSES])]) in
  fun tm ->
    let fn,msg = dest_comb tm in
    if rator fn <> `sha256_compress_block` then failwith "SHA256_COMPRESS_CONV";
    let iv = rand fn in
    let word_at = ref [] in
    let state = ref (CONV_RULE (RAND_CONV (REWRITE_CONV (MAP::word_defs) THENC evaluate))
                        (INST [iv,`iv:num->int32`;msg,`msg:num->int32`] (CONJUNCT1 sha256_work))) in
    for i = 0 to 63 do
      let n = mk_small_numeral i in
      let wi = INST [n,`t:num`;msg,`msg:num->int32`] sha256_w in
      let wi = CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC REWRITE_CONV (sha256_small1::sha256_small0::(word_defs @ !word_at)) THENC evaluate)) wi in
      word_at := wi :: !word_at;
      let next = INST [iv,`iv:num->int32`;msg,`msg:num->int32`;n,`t:num`] (CONJUNCT2 sha256_work) in
      state := CONV_RULE (LAND_CONV (RAND_CONV NUM_SUC_CONV) THENC RAND_CONV
        (PURE_REWRITE_CONV [!state;wi;sha256_K;MAP] THENC DEPTH_CONV EL_CONV THENC
         REWRITE_CONV [sha256_step;LET_DEF;LET_END_DEF;sha256_big1;sha256_big0;sha256_ch;sha256_maj] THENC evaluate)) next
    done;
    (REWRITE_CONV ([sha256_compress_block;!state;sha256_feed;MAP] @ word_defs) THENC evaluate) tm;;

(* Published SHA-256 single-block example "abc", including its big-endian length.
   These are the little-endian uint32 reads of the already padded block. *)
let SHA256_COMPRESS_ABC = prove
 (`sha256_compress_block
      (\i. EL i (MAP (word:num->int32) [0x6a09e667;0xbb67ae85;0x3c6ef372;0xa54ff53a;
                                        0x510e527f;0x9b05688c;0x1f83d9ab;0x5be0cd19]))
      (\i. if i = 0 then word 0x80636261 else if i = 15 then word 0x18000000 else word 0) =
    ((word 0xba7816bf,word 0x8f01cfea,word 0x414140de,word 0x5dae2223),
     (word 0xb00361a3,word 0x96177a9c,word 0xb410ff61,word 0xf20015ad))`,
  CONV_TAC (LAND_CONV (SHA256_COMPRESS_CONV [])) THEN REFL_TAC);;
