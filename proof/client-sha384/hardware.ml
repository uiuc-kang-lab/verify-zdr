(* SHA-384 uses the SHA-512 schedule and compression rounds, FIPS 180-4
   sections 4.1.3 and 6.4.2, with the distinct IV and digest width. *)
let sha512_sigma0 = new_definition
 `sha512_sigma0 (a:int64) = word_xor (word_ror a 28)
     (word_xor (word_ror a 34) (word_ror a 39))`;;
let sha512_sigma1 = new_definition
 `sha512_sigma1 (e:int64) = word_xor (word_ror e 14)
     (word_xor (word_ror e 18) (word_ror e 41))`;;
let sha512_ch_word = new_definition
 `sha512_ch_word (x:int64) y z = word_xor (word_and x y) (word_and (word_not x) z)`;;
let sha512_maj_word = new_definition
 `sha512_maj_word (x:int64) y z =
    word_xor (word_and x y) (word_xor (word_and x z) (word_and y z))`;;
let sha512_round_spec = new_definition
 `sha512_round_spec k w ((a,b,c,d),(e,f,g,h)) =
    let t1 = word_add h (word_add (sha512_sigma1 e)
                  (word_add (sha512_ch_word e f g) (word_add k w))) in
    let t2 = word_add (sha512_sigma0 a) (sha512_maj_word a b c) in
    ((word_add t1 t2,a,b,c),(word_add d t1,e,f,g))`;;

let sha512_small0 = new_definition
 `sha512_small0 (x:int64) = word_xor (word_ror x 1)
      (word_xor (word_ror x 8) (word_ushr x 7))`;;
let sha512_small1 = new_definition
 `sha512_small1 (x:int64) = word_xor (word_ror x 19)
      (word_xor (word_ror x 61) (word_ushr x 6))`;;
let sha512_schedule_spec = new_definition
 `sha512_schedule_spec a b c d =
      word_add (sha512_small1 d) (word_add c (word_add (sha512_small0 b) a))`;;

let sha512_pair = new_definition
 `sha512_pair (a:int64) (b:int64) = (word_join b a:int128)`;;
let sha512_registers = new_definition
 `sha512_registers ab cd ef gh ((a,b,c,d),(e,f,g,h)) s <=>
    read ab s = sha512_pair a b /\ read cd s = sha512_pair c d /\
    read ef s = sha512_pair e f /\ read gh s = sha512_pair g h`;;

let SHA512_PAIR_VIEWS = prove
 (`(!a b. (word_subword (sha512_pair a b) (0,64):int64) = a) /\
   (!a b. (word_subword (sha512_pair a b) (64,64):int64) = b) /\
   (!a b. (word_subword (sha512_pair a b) (71,57):57 word) = word_subword b (7,57)) /\
   (!a b. (word_subword (sha512_pair a b) (7,57):57 word) = word_subword a (7,57)) /\
   (!a b. (word_subword (sha512_pair a b) (70,58):58 word) = word_subword b (6,58)) /\
   (!a b. (word_subword (sha512_pair a b) (6,58):58 word) = word_subword a (6,58)) /\
   (!a b c d. word_subword
      (word_join (sha512_pair c d) (sha512_pair a b):256 word) (64,128) = sha512_pair b c) /\
   (!a:int64. word_join (word 0:7 word) (word_subword a (7,57):57 word) = word_ushr a 7) /\
   (!a:int64. word_join (word 0:6 word) (word_subword a (6,58):58 word) = word_ushr a 6)`,
  REWRITE_TAC[sha512_pair] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let SHA512_ADD_PAIR = prove
 (`!a b c d. simd2 word_add (sha512_pair a b) (sha512_pair c d) =
             sha512_pair (word_add a c) (word_add b d)`,
  REWRITE_TAC[simd2;DIMINDEX_64;SHA512_PAIR_VIEWS;GSYM sha512_pair]);;

let sha512_xor_ac = WORD_BITWISE_RULE
 `word_xor x y = word_xor y x /\
  word_xor (word_xor x y) z = word_xor x (word_xor y z) /\
  word_xor x (word_xor y z) = word_xor y (word_xor x z)`;;


let client_sha512_hardware_mc = define_word_list "client_sha512_hardware_mc"
  (term_of_bytes (load_file(Sys.getenv "ZDR_CLIENT_SHA512_HARDWARE")));;

(* The first 32 pairs extend the schedule. Pairs 32 through 39 use the last
   sixteen schedule words and prefetch the next input. The final pair rewinds
   the constant pointer. Every slice is derived from the complete function. *)
let sha512_schedule_pair_statement =
 `!pc kp next state k0 k1
         w0 w1 w2 w3 w8 w9 w10 w11 w14 w15.
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) code /\ read PC s = word pc /\
       read X3 s = kp /\ read (memory :> bytes128 kp) s = next /\
       sha512_registers ab cd ef gh state s /\
       read kw s = sha512_pair k0 k1 /\ read msg s = sha512_pair w0 w1 /\
       read m2 s = sha512_pair w2 w3 /\ read m8 s = sha512_pair w8 w9 /\
       read m10 s = sha512_pair w10 w11 /\ read m14 s = sha512_pair w14 w15)
    (\s. read PC s = word(pc+48) /\ read X3 s = word_add kp (word 16) /\ read knext s = next /\
       sha512_registers gh ab tmp ef
         (sha512_round_spec k1 w1 (sha512_round_spec k0 w0 state)) s /\
       read msg s = sha512_pair (sha512_schedule_spec w0 w1 w9 w14)
                                (sha512_schedule_spec w1 w2 w10 w15))
    (MAYCHANGE [PC;X3] ,, MAYCHANGE [gh;tmp;Q5;Q6;Q7;msg;kw;knext] ,, MAYCHANGE [events])`;;
let sha512_prefetch_pair_statement =
 `!pc kp next src state k0 k1 w0 w1.
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) code /\ read PC s = word pc /\
       read X1 s = src /\ read X3 s = kp /\ read (memory :> bytes128 kp) s = next /\
       sha512_registers ab cd ef gh state s /\
       read kw s = sha512_pair k0 k1 /\ read msg s = sha512_pair w0 w1)
    (\s. read PC s = word(pc+44) /\ read X1 s = word_add src (word 16) /\ read X3 s = word_add kp (word 16) /\ read knext s = next /\
       sha512_registers gh ab tmp ef
         (sha512_round_spec k1 w1 (sha512_round_spec k0 w0 state)) s)
    (MAYCHANGE [PC;X1;X3] ,, MAYCHANGE [gh;tmp;Q5;Q6;Q7;msg;kw;knext] ,, MAYCHANGE [events])`;;
let sha512_last_pair_statement =
 `!pc kp src state k0 k1 w0 w1.
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) code /\ read PC s = word pc /\
       read X1 s = src /\ read X3 s = kp /\
       sha512_registers ab cd ef gh state s /\
       read kw s = sha512_pair k0 k1 /\ read msg s = sha512_pair w0 w1)
    (\s. read PC s = word(pc+44) /\ read X1 s = word_add src (word 16) /\ read X3 s = word_sub kp (word 640) /\
       sha512_registers gh ab tmp ef
         (sha512_round_spec k1 w1 (sha512_round_spec k0 w0 state)) s)
    (MAYCHANGE [PC;X1;X3] ,, MAYCHANGE [gh;tmp;Q5;Q6;Q7;msg;kw] ,, MAYCHANGE [events])`;;

let sha512_hardware_size = CONV_RULE (RAND_CONV LENGTH_CONV)
  (AP_TERM `LENGTH:(byte list)->num` client_sha512_hardware_mc);;

let sha512_prove_pair i =
  let length = if i < 32 then 48 else 44 in
  let offset = 96 + min 32 i * 48 + max 0 (i-32) * 44 in
  let _,mc,exec = mk_sublist_of_mc ("sha512_round_pair_" ^ string_of_int i)
    client_sha512_hardware_mc (mk_small_numeral offset,mk_small_numeral length) sha512_hardware_size in
  let rec lanes i (a,b,c,d,e) =
    if i = 0 then a,b,c,d,e else lanes (i-1) (d,a,e,c,b) in
  let a,b,c,d,e = lanes i (0,1,2,3,4) in
  let q = type_of `Q0` in
  let role (name,r) = mk_const("Q" ^ string_of_int r,[]),mk_var(name,q) in
  let m j = 16 + (i+j) mod 8 in
  let roles = map role ["ab",a;"cd",b;"ef",c;"gh",d;"tmp",e;"msg",m 0;"m2",m 1;
                        "m8",m 4;"m10",m 5;"m14",m 7;"kw",24+i mod 2;"knext",25-i mod 2] in
  let schema = if i < 32 then sha512_schedule_pair_statement
               else if i < 39 then sha512_prefetch_pair_statement else sha512_last_pair_statement in
  let statement = vsubst ((lhs(concl mc),`code:byte list`)::roles) schema in
  let theorem = prove(statement,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[sha512_registers;sha512_round_spec;LET_DEF;LET_END_DEF] THEN
  ARM_SIM_TAC exec (1--(length / 4)) THEN
  REWRITE_TAC[SHA512_ADD_PAIR;SHA512_PAIR_VIEWS;sha512h;sha512h2;sha512su0;sha512su1;
              LET_DEF;LET_END_DEF;GSYM sha512_pair] THEN
  REWRITE_TAC[SHA512_ADD_PAIR;SHA512_PAIR_VIEWS;sha512_sigma0;sha512_sigma1;sha512_ch_word;
              sha512_maj_word;sha512_schedule_spec;sha512_small0;sha512_small1] THEN
  REWRITE_TAC[WORD_ADD_AC;sha512_xor_ac;WORD_AND_SYM]
) in
  theorem,ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_hardware_mc mc offset;;

let sha512_hardware_pairs = map sha512_prove_pair (0--39);;
let CLIENT_SHA512_HW_ROUNDS = end_itlist CONJ (map fst sha512_hardware_pairs);;

let sha512_message_word = define
 `sha512_message_word (msg:num->int64) t =
    if t < 16 then msg t else
    sha512_schedule_spec (sha512_message_word msg (t-16)) (sha512_message_word msg (t-15))
                         (sha512_message_word msg (t-7)) (sha512_message_word msg (t-2))`;;

let sha512_pair_work = new_recursive_definition num_RECURSION
 `(sha512_pair_work (k:num->int64) msg initial 0 = initial) /\
  (sha512_pair_work k msg initial (SUC t) =
    sha512_round_spec (k(2*t+1)) (sha512_message_word msg (2*t+1))
      (sha512_round_spec (k(2*t)) (sha512_message_word msg (2*t))
        (sha512_pair_work k msg initial t)))`;;

let sha512_checked_rounds count =
  let num = mk_small_numeral in
  let at fn n = mk_comb(fn,num n) in
  let w n = at `sha512_message_word msg` n in
  let k n = at `k:num->int64` n in
  let state n = at `sha512_pair_work k msg initial` n in
  let pair a b = mk_comb(mk_comb(`sha512_pair`,a),b) in
  let address ptr off = if off=0 then ptr else vsubst [ptr,`p:int64`;num off,`n:num`]
    `word_add p (word n):int64` in
  let pc n = mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),num n) in
  let mutable_input i = address `src:int64` (16 * max 0 (i-32)) in
  let offset i = 96 + min i 32 * 48 + max 0 (i-32) * 44 in
  let normalize th = CONV_RULE NUM_REDUCE_CONV
    (REWRITE_RULE[GSYM ADD_ASSOC;WORD_ADD_ASSOC_CONSTS;WORD_ADD_0] th) in
  let initial_words = map (fun i -> vsubst
    [mk_const("Q" ^ string_of_int(16+i),[]),`q:(armstate,int128)component`;
     pair (w(2*i)) (w(2*i+1)),`v:int128`] `read (q:(armstate,int128)component) (s:armstate) = (v:int128)`) (0--7) in
  let pre = list_mk_conj
   ([`aligned_bytes_loaded s (word pc) client_sha512_hardware_mc`;
     `read PC s = word(pc+96)`;`read X1 s = src`;`read X3 s = word_add kp (word 16)`;
     `sha512_registers Q0 Q1 Q2 Q3 initial s`;
     `read Q24 s = sha512_pair (k 0) (k 1)`;
     `!j. j < 40 ==> read (memory :> bytes128(word_add kp (word(16*j)))) s =
                   sha512_pair (k(2*j)) (k(2*j+1))`] @ initial_words) in
  let rec lanes i (a,b,c,d,e) =
    if i=0 then a,b,c,d else lanes (i-1) (d,a,e,c,b) in
  let a,b,c,d = lanes count (0,1,2,3,4) in
  let qr i = mk_const("Q" ^ string_of_int i,[]) in
  let done_regs = list_mk_comb(`sha512_registers:(armstate,int128)component->
      (armstate,int128)component->(armstate,int128)component->(armstate,int128)component->
      (int64#int64#int64#int64)#(int64#int64#int64#int64)->armstate->bool`,
      [qr a;qr b;qr c;qr d;state count;`s:armstate`]) in
  let post = list_mk_conj [vsubst [pc(offset count),`n:num`] `read PC s = word n`;
      vsubst [mutable_input count,`x:int64`] `read X1 s = x`;
      vsubst [address `kp:int64` (if count=40 then 0 else 16*(count+1)),`x:int64`] `read X3 s = x`;
      done_regs] in
  let s = `s:armstate` in
  let goal = vsubst [mk_abs(s,pre),`P:armstate->bool`;mk_abs(s,post),`Q:armstate->bool`]
    `ensures arm P Q
       (MAYCHANGE [PC;X1;X3] ,,
        MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25] ,,
        MAYCHANGE [events])` in
  let all_consts = FIRST_X_ASSUM(fun th ->
    let j,_ = dest_forall(concl th) in if j <> `j:num` then failwith "constant table" else
    MAP_EVERY (fun i -> ASSUME_TAC(normalize(SPEC(num i) th))) (1--39)) in
  let do_pair i =
    let transfer, loaded = el i sha512_hardware_pairs in
    let j=2*i in
    let args = [pc(offset i);address `kp:int64` (16*(i+1))] @
      (if i=39 then [] else [pair (k(j+2)) (k(j+3))]) @
      (if i<32 then [] else [mutable_input i]) @
      [state i;k j;k(j+1);w j;w(j+1)] @
      (if i<32 then map (fun delta -> w(j+delta)) [2;3;8;9;10;11;14;15] else []) in
    let round = normalize (INST [num i,`t:num`] (CONJUNCT2 sha512_pair_work)) in
    let expand_word n = SYM(CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES]))
        (INST [num n,`t:num`] sha512_message_word)) in
    let rewrites = SYM round :: (if i<32 then map expand_word [j+16;j+17] else []) in
    let step = PURE_REWRITE_RULE rewrites (normalize(SPECL args transfer)) in
    MP_TAC step THEN ARM_BIGSTEP_TAC (sha512_hardware_size,[||]) ("s" ^ string_of_int(i+1)) THEN
    TRY(ASM_SIMP_TAC[loaded;CONJUNCT1 sha512_pair_work] THEN NO_TAC) in
  GEN_ALL (prove(goal,
    ENSURES_INIT_TAC "s0" THEN all_consts THEN MAP_EVERY do_pair (0--(count-1)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y = x:int64`]));;

let CLIENT_SHA512_HW_COMPOSED_ROUNDS = sha512_checked_rounds 40;;
