(* On the valid Noise empty-payload branch, two native Poly1305 calls absorb
   the handshake hash before the zero-length stream-cipher call. *)
let AEAD_DETACHED_ENCRYPT_EXEC = ARM_MK_EXEC_RULE aead_detached_encrypt_mc;;

let aead_encrypt_expand tm =
  let rec expand x =
    if fst(dest_type(type_of x)) = "prod" then
      let th = SYM(ISPEC x PAIR) in
      let a,b = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand a),expand b))
    else REFL x in
  expand tm;;

let aead_encrypt_noise_ad_with decorate =
  let expand = aead_encrypt_expand in
  let key = `(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)` in
  let initial = `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)` in
  let first = list_mk_comb(`poly1305_block`,[key;initial;`lo:int128`]) in
  let second = list_mk_comb(`poly1305_block`,[key;first;`hi:int128`]) in
  let field = RATOR_CONV o RAND_CONV o ABS_CONV o RAND_CONV o RAND_CONV in
  let invoke data m input =
    let limb_fields = striplist dest_pair (rhs(concl(expand input))) in
    let th = SPECL ([`pc+1500`;`obj:int64`;data;`word(pc+224):int64`;m] @ striplist dest_pair key @ limb_fields)
                    CANDIDATE_POLY1305_PROC_BLOCK in
    let th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[GSYM ADD_ASSOC] th) in
    let th = MP th (ASSUME(lhand(concl th))) in
    let th = PURE_REWRITE_RULE[GSYM(expand input)] th in
    REWRITE_RULE[PAIR_EQ;SOME_FLAGS;AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE;AEAD_READ_16_WORD]
      (CONV_RULE (field expand) th) in
  let call st th = MP_TAC th THEN ARM_BIGSTEP_TAC AEAD_DETACHED_ENCRYPT_EXEC st THEN
                      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
  (decorate `!pc sp obj ad dst result lo hi r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 lr.
     aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,160)]
       [(word pc,572);(word(pc+1500),292);(word(pc+1848),8);(obj,56);(ad,32)] /\
     ALLPAIRS nonoverlapping [(word_add obj (word 36),20)]
       [(word pc,572);(word(pc+1500),292);(word(pc+1848),8);(ad,32)]
     ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_detached_encrypt_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+1500)) candidate_poly_block_mc /\
          aligned_bytes_loaded s (word(pc+1848)) poly_proc_mc /\ read SP s = word_add sp (word 160) /\
          read X0 s = obj /\ read X1 s = ad /\ read X2 s = word 32 /\
          read X3 s = dst /\ read X4 s = word 0 /\ read X8 s = result /\ read X30 s = lr /\
          read (memory :> bytes128 ad) s = lo /\ read (memory :> bytes128(word_add ad (word 16))) s = hi /\
          aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
     (\s. read PC s = word(pc+592) /\ read X30 s = word(pc+308) /\
          read X0 s = word_add obj (word 56) /\ read X1 s = dst /\ read X2 s = word 0 /\
          read SP s = sp /\ read X29 s = word_add sp (word 64) /\ read X19 s = obj /\
          read (memory :> bytes64(word_add sp (word 72))) s = lr /\
          read X20 s = result /\ read X21 s = word 0 /\ read X22 s = word 32 /\ read X23 s = dst /\
          aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\
          aead_poly_limbs obj 36 s = aead_noise_ad_blocks (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) lo hi)
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                 X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,160);memory :> bytes(word_add obj (word 36),20)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;aead_noise_ad_blocks;aead_poly_limbs;PAIR_EQ;
                                  AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE] THEN
  CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word(pc+1500):int64,292) (word_add (obj:int64) (word 36),20)` ASSUME_TAC THENL
    [NONOVERLAPPING_TAC;ALL_TAC] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC AEAD_DETACHED_ENCRYPT_EXEC (1--27) THEN
  call "s28" (invoke `ad:int64` `lo:int128` initial) THEN
  ARM_STEPS_TAC AEAD_DETACHED_ENCRYPT_EXEC (29--34) THEN
  call "s35" (invoke `word_add ad (word 16):int64` `hi:int128` first) THEN
  ARM_STEPS_TAC AEAD_DETACHED_ENCRYPT_EXEC (36--43) THEN ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC (ONCE_DEPTH_CONV (fun t -> if t = second then expand t else failwith "result")) THEN
  ASM_REWRITE_TAC[PAIR_EQ]);;

let CANDIDATE_AEAD_ENCRYPT_NOISE_AD = aead_encrypt_noise_ad_with I;;

(* Zero ciphertext skips the ciphertext and padding loops. The next native
   Poly1305 invocation consumes the little-endian length pair. *)
let CANDIDATE_AEAD_ENCRYPT_EMPTY_LENGTH =
  let key = `(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)` in
  let h = `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)` in
  let th = SPECL ([`pc:num`;`sp:int64`;`obj:int64`;`alen:int64`;`word 0:int64`] @
                  striplist dest_pair key @ striplist dest_pair h) CANDIDATE_AEAD_ENCRYPT_LENGTH_UPDATE in
  let rules = [ALLPAIRS;ALL;SOME_FLAGS;aead_poly_limbs;PAIR_EQ;AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE] in
  let th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th) in
  prove
  (`!pc sp obj alen r0 r1 r2 r3 r4 h0 h1 h2 h3 h4. aligned 16 sp /\
     ALLPAIRS nonoverlapping [(sp,16)] [(word pc,572);(word(pc+1500),292);(word(pc+1848),8);(obj,56)] /\
     nonoverlapping (word(pc+1500),292) (word_add obj (word 36),20) /\
     nonoverlapping (word pc,572) (word_add obj (word 36),20)
     ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_detached_encrypt_mc /\ read PC s = word(pc+308) /\
          aligned_bytes_loaded s (word(pc+1500)) candidate_poly_block_mc /\
          aligned_bytes_loaded s (word(pc+1848)) poly_proc_mc /\ read SP s = sp /\
          read X19 s = obj /\ read X21 s = word 0 /\ read X22 s = alen /\
          aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
     (\s. read PC s = word(pc+428) /\ aead_poly_limbs obj 36 s =
             poly1305_block (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) (word_join (word 0:int64) alen))
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X24;X25;X30] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,16);memory :> bytes(word_add obj (word 36),20)] ,,
      MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN
   STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_DETACHED_ENCRYPT_EXEC (1--5) THEN
   MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ARM_BIGSTEP_TAC AEAD_DETACHED_ENCRYPT_EXEC "s6" THEN
   TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
(* Finalize to result+1 and store the successful status byte at result. *)
let CANDIDATE_AEAD_ENCRYPT_FINAL_TAG =
  let sp = `sp:int64` and ws = `word_sub sp (word 80):int64` in
  let out = `word_add result (word 1):int64` and fp = `word_add sp (word 64):int64` in
  let call = SPECL ([`pc+1792`;ws;sp;out;`word(pc+464):int64`;fp] @
    map (fun n -> mk_var(n,`:int32`)) ["r0";"r1";"r2";"r3";"r4";"h0";"h1";"h2";"h3";"h4";"p";"q";"u";"t"])
    CANDIDATE_POLY1305_FINAL_WRAPPER in
  let call = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[GSYM ADD_ASSOC;ALLPAIRS;ALL;SOME_FLAGS;
    AEAD_FINAL_BACKEND_IMAGE;AEAD_FINAL_WRAPPER_IMAGE;aead_poly_pad;aead_poly_limbs;PAIR_EQ] call) in
  prove
  (`!pc sp obj result r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 p q u t.
     aligned 16 sp /\ ALLPAIRS nonoverlapping [(word_sub sp (word 80),80);(sp,64);(result,17)]
       [(word pc,572);(word(pc+1792),56);(word(pc+1856),292);(obj,56)] /\
     nonoverlapping (result,17) (sp,64) /\ nonoverlapping (result,17) (word_sub sp (word 80),80)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_encrypt_mc /\ read PC s = word(pc+428) /\
           aligned_bytes_loaded s (word(pc+1792)) aead_poly_finalize_mc /\
           aligned_bytes_loaded s (word(pc+1856)) candidate_poly_final_mc /\
           read SP s = sp /\ read X29 s = word_add sp (word 64) /\ read X19 s = obj /\ read X20 s = result /\
           aead_poly_pad obj s = (p,q,u,t) /\ aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\
           aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
      (\s. read PC s = word(pc+472) /\ read X0 s = word_add obj (word 56) /\
           read (memory :> bytes8 result) s = word 0 /\ read X29 s = word_add sp (word 64) /\ read SP s = sp /\
           read (memory :> bytes128(word_add result (word 1))) s =
             poly1305_pad_add (poly1305_finish_words (h0,h1,h2,h3,h4)) (p,q,u,t))
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X29;X30] ,,
       MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 80),80);memory :> bytes(sp,64);memory :> bytes(result,17)] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;AEAD_FINAL_BACKEND_IMAGE;AEAD_FINAL_WRAPPER_IMAGE;
                                    aead_poly_pad;aead_poly_limbs;PAIR_EQ] THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN aead_read_state56 `obj:int64` `s0:armstate` THEN
    ARM_STEPS_TAC AEAD_DETACHED_ENCRYPT_EXEC (1--9) THEN MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN
    MP_TAC call THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 80)) (word 80):int64 = sp`] THEN
    ARM_BIGSTEP_TAC AEAD_DETACHED_ENCRYPT_EXEC "s10" THEN
    TRY (ASM_REWRITE_TAC[] THEN
         CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[] THEN NO_TAC) THEN
    ARM_STEPS_TAC AEAD_DETACHED_ENCRYPT_EXEC (11--12) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_AEAD_ENCRYPT_EMPTY_TAG =
  let r = `(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)`
  and h = `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)` in
  let hv = list_mk_comb(`poly1305_block`,[r;h;`word_join (word 0:int64) (alen:int64):int128`]) in
  let expand = aead_encrypt_expand hv in
  let len = SPECL ([`pc:num`;`sp:int64`;`obj:int64`;`alen:int64`] @ striplist dest_pair r @ striplist dest_pair h)
                  CANDIDATE_AEAD_ENCRYPT_EMPTY_LENGTH in
  let finish = SPECL ([`pc:num`;`sp:int64`;`obj:int64`;`result:int64`] @ striplist dest_pair r @
                     striplist dest_pair (rhs(concl expand)) @ [`p:int32`;`q:int32`;`u:int32`;`t:int32`])
                     CANDIDATE_AEAD_ENCRYPT_FINAL_TAG in
  let rules = [ALLPAIRS;ALL;SOME_FLAGS;aead_poly_limbs;PAIR_EQ;aead_poly_pad;AEAD_FINAL_WRAPPER_IMAGE;
               AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE] in
  let apply name th = MP_TAC (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ARM_BIGSTEP_TAC AEAD_DETACHED_ENCRYPT_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  prove
  (`!pc sp obj result alen r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 p q u t. aligned 16 sp /\
     ALLPAIRS nonoverlapping [(word_sub sp (word 80),80);(sp,64);(result,17)]
       [(word pc,572);(word(pc+1500),292);(word(pc+1848),8);(word(pc+1792),56);(word(pc+1856),292);(obj,56)] /\
     ALLPAIRS nonoverlapping [(word_add obj (word 36),20)]
       [(word pc,572);(word(pc+1500),292);(word(pc+1848),8);(word(pc+1792),56);(word(pc+1856),292)] /\
     nonoverlapping (result,17) (sp,64) /\ nonoverlapping (result,17) (word_sub sp (word 80),80)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_encrypt_mc /\ read PC s = word(pc+308) /\
           aligned_bytes_loaded s (word(pc+1500)) candidate_poly_block_mc /\ aligned_bytes_loaded s (word(pc+1848)) poly_proc_mc /\
           aligned_bytes_loaded s (word(pc+1792)) aead_poly_finalize_mc /\ aligned_bytes_loaded s (word(pc+1856)) candidate_poly_final_mc /\
           read SP s = sp /\ read X29 s = word_add sp (word 64) /\ read X19 s = obj /\ read X20 s = result /\
           read X21 s = word 0 /\ read X22 s = alen /\ aead_poly_pad obj s = (p,q,u,t) /\
           aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
      (\s. read PC s = word(pc+472) /\ read SP s = sp /\ read X0 s = word_add obj (word 56) /\
           read (memory :> bytes8 result) s = word 0 /\ read (memory :> bytes128(word_add result (word 1))) s =
             poly1305_pad_add (poly1305_finish_words (poly1305_block (r0,r1,r2,r3,r4)
               (h0,h1,h2,h3,h4) (word_join (word 0:int64) alen))) (p,q,u,t))
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X24;X25;X29;X30] ,,
       MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 80),80);memory :> bytes(sp,64);memory :> bytes(word_add obj (word 36),20);
                  memory :> bytes(result,17)] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    apply "s1" (CONV_RULE (ONCE_DEPTH_CONV (fun x -> if x=hv then expand else failwith "accumulator")) len) THEN
    apply "s2" (PURE_REWRITE_RULE[GSYM expand] finish) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
(* Detached Noise writer with a fresh stream cursor. The native initialization
   of the Poly1305 and ChaCha objects is represented by their incoming state. *)
let aead_noise_encrypt_tag_with decorate saved ad_call =
  let pc = `0xb44a84` and sp = `word_add stack (word 272):int64` in
  let r = `(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)`
  and h = `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)` in
  let after = list_mk_comb(`aead_noise_ad_blocks`,[r;h;`lo:int128`;`hi:int128`]) in
  let split = aead_encrypt_expand after in
  let ad = SPECL ([pc;sp;`obj:int64`;`ad:int64`;`dst:int64`;`result:int64`;`lo:int128`;`hi:int128`] @
                  striplist dest_pair r @ striplist dest_pair h @ [`lr:int64`] @ saved) ad_call in
  let stream = SPECL [`word_add stack (word 176):int64`;`word_add obj (word 56):int64`;`dst:int64`;`word 0xb44bb8:int64`]
                     CANDIDATE_AEAD_STREAM_APPLY_EMPTY in
  let tail = SPECL ([pc;sp;`obj:int64`;`result:int64`;`word 32:int64`] @ striplist dest_pair r @
                    striplist dest_pair (rhs(concl split)) @ [`p:int32`;`q:int32`;`u:int32`;`t:int32`])
                   CANDIDATE_AEAD_ENCRYPT_EMPTY_TAG in
  let rules = [ALLPAIRS;ALL;SOME_FLAGS;aead_poly_limbs;PAIR_EQ;aead_poly_pad;AEAD_FINAL_WRAPPER_IMAGE;
               AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE;AEAD_STREAM_BULK_IMAGE;
               AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
               WORD_RULE `word_sub (word_add a (word 176)) (word 176):int64 = a`;
               WORD_RULE `word_sub (word_add a (word 272)) (word 80):int64 = word_add a (word 192)`;
               GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply state th = MP_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC AEAD_DETACHED_ENCRYPT_EXEC state THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  prove
  (decorate `!stack obj ad dst result lo hi r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 p q u t lr.
      aligned 16 stack /\
      ALLPAIRS nonoverlapping [(stack,432);(obj,185);(result,17)]
       [(word 0xb44a84,572);(word 0xb45060,292);(word 0xb451bc,8);(word 0xb45184,56);(word 0xb451c4,292);
        (word 0xb44cd4,908);(word 0xb44358,872)] /\
      ALLPAIRS nonoverlapping [(stack,432)] [(obj,185);(result,17);(ad,32)] /\
      ALLPAIRS nonoverlapping [(obj,185)] [(result,17);(ad,32)]
      ==> ensures arm
        (\s. aligned_bytes_loaded s (word 0xb44a84) aead_detached_encrypt_mc /\ read PC s = word 0xb44a84 /\
             aligned_bytes_loaded s (word 0xb45060) candidate_poly_block_mc /\ aligned_bytes_loaded s (word 0xb451bc) poly_proc_mc /\
             aligned_bytes_loaded s (word 0xb45184) aead_poly_finalize_mc /\ aligned_bytes_loaded s (word 0xb451c4) candidate_poly_final_mc /\
             aligned_bytes_loaded s (word 0xb44cd4) aead_stream_apply_mc /\ aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
             read SP s = word_add stack (word 432) /\ read X0 s = obj /\ read X1 s = ad /\ read X2 s = word 32 /\
             read X3 s = dst /\ read X4 s = word 0 /\ read X8 s = result /\ read X30 s = lr /\
             read (memory :> bytes8(word_add obj (word 184))) s = word 0 /\ read (memory :> bytes128 ad) s = lo /\
             read (memory :> bytes128(word_add ad (word 16))) s = hi /\ aead_poly_pad obj s = (p,q,u,t) /\
             aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
        (\s. read PC s = word 0xb44c5c /\ read SP s = word_add stack (word 272) /\ read X19 s = obj /\
             read X0 s = word_add obj (word 56) /\ read (memory :> bytes64(word_add stack (word 344))) s = lr /\
             read (memory :> bytes8 result) s = word 0 /\ read (memory :> bytes128(word_add result (word 1))) s =
               poly1305_pad_add (poly1305_finish_words (poly1305_block (r0,r1,r2,r3,r4)
                 (aead_noise_ad_blocks (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) lo hi)
                 (word_join (word 0:int64) (word 32:int64)))) (p,q,u,t))
        (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                    X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes(stack,432);memory :> bytes(word_add obj (word 36),20);
                    memory :> bytes(word_add obj (word 184),1);memory :> bytes(result,17)] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    apply "s1" (CONV_RULE (ONCE_DEPTH_CONV (fun x -> if x=after then split else failwith "accumulator")) ad) THEN
    apply "s2" stream THEN apply "s3" (PURE_REWRITE_RULE[GSYM split] tail) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_AEAD_NOISE_ENCRYPT_TAG =
  aead_noise_encrypt_tag_with I [] CANDIDATE_AEAD_ENCRYPT_NOISE_AD;;

(* The success epilogue drops the keystream buffer, clears the 64-byte
   ChaCha core and returns to the saved link with the tag and status intact. *)
let aead_encrypt_empty_return_with decorate =
  let image = AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC in
  let drop = SPECL [`0xb43d40`;`word_add obj (word 56):int64`;`word(pc+476):int64`]
                   CANDIDATE_AEAD_DROP_KEYSTREAM in
  let drop = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;image] drop) in
  let native = prove
  (decorate `!pc sp obj result tag lr. pc = 0xb44a84 /\ aligned 16 sp /\
     ALLPAIRS nonoverlapping [(word_add obj (word 56),129)] [(word pc,572);(word 0xb43d40,264);(sp,160);(result,17)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_encrypt_mc /\ read PC s = word(pc+472) /\
           aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\ read SP s = sp /\
           read X19 s = obj /\ read X0 s = word_add obj (word 56) /\ read (memory :> bytes64(word_add sp (word 72))) s = lr /\
           read (memory :> bytes8 result) s = word 0 /\ read (memory :> bytes128(word_add result (word 1))) s = tag)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 160) /\ read (memory :> bytes8 result) s = word 0 /\
           read (memory :> bytes128(word_add result (word 1))) s = tag /\
           read (memory :> bytes512(word_add obj (word 56))) s = word 0 /\
           read (memory :> bytes512(word_add obj (word 120))) s = word 0 /\ read (memory :> bytes8(word_add obj (word 184))) s = word 0)
      (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add obj (word 56),129)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;image] THEN STRIP_TAC THEN
   UNDISCH_TAC `pc = 0xb44a84` THEN DISCH_THEN(fun address ->
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_DETACHED_ENCRYPT_EXEC [1] THEN
   SUBGOAL_THEN `read PC s1 = word 0xb43d40` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN REWRITE_TAC[address] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV);ALL_TAC] THEN
   MP_TAC drop THEN ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
   ARM_BIGSTEP_TAC AEAD_DETACHED_ENCRYPT_EXEC "s2" THEN TRY (ASM_REWRITE_TAC[] THEN REWRITE_TAC[address] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN NO_TAC) THEN
   ARM_STEPS_TAC AEAD_DETACHED_ENCRYPT_EXEC (3--26) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THEN (CONV_TAC WORD_BLAST ORELSE
    (CONV_TAC (READ_MEMORY_SPLIT_CONV 4) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
     CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN BITBLAST_TAC)))) in
  CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[] (SPEC `0xb44a84` native));;

let CANDIDATE_AEAD_ENCRYPT_EMPTY_RETURN = aead_encrypt_empty_return_with I;;

let aead_noise_encrypt_return_with tag_call return_call saved =
  let native = SPEC_ALL tag_call in
  let layout,body = dest_imp(concl native) in
  let head,args = strip_comb body in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let s,tags = dest_abs post in
  let tag = rhs(find (fun c -> is_eq c && fst(strip_comb(rhs c)) = `poly1305_pad_add`) (conjuncts tags)) in
  let epilogue = SPECL ([`word_add stack (word 272):int64`;`obj:int64`;`result:int64`;tag;`lr:int64`] @ saved) return_call in
  let epiout = el 2 (snd(strip_comb(rand(concl epilogue)))) in
  let drop = `aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc` in
  let geom = `ALLPAIRS nonoverlapping [(stack:int64,432);(obj:int64,185);(result:int64,17)] [(word 0xb43d40,264)]` in
  let add = list_mk_conj[layout;geom] in
  let before = mk_abs(s,mk_conj(snd(dest_abs pre),vsubst[s,`s:armstate`] drop)) in
  let broad = subst [`memory :> bytes(word_add (obj:int64) (word 56),129)`,
                     `memory :> bytes(word_add (obj:int64) (word 184),1)`] frame in
  let image = AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC in
  let rules = [ALLPAIRS;ALL;SOME_FLAGS;image;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let apply name th = MP_TAC(norm th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ARM_BIGSTEP_TAC AEAD_DETACHED_ENCRYPT_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(mk_imp(add,list_mk_comb(head,[step;before;epiout;broad])),
    REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    apply "s1" native THEN apply "s2" epilogue THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_AEAD_NOISE_ENCRYPT_RETURN =
  aead_noise_encrypt_return_with CANDIDATE_AEAD_NOISE_ENCRYPT_TAG CANDIDATE_AEAD_ENCRYPT_EMPTY_RETURN [];;

let CANDIDATE_AEAD_NOISE_ENCRYPT_RFC8439 =
  let raw = SPEC_ALL CANDIDATE_AEAD_NOISE_ENCRYPT_RETURN in
  let layout,body = dest_imp(concl raw) in
  let head,args = strip_comb body in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let s,returned = dest_abs post in
  let bits = find (fun q -> is_eq q && fst(strip_comb(rhs q)) = `poly1305_pad_add`) (conjuncts returned) in
  let math = SPECL [`(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)`;
                    `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)`;`lo:int128`;`hi:int128`;`(p:int32,q:int32,u:int32,t:int32)`]
                   NOISE_AEAD_TAG_VALUE in
  let valid,formula = dest_imp(concl math) in
  let numeric = mk_eq(mk_comb(`val:int128->num`,lhs bits),rhs formula) in
  GEN_ALL(prove(mk_imp(mk_conj(layout,valid),list_mk_comb(head,
                  [step;pre;mk_abs(s,mk_conj(returned,numeric));frame])),
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ENSURES_POSTCONDITION_TAC post THEN
    BETA_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ACCEPT_TAC(MP math (ASSUME valid));
      ACCEPT_TAC(MP raw (ASSUME layout))]));;

(* Specialize the detached writer to the clamped key and zero accumulator
   established by the native Poly1305 initializer. *)
let CANDIDATE_AEAD_NOISE_ENCRYPT_FRESH_KEY =
  let key = `poly1305_key_words raw` in
  let r = [`r0:int32`;`r1:int32`;`r2:int32`;`r3:int32`;`r4:int32`]
  and h = [`h0:int32`;`h1:int32`;`h2:int32`;`h3:int32`;`h4:int32`] in
  let keypair = aead_encrypt_expand key in
  let first = INST (zip (striplist dest_pair (rhs(concl keypair))) r @
                    map (fun x -> `word 0:int32`,x) h) (SPEC_ALL CANDIDATE_AEAD_NOISE_ENCRYPT_RFC8439) in
  let zero = `(word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32)` in
  let initial = prove(vsubst[zero,`h:int32#int32#int32#int32#int32`]
     `poly1305_h_bound(poly1305_limbvals h) /\ poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5) = 0`,
     REWRITE_TAC[poly1305_h_bound;poly1305_limbvals;poly1305_num;VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV) in
  GEN_ALL(REWRITE_RULE[GSYM keypair;POLY1305_KEY_WORDS_VALUE;initial] first);;
