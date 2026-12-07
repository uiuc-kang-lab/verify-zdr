(* The Noise NK empty-payload handshake authenticates the 32-byte handshake
   hash. The detached decrypt routine calls Poly1305 twice for the hash and
   skips all ciphertext and padding blocks before its length update. *)
let aead_noise_ad_blocks = new_definition
 `aead_noise_ad_blocks r h (lo:int128) (hi:int128) =
    poly1305_block r (poly1305_block r h lo) hi`;;

let CANDIDATE_AEAD_NOISE_AD_32_EMPTY =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM(ISPEC tm PAIR) in
      let x,y = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand x),expand y))
    else REFL tm in
  let key = `(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)` in
  let initial = `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)` in
  let first = list_mk_comb(`poly1305_block`,[key;initial;`lo:int128`]) in
  let second = list_mk_comb(`poly1305_block`,[key;first;`hi:int128`]) in
  let field = RATOR_CONV o RAND_CONV o ABS_CONV o RAND_CONV o RAND_CONV in
  let invoke data m input =
    let limb_fields = striplist dest_pair (rhs(concl(expand input))) in
    let th = SPECL ([`pc+2464`;`obj:int64`;data;`word(pc+196):int64`;m] @ striplist dest_pair key @ limb_fields)
                    CANDIDATE_POLY1305_PROC_BLOCK in
    let th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[GSYM ADD_ASSOC] th) in
    let th = MP th (ASSUME(lhand(concl th))) in
    let th = PURE_REWRITE_RULE[GSYM(expand input)] th in
    REWRITE_RULE[PAIR_EQ;SOME_FLAGS;AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE;AEAD_READ_16_WORD]
      (CONV_RULE (field expand) th) in
  let call st th = MP_TAC th THEN ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC st THEN
                      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
  (`!pc sp obj ad dst tag lo hi r0 r1 r2 r3 r4 h0 h1 h2 h3 h4.
     ALLPAIRS nonoverlapping [(word_add obj (word 36),20)]
       [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);(ad,32)]
     ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s = word(pc+140) /\
          aligned_bytes_loaded s (word(pc+2464)) candidate_poly_block_mc /\
          aligned_bytes_loaded s (word(pc+2812)) poly_proc_mc /\ read SP s = sp /\
          read X19 s = obj /\ read X1 s = ad /\ read X2 s = word 32 /\
          read X3 s = dst /\ read X4 s = word 0 /\ read X5 s = tag /\
          read (memory :> bytes128 ad) s = lo /\ read (memory :> bytes128(word_add ad (word 16))) s = hi /\
          aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
     (\s. read PC s = word(pc+368) /\ read SP s = sp /\ read X19 s = obj /\ read X20 s = word 0 /\
          read X21 s = dst /\ read X22 s = tag /\ read X23 s = word 32 /\
          aead_poly_limbs obj 36 s = aead_noise_ad_blocks (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) lo hi)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                 X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(word_add obj (word 36),20)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;aead_noise_ad_blocks;aead_poly_limbs;PAIR_EQ;
                                  AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE] THEN
  CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word(pc+2464):int64,292) (word_add (obj:int64) (word 36),20)` ASSUME_TAC THENL
    [NONOVERLAPPING_TAC;ALL_TAC] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC AEAD_DETACHED_DECRYPT_EXEC (1--14) THEN
  call "s15" (invoke `ad:int64` `lo:int128` initial) THEN
  ARM_STEPS_TAC AEAD_DETACHED_DECRYPT_EXEC (16--21) THEN
  call "s22" (invoke `word_add ad (word 16):int64` `hi:int128` first) THEN
  ARM_STEPS_TAC AEAD_DETACHED_DECRYPT_EXEC (23--31) THEN ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC (ONCE_DEPTH_CONV (fun t -> if t = second then expand t else failwith "result")) THEN
  ASM_REWRITE_TAC[PAIR_EQ]);;

(* Optionally retain the saved return-address word for composing the final
   authentication decision with the caller's real epilogue. *)
let aead_noise_saved_link keep term =
  if not keep then term else
  let vars,body = strip_forall term in
  let layout,spec = dest_imp body in
  let head,args = strip_comb spec in
  let attach pred property = let s,condition = dest_abs pred in
    mk_abs(s,mk_conj(condition,vsubst[s,`s:armstate`] property)) in
  match args with
  | [arm;pre;post;frame] ->
      list_mk_forall(vars @ [`lr:int64`],mk_imp(layout,list_mk_comb(head,[arm;
        attach pre `read X30 s = (lr:int64)`;
        attach post `read (memory :> bytes64(word_add sp (word 88))) s = (lr:int64)`;frame])))
  | _ -> failwith "expected an ARM ensures judgment";;

(* From the detached entry, the real length guard selects the authentication
   path. The third Poly1305 block encodes the fixed AD and ciphertext lengths. *)
let aead_noise_auth_input_with decorate =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM(ISPEC tm PAIR) in
      let x,y = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand x),expand y))
    else REFL tm in
  let key = `(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)` in
  let initial = `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)` in
  let after = list_mk_comb(`aead_noise_ad_blocks`,[key;initial;`lo:int128`;`hi:int128`]) in
  let final = list_mk_comb(`poly1305_block`,[key;after;`word_join (word 0:int64) (word 32:int64):int128`]) in
  let split tm = ONCE_DEPTH_CONV (fun t -> if t = tm then expand t else failwith "accumulator") in
  let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[ALLPAIRS;ALL;SOME_FLAGS;aead_poly_limbs;PAIR_EQ;AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE] th) in
  let adth = SPECL ([`pc:num`;`sp:int64`;`obj:int64`;`ad:int64`;`dst:int64`;`tag:int64`;`lo:int128`;`hi:int128`] @
                        striplist dest_pair key @ striplist dest_pair initial) CANDIDATE_AEAD_NOISE_AD_32_EMPTY in
  let len = SPECL ([`pc:num`;`sp:int64`;`obj:int64`;`word 32:int64`;`word 0:int64`] @ striplist dest_pair key @
                       striplist dest_pair (rhs(concl(expand after)))) CANDIDATE_AEAD_DECRYPT_LENGTH_UPDATE in
  let invoke s th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC s THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  prove
  (decorate `!pc sp obj ad dst tag lo hi r0 r1 r2 r3 r4 h0 h1 h2 h3 h4.
     aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,176)]
       [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);(obj,56);(ad,32)] /\
     ALLPAIRS nonoverlapping [(word_add obj (word 36),20)]
       [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);(ad,32)]
     ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+2464)) candidate_poly_block_mc /\
          aligned_bytes_loaded s (word(pc+2812)) poly_proc_mc /\ read SP s = word_add sp (word 176) /\
          read X0 s = obj /\ read X1 s = ad /\ read X2 s = word 32 /\
          read X3 s = dst /\ read X4 s = word 0 /\ read X5 s = tag /\
          read (memory :> bytes128 ad) s = lo /\ read (memory :> bytes128(word_add ad (word 16))) s = hi /\
          aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
     (\s. read PC s = word(pc+384) /\ read SP s = sp /\ read X29 s = word_add sp (word 80) /\
          read X19 s = obj /\ read X20 s = word 0 /\ read X21 s = dst /\ read X22 s = tag /\ read X23 s = word 32 /\
          aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\
          aead_poly_limbs obj 36 s = poly1305_block (r0,r1,r2,r3,r4)
             (aead_noise_ad_blocks (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) lo hi)
             (word_join (word 0:int64) (word 32:int64)))
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                 X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,176);memory :> bytes(word_add obj (word 36),20)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;aead_poly_limbs;PAIR_EQ;AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE] THEN
  CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC AEAD_DETACHED_DECRYPT_EXEC (1--13) THEN
  invoke "s14" (normalize (CONV_RULE (split after) adth)) THEN
  invoke "s15" (normalize (CONV_RULE (split final) (PURE_REWRITE_RULE[GSYM(expand after)] len))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let aead_noise_auth_input keep_link = aead_noise_auth_input_with (aead_noise_saved_link keep_link);;

let CANDIDATE_AEAD_NOISE_AUTH_INPUT = aead_noise_auth_input false;;
let CANDIDATE_AEAD_NOISE_AUTH_INPUT_SAVED_LR = aead_noise_auth_input true;;
