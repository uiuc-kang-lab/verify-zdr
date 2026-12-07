(* UniversalHash::finalize copies the 56-byte Poly1305 state to its own
   stack and calls the linked backend finalizer with that private copy. *)
let aead_poly_finalize_mc = define_word_list "aead_poly_finalize_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_POLY_FINALIZE_BIN")));;
let AEAD_POLY_FINALIZE_EXEC = ARM_MK_EXEC_RULE aead_poly_finalize_mc;;

let aead_poly_pad = new_definition
 `aead_poly_pad obj s =
    (read (memory :> bytes32 obj) s,read (memory :> bytes32(word_add obj (word 4))) s,
     read (memory :> bytes32(word_add obj (word 8))) s,read (memory :> bytes32(word_add obj (word 12))) s)`;;

let AEAD_FINAL_CODE_IMAGE =
  let image = prove
   (`!s pc code. aligned_bytes_loaded s pc code <=>
      4 divides val pc /\ read (memory :> bytes(pc,LENGTH code)) s = num_of_bytelist code`,
    REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
      SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]) in
  fun mc exec -> GENL [`s:armstate`;`a:int64`]
    (REWRITE_RULE[fst exec] (SPECL [`s:armstate`;`a:int64`;mc] image));;

let AEAD_FINAL_BACKEND_IMAGE = AEAD_FINAL_CODE_IMAGE `candidate_poly_final_mc:byte list` CANDIDATE_POLY_FINAL_EXEC;;
let AEAD_FINAL_WRAPPER_IMAGE = AEAD_FINAL_CODE_IMAGE `aead_poly_finalize_mc:byte list` AEAD_POLY_FINALIZE_EXEC;;

let aead_read_state56 base st =
  MAP_EVERY (fun (width,address,k) ->
    let reader = (if width = 64 then `\a. read (memory :> bytes64 a)`
                 else `\a. read (memory :> bytes128 a)`) in
    let tm = mk_comb(rand(concl(BETA_CONV(mk_comb(reader,address)))),st) in
    MP_TAC(READ_MEMORY_MERGE_CONV k tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   (map (fun (width,off,k) -> width,(if off = 0 then base else
      list_mk_comb(`word_add:int64->int64->int64`,[base;mk_comb(`word:num->int64`,mk_small_numeral off)])),k)
    [128,0,2;128,16,2;128,32,2;64,48,1]);;

let CANDIDATE_POLY1305_FINAL_WRAPPER = prove
 (`!pc sp obj out link fp r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 p q u t.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,80);(out,16)] [(word pc,56);(word(pc+64),292)] /\
    nonoverlapping (sp,80) (out,16) /\ nonoverlapping (sp,80) (obj,56)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_poly_finalize_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+64)) candidate_poly_final_mc /\
          read SP s = word_add sp (word 80) /\ read X0 s = obj /\ read X8 s = out /\ read X29 s = fp /\
          read X30 s = link /\ aead_poly_pad obj s = (p,q,u,t) /\ aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\
          aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
     (\s. read PC s = link /\ read SP s = word_add sp (word 80) /\ read X29 s = fp /\ read X30 s = link /\
          read (memory :> bytes128 out) s = poly1305_pad_add (poly1305_finish_words (h0,h1,h2,h3,h4)) (p,q,u,t))
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X29;X30] ,,
      MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,80);memory :> bytes(out,16)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;aead_poly_pad;aead_poly_limbs;PAIR_EQ;AEAD_FINAL_BACKEND_IMAGE] THEN
  CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  aead_read_state56 `obj:int64` `s0:armstate` THEN ARM_STEPS_TAC AEAD_POLY_FINALIZE_EXEC (1--11) THEN
  MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN
  MP_TAC(SPECL [`pc+64`;`sp:int64`;`out:int64`;`word(pc+44):int64`;`h0:int32`;`h1:int32`;`h2:int32`;`h3:int32`;`h4:int32`;
                `p:int32`;`q:int32`;`u:int32`;`t:int32`] CANDIDATE_POLY1305_FINAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS;AEAD_FINAL_BACKEND_IMAGE] THEN ARM_BIGSTEP_TAC AEAD_POLY_FINALIZE_EXEC "s12" THEN
  TRY (ASM_REWRITE_TAC[] THEN CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[] THEN NO_TAC) THEN
  ARM_STEPS_TAC AEAD_POLY_FINALIZE_EXEC (13--15) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* The caller copies its completed state, then the wrapper copies it again
   onto a disjoint callee stack. The tag is stored at the exact address read
   by the following bytewise comparison. *)
let CANDIDATE_AEAD_DECRYPT_FINAL_TAG =
  let sp = `sp:int64` and ws = `word_sub sp (word 80):int64` in
  let out = `word_add sp (word 64):int64` and fp = `word_add sp (word 80):int64` in
  let call = SPECL ([`pc+2756`;ws;sp;out;`word(pc+420):int64`;fp] @
    map (fun n -> mk_var(n,`:int32`)) ["r0";"r1";"r2";"r3";"r4";"h0";"h1";"h2";"h3";"h4";"p";"q";"u";"t"])
    CANDIDATE_POLY1305_FINAL_WRAPPER in
  let call = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[GSYM ADD_ASSOC;ALLPAIRS;ALL;SOME_FLAGS;
    AEAD_FINAL_BACKEND_IMAGE;AEAD_FINAL_WRAPPER_IMAGE;aead_poly_pad;aead_poly_limbs;PAIR_EQ] call) in
  prove
  (`!pc sp obj r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 p q u t.
     aligned 16 sp /\ ALLPAIRS nonoverlapping [(word_sub sp (word 80),80);(sp,80)]
       [(word pc,964);(word(pc+2756),56);(word(pc+2820),292);(obj,56)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s = word(pc+384) /\
           aligned_bytes_loaded s (word(pc+2756)) aead_poly_finalize_mc /\
           aligned_bytes_loaded s (word(pc+2820)) candidate_poly_final_mc /\
           read SP s = sp /\ read X29 s = word_add sp (word 80) /\ read X19 s = obj /\
           aead_poly_pad obj s = (p,q,u,t) /\ aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\
           aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
      (\s. read PC s = word(pc+420) /\ read X29 s = word_add sp (word 80) /\ read SP s = sp /\
           read (memory :> bytes128(word_add sp (word 64))) s =
             poly1305_pad_add (poly1305_finish_words (h0,h1,h2,h3,h4)) (p,q,u,t))
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X29;X30] ,,
       MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 80),80);memory :> bytes(sp,80)] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;AEAD_FINAL_BACKEND_IMAGE;AEAD_FINAL_WRAPPER_IMAGE;
                                    aead_poly_pad;aead_poly_limbs;PAIR_EQ] THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN aead_read_state56 `obj:int64` `s0:armstate` THEN
    ARM_STEPS_TAC AEAD_DETACHED_DECRYPT_EXEC (1--9) THEN MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN
    MP_TAC call THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 80)) (word 80):int64 = sp`] THEN
    ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC "s10" THEN
    TRY (ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word 80)) (word 16):int64 = word_add sp (word 64)`] THEN
         CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* From detached decrypt entry up to the first tag-comparison instruction:
   this is the actual three-block Noise NK empty-payload authentication value. *)
let aead_noise_computed_tag_with decorate saved input_th =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM(ISPEC tm PAIR) in
      let x,y = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand x),expand y))
    else REFL tm in
  let key = `(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)`
  and initial = `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)` in
  let result = list_mk_comb(`poly1305_block`,[key;list_mk_comb(`aead_noise_ad_blocks`,[key;initial;`lo:int128`;`hi:int128`]);
                                  `word_join (word 0:int64) (word 32:int64):int128`]) in
  let rules = [ALLPAIRS;ALL;SOME_FLAGS;PAIR_EQ;aead_poly_pad;aead_poly_limbs;AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;
               AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE] in
  let input = SPECL ([`pc:num`;`sp:int64`;`obj:int64`;`ad:int64`;`dst:int64`;`tag:int64`;`lo:int128`;`hi:int128`] @
                     striplist dest_pair key @ striplist dest_pair initial @ saved) input_th in
  let finish = SPECL ([`pc:num`;`sp:int64`;`obj:int64`] @ striplist dest_pair key @
                      striplist dest_pair (rhs(concl(expand result))) @ [`p:int32`;`q:int32`;`u:int32`;`t:int32`])
                     CANDIDATE_AEAD_DECRYPT_FINAL_TAG in
  let call state th =
    MP_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC state THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  prove
  (decorate `!pc sp obj ad dst tag lo hi expected r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 p q u t.
     aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,176);(word_sub sp (word 80),80)]
       [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);(word(pc+2756),56);(word(pc+2820),292);
        (obj,56);(ad,32);(tag,16)] /\
     ALLPAIRS nonoverlapping [(word_add obj (word 36),20)]
       [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);(word(pc+2756),56);(word(pc+2820),292);(ad,32);(tag,16)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s = word pc /\
           aligned_bytes_loaded s (word(pc+2464)) candidate_poly_block_mc /\
           aligned_bytes_loaded s (word(pc+2812)) poly_proc_mc /\
           aligned_bytes_loaded s (word(pc+2756)) aead_poly_finalize_mc /\
           aligned_bytes_loaded s (word(pc+2820)) candidate_poly_final_mc /\
           read SP s = word_add sp (word 176) /\ read X0 s = obj /\ read X1 s = ad /\ read X2 s = word 32 /\
           read X3 s = dst /\ read X4 s = word 0 /\ read X5 s = tag /\
           read (memory :> bytes128 ad) s = lo /\ read (memory :> bytes128 (word_add ad (word 16))) s = hi /\
           read (memory :> bytes128 tag) s = expected /\ aead_poly_pad obj s = (p,q,u,t) /\
           aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
      (\s. read PC s = word(pc+420) /\ read SP s = sp /\ read X29 s = word_add sp (word 80) /\
           read X19 s = obj /\ read X20 s = word 0 /\ read X21 s = dst /\ read X22 s = tag /\ read X23 s = word 32 /\
           read (memory :> bytes128 tag) s = expected /\
           read (memory :> bytes128(word_add sp (word 64))) s =
             poly1305_pad_add (poly1305_finish_words
               (poly1305_block (r0,r1,r2,r3,r4)
                  (aead_noise_ad_blocks (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) lo hi)
                  (word_join (word 0:int64) (word 32:int64)))) (p,q,u,t))
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                  X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
       MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,176);memory :> bytes(word_sub sp (word 80),80);memory :> bytes(word_add obj (word 36),20)] ,,
       MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    call "s1" (CONV_RULE (ONCE_DEPTH_CONV (fun tm -> if tm = result then expand tm else failwith "accumulator")) input) THEN
    call "s2" (PURE_REWRITE_RULE[GSYM(expand result)] finish) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let aead_noise_computed_tag keep_link =
  aead_noise_computed_tag_with (aead_noise_saved_link keep_link) (if keep_link then [`lr:int64`] else [])
    (if keep_link then CANDIDATE_AEAD_NOISE_AUTH_INPUT_SAVED_LR else CANDIDATE_AEAD_NOISE_AUTH_INPUT);;

let CANDIDATE_AEAD_NOISE_COMPUTED_TAG = aead_noise_computed_tag false;;
let CANDIDATE_AEAD_NOISE_COMPUTED_TAG_SAVED_LR = aead_noise_computed_tag true;;
