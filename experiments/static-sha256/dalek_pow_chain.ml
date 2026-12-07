(* The linked Dalek pow22501 addition chain. Stack offsets are measured
   from its 816-byte frame base. Source and result are the pointer arguments. *)
let candidate_dalek_pow22501_mc = define_word_list "candidate_dalek_pow22501_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_DALEK_POW22501_BIN")));;
let CANDIDATE_DALEK_POW_EXEC = ARM_MK_EXEC_RULE candidate_dalek_pow22501_mc;;

let dalek_field51_read = new_definition
 `dalek_field51_read a s =
   dalek_field51_value (val(read(memory :> bytes64 a) s))
     (val(read(memory :> bytes64(word_add a (word 8))) s))
     (val(read(memory :> bytes64(word_add a (word 16))) s))
     (val(read(memory :> bytes64(word_add a (word 24))) s))
     (val(read(memory :> bytes64(word_add a (word 32))) s)) MOD (2 EXP 255-19)`;;

let dalek_field_power = new_definition
 `dalek_field_power z n = z EXP n MOD (2 EXP 255 - 19)`;;
let DALEK_POWER_MUL = prove
 (`!z a b. (dalek_field_power z a * dalek_field_power z b) MOD (2 EXP 255-19) =
           dalek_field_power z (a+b)`,
  REWRITE_TAC[dalek_field_power;MOD_MULT_MOD2;EXP_ADD]);;
let DALEK_POWER_SQR = prove
 (`!z a n. ((dalek_field_power z a) EXP (2 EXP n)) MOD (2 EXP 255-19) =
           dalek_field_power z (a * 2 EXP n)`,
  REWRITE_TAC[dalek_field_power;MOD_EXP_MOD;EXP_MULT]);;

type dalek_power_slot = Source | Destination | Slot of int;;
type dalek_power_op = Square of int | Multiply of dalek_power_slot;;
let dalek_power_schedule =
 [(0,Slot 8,Source,Square 1); (44,Slot 728,Slot 8,Square 1);
  (60,Slot 48,Slot 728,Square 1); (76,Slot 88,Source,Multiply(Slot 48));
  (92,Slot 128,Slot 8,Multiply(Slot 88)); (108,Slot 168,Slot 128,Square 1);
  (124,Slot 208,Slot 88,Multiply(Slot 168)); (140,Slot 248,Slot 208,Square 5);
  (156,Slot 288,Slot 248,Multiply(Slot 208)); (172,Slot 328,Slot 288,Square 10);
  (188,Slot 368,Slot 328,Multiply(Slot 288)); (204,Slot 408,Slot 368,Square 20);
  (220,Slot 448,Slot 408,Multiply(Slot 368)); (236,Slot 488,Slot 448,Square 10);
  (252,Slot 528,Slot 488,Multiply(Slot 288)); (268,Slot 568,Slot 528,Square 50);
  (284,Slot 608,Slot 568,Multiply(Slot 528)); (300,Slot 648,Slot 608,Square 100);
  (316,Slot 688,Slot 648,Multiply(Slot 608)); (332,Slot 728,Slot 688,Square 50);
  (348,Destination,Slot 728,Multiply(Slot 528))];;

let dalek_power_address = function
  | Source -> `src:int64` | Destination -> `dst:int64`
  | Slot n -> vsubst [mk_small_numeral n,`i:num`] `word_add sp (word i):int64`;;
let dalek_power_target = function Square _ -> 1104 | Multiply _ -> 2972;;
let dalek_power_return offset = if offset=0 then 44 else offset+16;;
let dalek_power_parameter = function
  | Square n -> mk_icomb(`word:num->int64`,mk_small_numeral n)
  | Multiply slot -> dalek_power_address slot;;
let dalek_power_saved =
 `read(memory :> bytes64(word_add sp (word 768))) s = fp /\
   read(memory :> bytes64(word_add sp (word 776))) s = lr /\
   read(memory :> bytes64(word_add sp (word 784))) s = r28 /\
   read(memory :> bytes64(word_add sp (word 800))) s = r20 /\
   read(memory :> bytes64(word_add sp (word 808))) s = r19`;;
let dalek_power_live =
 `read SP s = sp /\ read X29 s = word_add sp (word 768) /\ read X19 s = dst /\ read X20 s = src`;;

let dalek_power_setup (offset,dst,src,op) =
  let s = `s:armstate` and ret = dalek_power_return offset in
  let local = if offset=0 then
    `read SP s = word_add sp (word 816) /\ read X0 s = dst /\ read X1 s = src /\
      read X29 s = fp /\ read X30 s = lr /\ read X28 s = r28 /\ read X20 s = r20 /\ read X19 s = r19`
    else dalek_power_live in
  let call = vsubst [mk_small_numeral(dalek_power_target op),`target:num`;
                     mk_small_numeral ret,`r:num`;dalek_power_address dst,`destination:int64`;
                     dalek_power_address src,`a:int64`;dalek_power_parameter op,`b:int64`]
   `read PC s = word(pc+target) /\ read X30 s = word(pc+r) /\ read X8 s = destination /\ read X0 s = a /\ read X1 s = b` in
  let pre = mk_abs(s,mk_conj(vsubst [mk_small_numeral offset,`i:num`]
     `aligned_bytes_loaded s (word pc) candidate_dalek_pow22501_mc /\ read PC s = word(pc+i)`,local)) in
  let post = mk_abs(s,if offset=0 then list_mk_conj[call;dalek_power_live;dalek_power_saved] else call) in
  let frame = if offset=0 then
    `MAYCHANGE [PC;SP;X0;X1;X8;X19;X20;X29;X30] ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 768),48)] ,, MAYCHANGE [events]`
    else `MAYCHANGE [PC;X0;X1;X8;X30] ,, MAYCHANGE [events]` in
  GEN_ALL(prove(vsubst [pre,`P:armstate->bool`;post,`Q:armstate->bool`;frame,`frame:armstate->armstate->bool`]
     `aligned 16 (sp:int64) /\ nonoverlapping (sp,816) (word pc,404) ==> ensures arm P Q frame`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
    ARM_SIM_TAC CANDIDATE_DALEK_POW_EXEC (1--((ret-offset)/4)) THEN CONV_TAC WORD_RULE));;

let CANDIDATE_DALEK_POW22501_CALLS = map dalek_power_setup dalek_power_schedule;;
let CANDIDATE_DALEK_POW22501_DISPATCH = end_itlist CONJ CANDIDATE_DALEK_POW22501_CALLS;;

(* These same checked call descriptors generate the arithmetic proof; an
   entry may reuse a scratch cell only after its previous value is consumed. *)
let DALEK_POW22501_EXPONENTS =
  let p = `2 EXP 255-19` and z = `z:num` in
  let field x = mk_comb(`dalek_field_power z`,x) in
  let modp x = mk_binop `(MOD):num->num->num` x p in
  let fresh f a b = mk_binop f a b in
  let facts = ref [Source,(field `1`,REFL(field `1`))] in
  let names = ref [] in
  let produce (_,dst,src,op) =
    let _,x = assoc src !facts in let e = rand(rhs(concl x)) in
    let value,eq = match op with
    | Square n ->
      let k = mk_small_numeral n in
      modp(fresh `(EXP):num->num->num` (lhs(concl x)) (fresh `(EXP):num->num->num` `2` k)),
      CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV)) (SPECL[z;e;k] DALEK_POWER_SQR)
    | Multiply slot ->
      let _,y = assoc slot !facts in
      modp(fresh `(*):num->num->num` (lhs(concl x)) (lhs(concl y))),
      CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV)) (SPECL[z;e;rand(rhs(concl y))] DALEK_POWER_MUL) in
    let name = mk_var("v"^string_of_int(length !names),`:num`) in
    names := mk_eq(name,value):: !names;
    let premise = ASSUME(hd !names) in
    let defs = map (snd o snd) !facts in
    let closed = TRANS (REWRITE_RULE defs premise) eq in
    facts := (dst,(name,closed)) :: List.remove_assoc dst !facts in
  do_list produce dalek_power_schedule;
  let a = snd(assoc Destination !facts) and b = snd(assoc (Slot 128) !facts) in
  let result = CONJ a b in
  let compact = NUM_REDUCE_CONV `2 EXP 250 - 1` in
  GEN_ALL(DISCH_ALL(REWRITE_RULE[GSYM compact] result));;

(* Field kernels accept and return bounded radix-51 limbs. The numerical
   result alone would also admit limb representations outside their domain. *)
let dalek_field51_rep = new_definition
 `dalek_field51_rep a v s <=> dalek_field51_read a s = v /\
   val(read(memory :> bytes64 a) s) < 2 EXP 52 /\
   val(read(memory :> bytes64(word_add a (word 8))) s) < 2 EXP 52 /\
   val(read(memory :> bytes64(word_add a (word 16))) s) < 2 EXP 52 /\
   val(read(memory :> bytes64(word_add a (word 24))) s) < 2 EXP 52 /\
   val(read(memory :> bytes64(word_add a (word 32))) s) < 2 EXP 52`;;

let DALEK_FIELD_DOMAIN_RULE = prove
 (`!D frame C P Q. (!s t. D s /\ frame s t ==> D t) /\ C subsumed frame /\ ensures arm P Q C
              ==> ensures arm (\s. P s /\ D s) (\s. Q s /\ D s) C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subsumed] THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_MESON_TAC[]);;

let dalek_power_abi =
 [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS];;
let dalek_power_frame =
 `MAYCHANGE [SP;X18;X19;X20;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(sp,816);memory :> bytes((aux:int64),224);memory :> bytes(dst,80)]`;;
let dalek_power_domain_stable = vsubst [dalek_power_frame,`frame:armstate->armstate->bool`]
 `!s t. (D:armstate->bool) s /\ (frame:armstate->armstate->bool) s t ==> D t`;;
let dalek_power_layout =
 `aligned 16 sp /\ word_add aux (word 224):int64 = sp /\
  ALLPAIRS nonoverlapping [(sp,816);(aux,224);(dst,80)] [(word pc,404);(src,40)] /\
  nonoverlapping (sp,816) (aux,224) /\ nonoverlapping (sp,816) (dst,80) /\
  nonoverlapping (aux,224) (dst,80)`;;
let dalek_power_rep ptr v = list_mk_comb(`dalek_field51_rep`,[ptr;v;`s:armstate`]);;
let dalek_power_val e = mk_comb(`dalek_field_power z`,mk_numeral e);;
let dalek_power_at pc = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral pc);;
let dalek_power_call (offset,dst,src,op) =
  vsubst [dalek_power_address dst,`destination:int64`;dalek_power_address src,`a:int64`;
          dalek_power_parameter op,`b:int64`;dalek_power_at(dalek_power_return offset),`r:num`]
    `read X30 s = word r /\ read X8 s = destination /\ read X0 s = a /\ read X1 s = b`;;
let dalek_power_leaf (offset,dst,src,op as line) =
  let s = `s:armstate` and u = `u:num` and v = `v:num` in
  let d = dalek_power_address dst and a = dalek_power_address src in
  let args,values,out = match op with
  | Square n -> [u],[dalek_power_rep a u],vsubst [mk_small_numeral n,`n:num`]
                         `u EXP (2 EXP n) MOD (2 EXP 255-19)`
  | Multiply b -> [u;v],[dalek_power_rep a u;dalek_power_rep (dalek_power_address b) v],
                  `(u*v) MOD (2 EXP 255-19)` in
  let pre = mk_abs(s,list_mk_conj(`(D:armstate->bool) s`::vsubst
    [dalek_power_at(dalek_power_target op),`t:num`] `read PC s = word t /\ read SP s = sp`::
    dalek_power_call line::values)) in
  let post = mk_abs(s,list_mk_conj [`(D:armstate->bool) s`;vsubst [dalek_power_at(dalek_power_return offset),`t:num`]
              `read PC s = word t`;dalek_power_rep d out]) in
  list_mk_forall(args,vsubst [pre,`P:armstate->bool`;post,`Q:armstate->bool`;d,`destination:int64`]
     `ensures arm P Q (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                       MAYCHANGE [memory :> bytes(destination,40);memory :> bytes((aux:int64),224)])`);;

let CANDIDATE_DALEK_POW22501_RETURN =
  let result = `dalek_field_power z (2 EXP 250 - 1)` and aux = `dalek_field_power z 11` in
  let s = `s:armstate` in
  let pre = mk_abs(s,list_mk_conj[`aligned_bytes_loaded s (word pc) candidate_dalek_pow22501_mc /\
                read PC s = word(pc+364)`;dalek_power_live;dalek_power_saved;
                dalek_power_rep `dst:int64` result;dalek_power_rep (dalek_power_address (Slot 128)) aux]) in
  let post = mk_abs(s,list_mk_conj[`read PC s = lr /\ read SP s = word_add sp (word 816) /\
                 read X30 s = lr /\ read X29 s = fp /\ read X28 s = r28 /\ read X20 s = r20 /\ read X19 s = r19`;
                 dalek_power_rep `dst:int64` result;dalek_power_rep `word_add dst (word 40):int64` aux]) in
  GEN_ALL(prove(vsubst [pre,`P:armstate->bool`;post,`Q:armstate->bool`]
   `aligned 16 (sp:int64) /\ nonoverlapping (dst,80) (word pc,404) /\ nonoverlapping (dst,80) (sp,816)
    ==> ensures arm P Q (MAYCHANGE [PC;SP;X8;X19;X20;X28;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
                          MAYCHANGE [memory :> bytes(word_add dst (word 40),40)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[dalek_field51_rep;dalek_field51_read;
     GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
   let split = el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT) in
   let eq = prove(`!(a:int64) b (c:int64) d. (word_join a b:int128 = word_join c d <=>
                 a = c /\ (b:int64) = d)`,REPEAT GEN_TAC THEN BITBLAST_TAC) in
   let simplify = [split;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] in
   let remember = MAP_EVERY (fun n -> ABBREV_TAC(vsubst [mk_var("limb"^string_of_int n,`:int64`),`l:int64`;
       mk_small_numeral(128+8*n),`i:num`] `l:int64 = read(memory :> bytes64(word_add (sp:int64) (word i))) (s0:armstate)`)) (0--4) THEN
     MAP_EVERY (fun (i,j,k) -> SUBGOAL_THEN (vsubst [mk_small_numeral i,`i:num`;mk_var(j,`:int64`),`hi:int64`;
       mk_var(k,`:int64`),`lo:int64`] `read(memory :> bytes128(word_add (sp:int64) (word i))) (s0:armstate) = (word_join (hi:int64) (lo:int64):int128)`)
       ASSUME_TAC THENL [ASM_REWRITE_TAC simplify THEN NO_TAC;ALL_TAC]) [128,"limb1","limb0";144,"limb3","limb2"] in
   ARM_SIM_TAC ~preprocess_tac:remember CANDIDATE_DALEK_POW_EXEC (1--10) THEN
   RULE_ASSUM_TAC(REWRITE_RULE(eq::simplify)) THEN REPEAT STRIP_EXISTS_ASSUM_TAC THEN ASM_REWRITE_TAC[]));;
