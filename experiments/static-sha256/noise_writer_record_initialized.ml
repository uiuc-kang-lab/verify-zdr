(* Construct the initial ARM state at the layout of the complete return.
   The old 64-byte symmetric state consists of the two supplied SHA words. *)
let noise_writer_record_initial_bindings =
  noise_writer_record_allocation @
  [`val(initial_record:384 word)`,`old_record:num`;`val(ck:int256)+2 EXP 256*val(prior:int256)`,`old_state:num`];;

let CANDIDATE_NOISE_WRITER_COMPLETE_ENTRY =
  let addr n=mk_comb(`word:num->int64`,mk_small_numeral n) in
  let s=`s:armstate` and old=`old:armstate` in
  let native=INST noise_writer_record_initial_bindings (SPEC_ALL CANDIDATE_NOISE_WRITER_COMPLETE_RETURN) in
  let _,e=dest_imp(concl native) in
  let target=snd(dest_abs(el 1(snd(strip_comb e)))) in
  let word256=prove(`!p s. read(memory :> bytes256 p) (s:armstate)=word(read(memory :> bytes(p,32)) s)`,
    REWRITE_TAC[HASH_TRANSCRIPT_READ_WORDS;WORD_VAL]) in
  let split a n =
    let rule=ISPECL[a;n;n;`read memory (s:armstate)`] READ_BYTES_COMBINE in
    CONV_RULE(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV))
      (REWRITE_RULE[GSYM READ_COMPONENT_COMPOSE] rule) in
  let full=SELECT_RULE CANDIDATE_NOISE_DH_IMAGES_INHABITED in
  let oldpred,domain=dest_exists(concl CANDIDATE_NOISE_DH_IMAGES_INHABITED) in
  let reduced=vsubst[s,oldpred]domain in
  let images=[candidate_public_adapter_mc;candidate_snow_pubkey_mc;candidate_dh_adapter_mc;
    candidate_snow_set_mc;candidate_snow_dh_mc;candidate_dalek_clamp_mc;candidate_dalek_mul_mc;
    candidate_dalek_nth_mc;candidate_dalek_black_box_mc;candidate_dalek_differential_mc;candidate_dalek_pow2k_mc;
    candidate_dalek_fieldmul_mc;candidate_dalek_pow22501_mc;candidate_dalek_affine_mc;candidate_mont_zeroize_mc] in
  let lengths=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))images in
  let defs = [noise_writer_fixed_images;noise_snow_dalek_domain;dalek_differential_code;dalek_inversion_code;
    DALEK_FIELD51_AT_COMPONENTS;C_ARGUMENTS;noise_dh_mask] @ noise_writer_record_domain_rewrites @ lengths in
  let norm=REWRITE_CONV defs THENC DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV) THENC
     REWRITE_CONV[word256;candidate_example_reads;split (addr 0x60001410) `32`;split (addr 0x202d38) `16`] THENC
     DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV) in
  let normalized t=rhs(concl(norm t)) in
  let existing=conjuncts(normalized reduced) and wanted=conjuncts(normalized target) in
  let readcell t=
    let rd,v=dest_eq t in
    let l=if is_comb rd && is_const(rator rd) && fst(dest_const(rator rd))="word" then rand rd else rd in
    let _,args=strip_comb l in
    if not(length args=2 && aconv(last args)s) then failwith "derived equality" else
    let c=hd args in
    if is_const c then failwith "register" else
    let b=rand c in let op,operands=strip_comb b in
    if not(is_const op && fst(dest_const op)="bytes") then failwith "nonbyte" else
    let a,n=dest_pair(hd operands) in
    let value=if aconv l rd then v else if is_comb v && is_const(rator v) && fst(dest_const(rator v))="word"
      then rand v else mk_icomb(`val:N word->num`,v) in
    a,n,value in
  let have=mapfilter readcell existing and desired=setify(mapfilter readcell wanted) in
  let cells=filter(fun(a,n,_)->not(exists(fun(b,k,_)->aconv a b && aconv n k)have)) desired in
  let register t=let rd,v=dest_eq t in let _,a=strip_comb rd in
    if length a<>2 || not(aconv(last a)s && is_const(hd a)) then failwith "not register" else hd a,v in
  let regs=setify(mapfilter register wanted) in
  let write (a,n,v) z=vsubst[a,`a:int64`;n,`k:num`;v,`v:num`;z,`z:armstate`] `write(memory :> bytes(a,k)) v z` in
  let raw=itlist write cells old in
  let initial=itlist(fun(c,v) z->list_mk_icomb "write"[c;v;z])regs raw in
  let separated (a,n,_)(b,k,_)=
    if aconv a b then [] else let rule=SPECL[a;n;b;k] candidate_example_other in
    [MP rule(prove(lhand(concl rule),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV))] in
  let ranges=setify(map(fun (a,n,_)->a,n,`0`)(have @ desired)) in
  let disjoint=flat(allpairs separated ranges cells) in
  let same (a,n,v)=
    let code=is_comb v && rator v=`num_of_bytelist` in
    let rule=SPEC_ALL(if code then SPECL[a;n;rand v]candidate_example_write_code else SPECL[a;n;v]candidate_example_write_num) in
    let bounds=if not code && is_comb v && is_const(rator v) && fst(dest_const(rator v))="val"
       then [CONV_RULE(DEPTH_CONV(DIMINDEX_CONV ORELSEC NUM_RED_CONV))(ISPEC(rand v)VAL_BOUND)] else [] in
    GEN_ALL(MP rule(prove(lhand(concl rule),REWRITE_TAC defs THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC bounds))) in
  let writes=map same cells @ disjoint in
  let keep=CONJUNCTS(CONV_RULE norm(ASSUME(vsubst[old,s]reduced))) in
  let rt=prove(mk_imp(vsubst[old,s]reduced,mk_exists(s,target)),
    DISCH_TAC THEN EXISTS_TAC initial THEN CONV_TAC norm THEN
    REPEAT(CHANGED_TAC (REWRITE_TAC(writes @ keep @ [WORD_VAL]) THEN CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV))) THEN
    CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC(writes @ keep @ [WORD_VAL])) in
  GEN_ALL(MP (INST[rand(concl(CONJUNCT1 full)),old]rt) full);;

(* Apply the reader-independent writer guarantee to this inhabited memory
   configuration, retaining only the native fixed-base execution premise. *)
let CANDIDATE_NOISE_WRITER_COMPLETE_EXECUTION =
  let native=INST noise_writer_record_initial_bindings (SPEC_ALL CANDIDATE_NOISE_WRITER_COMPLETE_RETURN) in
  let guard,_=dest_imp(concl native) in
  let leaf=find is_forall(conjuncts guard) in
  let facts=ASSUME leaf::CONJUNCTS CANDIDATE_NOISE_WRITER_COMPLETE_LAYOUT in
  let rec assemble t=
    if is_conj t then let a,b=dest_conj t in CONJ(assemble a)(assemble b)
    else let th=find(fun th->aconv(concl th)t)facts in EQ_MP(ALPHA(concl th)t)th in
  let steps=REWRITE_RULE[ensures](MP native(assemble guard)) in
  let s,rule=dest_forall(concl steps) in let pre,post=dest_imp rule in
  let initial=SPEC_ALL CANDIDATE_NOISE_WRITER_COMPLETE_ENTRY in
  let v,initial_pre=dest_exists(concl initial) in
  let pick=mk_select(v,initial_pre) in
  let pre_witness=SELECT_RULE initial in
  let outcome=MP(SPEC pick steps)pre_witness in
  let both=EXISTS(mk_exists(s,mk_conj(pre,post)),pick)(CONJ pre_witness outcome) in
  GEN_ALL(DISCH leaf both);;
