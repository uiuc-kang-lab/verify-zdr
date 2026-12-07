(* The physical ladder and the Snow DH method return the RFC result for
   the original 256-bit scalar and peer encoding. *)
let CANDIDATE_X25519_STANDARD_RFC7748 =
  REWRITE_RULE[DALEK_RFC7748_ALL_PEERS] CANDIDATE_X25519_RFC7748;;

let CANDIDATE_SNOW_DH_STANDARD_RFC7748 =
  REWRITE_RULE[DALEK_RFC7748_ALL_PEERS] CANDIDATE_SNOW_DH_RFC7748;;

(* Each role starts in its own initialized candidate address space.  The
   reader's 48 input bytes equal the writer's final output. Both original
   calls return successfully and commit the same chaining key and transcript. *)
let CANDIDATE_NOISE_HONEST_HANDSHAKE =
  let alice=`alice:int256` and bob=`bob:int256` in
  let public seed=mk_comb(`word:num->int256`,list_mk_comb(`x25519_rfc7748_value`,
    [seed;`word 9:int256`])) in
  let sender=public alice and recipient=public bob in
  let group=SPECL[alice;bob] DALEK_HONEST_SHARED in
  let same=CONJUNCT1 group and nonzero=CONJUNCT2 group in
  let shared=lhand(concl same) in
  let tag=vsubst[sender,`pub:int256`;shared,`contribution:num`]
    `snow_handshake_tag (word(SND(noise_hkdf_sha256 ck (bytelist_of_num 32 contribution))))
       (word 0) (word_subword (noise_handshake_public_hash prior pub) (0,128))
                (word_subword (noise_handshake_public_hash prior pub) (128,128))` in
  let writer=INST[alice,`raw:int256`;recipient,`peerkey:int256`;`writer_lr:int64`,`lr:int64`]
       (SPEC_ALL CANDIDATE_NOISE_WRITER_VERIFIED_EXECUTION) in
  let reader=INST[bob,`raw:int256`;sender,`peer:int256`;tag,`tag:int128`;
       `ck:int256`,`oldkey:int256`;`reader_lr:int64`,`originalX30:int64`]
       (SPEC_ALL CANDIDATE_NOISE_READER_VERIFIED_EXECUTION) in
  let accepted th=PURE_REWRITE_RULE[COND_CLAUSES;REFL_CLAUSE]
      (SUBS[EQF_INTRO nonzero]th) in
  let writer=accepted writer and reader=accepted(SUBS[SYM same]reader) in
  let initial th state =
    let old,body=dest_exists(concl th) in
    let h=ASSUME(vsubst[state,old]body) in
    CONJUNCTS(CONJUNCT1 h),CONJUNCT2 h in
  let rec collect facts target =
    if is_conj target then
      let a,b=dest_conj target in CONJ(collect facts a)(collect facts b)
    else try let th=find(fun th->aconv(concl th)target)facts in
             EQ_MP(ALPHA(concl th)target)th
    with Failure _ ->
      let a,b=dest_eq target in
      let read_at x=find(fun th->is_eq(concl th) && aconv(lhand(concl th))x)facts in
      TRANS(read_at a)(SYM(read_at b)) in
  let observe ev final build =
    let _,args=strip_comb(concl ev) in
    let step=el 0 args and pred=el 1 args and original=el 2 args in
    let before=rhs(concl(BETA_CONV(mk_comb(pred,final)))) in
    let after=build(CONJUNCTS(ASSUME before)) in
    let post=mk_abs(final,concl after) in
    let lifted=BETA_RULE(ISPECL[step;pred;post] EVENTUALLY_MONO) in
    MP(SPEC original(MP lifted(GEN final(DISCH before after))))ev in
  let w=`w:armstate` and r=`r:armstate` in
  let wi,we=initial writer w and ri,re=initial reader r in
  let starting=collect(wi@ri)(vsubst[sender,`pub:int256`;recipient,`other:int256`;tag,`tag:int128`]
    `read PC w = word 0xb06eb8 /\ read PC r = word 0xb06660 /\
     read(memory :> bytes256(word 0x60001790)) w = alice /\
     read(memory :> bytes256(word 0x60001790)) r = bob /\
     read(memory :> bytes256(word 0x600014d0)) w = other /\
     read(memory :> bytes256(word 0x60001410)) w = ck /\
     read(memory :> bytes256(word 0x60001410)) r = ck /\
     read(memory :> bytes256(word_add (word 0x60001410) (word 32))) w = prior /\
     read(memory :> bytes256(word_add (word 0x60001410) (word 32))) r = prior /\
     read(memory :> bytelist(word 0x600014d0,48)) r = noise_handshake_wire pub tag`) in
  let run=observe we `w':armstate` (fun wf->
    let wrote=collect(wf@ri)
      `read PC w'=writer_lr /\ read X0 w'=word 1 /\
       read(memory :> bytelist(word 0x60001510,48)) w' =
       read(memory :> bytelist(word 0x600014d0,48)) r` in
    let received=observe re `r':armstate` (fun rf->collect(rf@wf)(vsubst[sender,`pub:int256`]
      `read PC r'=reader_lr /\ read(memory :> bytes8(word 0x60001510)) r'=word 1 /\
       read(memory :> bytes256(word_add (word 0x60001510) (word 1))) r'=pub /\
       read(memory :> bytes256(word 0x60001410)) r'=read(memory :> bytes256(word 0x60001410)) w' /\
       read(memory :> bytes256(word_add (word 0x60001410) (word 32))) r'=
       read(memory :> bytes256(word_add (word 0x60001410) (word 32))) w'`)) in
    CONJ wrote received) in
  let result=CONJ starting run in
  let both=EXISTS(mk_exists(w,mk_exists(r,concl result)),w)
     (EXISTS(mk_exists(r,concl result),r)result) in
  GEN_ALL(CHOOSE(w,writer)(CHOOSE(r,reader)both));;
