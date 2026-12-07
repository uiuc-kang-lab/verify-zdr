(* The selected public and private Dalek operations return the standard X25519
   values for their actual inputs. Use the fixed-base operation at all four
   install and reset sites in the original writer. *)
let CLIENT_X25519_STANDARD_RFC7748 = REWRITE_RULE[DALEK_RFC7748_ALL_PEERS] CLIENT_X25519_RFC7748;;
let CLIENT_SNOW_DH_STANDARD_RFC7748 = REWRITE_RULE[DALEK_RFC7748_ALL_PEERS] CLIENT_SNOW_DH_RFC7748;;

let CLIENT_WRITER_NATIVE_FIXED_BASE_RULE =
 let standard=REWRITE_RULE[EDWARDS_STANDARD_FIXED_RFC7748] CLIENT_EDWARDS_PROVIDER_RETURN in
 let local=REWRITE_RULE[GSYM DALEK_RFC7748_FIXED_BASE_INTEROP] standard in
 prove(client_noise_writer_fixed_base_rule,REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC local);;

let CLIENT_WRITER_STANDARD_RETURN =
 let full=SPEC_ALL CLIENT_WRITER_RECORD_FROM_FIXED_BASE_RULE in
 let g,_=dest_imp(concl full) in let parts=conjuncts g in
 let native,layouts=partition (aconv client_noise_writer_fixed_base_rule) parts in
 if length native<>1 then failwith "expected the common fixed-base caller contract" else
 let guard=list_mk_conj layouts in let facts=CLIENT_WRITER_NATIVE_FIXED_BASE_RULE::CONJUNCTS(ASSUME guard) in
 let rec from t=if is_conj t then let a,b=dest_conj t in CONJ(from a)(from b)
    else let fact=find(fun h->aconv(concl h)t) facts in EQ_MP(ALPHA(concl fact)t) fact in
 let nine=WORD_NUM_RED_CONV `val(word 9:int256)` in
 GEN_ALL(REWRITE_RULE[DALEK_RFC7748_ALL_PEERS;nine](DISCH guard(MP full(from g))));;
