(* The checked short musl memcpy consumes the wire prefix before Snow derives the key. *)
let snow_public_open_copy copy =
 let suffix=SPEC_ALL CANDIDATE_SNOW_OPEN_AFTER_COPY in
 let copied=snow_public_link `[(dst:int64,len:num)]` copy suffix in
 let prologue=INST[`0xb41eac`,`pc:num`;`outer:int64`,`sp:int64`;`keyptr:int64`,`key:int64`;
       `len:num`,`n:num`;`word alen:int64`,`alen:int64`;`wire:int64`,`cipher:int64`]
      (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_COPY_ARGUMENTS) in
 snow_public_link `[(word_add outer (word 512):int64,96)]` prologue copied;;

let snow_public_musl_copy =
 SPECL[`len:num`;`0xb8d220`;`dst:int64`;`wire:int64`;`word 0xb41f14:int64`;`cipher:num`]
    CANDIDATE_MEMCPY_BOUNDED_COPY;;

let CANDIDATE_SNOW_OPEN_PUBLIC_64 = GEN_ALL(snow_public_open_copy snow_public_musl_copy);;

(* Long copies execute beyond the 188-byte prefix used by the bounded
   theorem. Bind the full 396-byte musl symbol and its disjoint buffers. *)
let snow_public_memcpy_mc = define_word_list "snow_public_memcpy_mc"
 (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_MEMCPY_BIN")));;

let CANDIDATE_SNOW_OPEN_PUBLIC_WITH_COPY =
 let _,e=dest_imp(concl snow_public_musl_copy) in let h,args=strip_comb e in
 let s,pre=dest_abs(el 1 args) in
 let code=find_term aead_auth_image pre in
 let full=vsubst[s,`s:armstate`] `read(memory :> bytes(word 0xb8d220,396))(s:armstate)=
                                         num_of_bytelist snow_public_memcpy_mc` in
 let entry=mk_abs(s,subst[full,code]pre) in
 let guard=`0<len /\ len<=65519 /\ val(wire:int64)+len+16<2 EXP 64 /\ val(dst:int64)+len<2 EXP 64 /\
            nonoverlapping (dst,len) (wire,len+16) /\ nonoverlapping (dst,len) (word 0xb8d220,396)` in
 let contract=mk_imp(guard,list_mk_comb(h,[hd args;entry;el 2 args;el 3 args])) in
 GEN_ALL(DISCH contract (snow_public_open_copy(ASSUME contract)));;

(* Concrete service layouts discharge all accumulated frame obligations.
   The larger witnesses use the all-length rule's geometric guard, apart
   from its isolated memcpy premise. *)
let SNOW_OPEN_PUBLIC_GEOMETRY =
 let short,_=dest_imp(concl(SPEC_ALL CANDIDATE_SNOW_OPEN_PUBLIC_64)) in
 let _,general=dest_imp(concl(SPEC_ALL CANDIDATE_SNOW_OPEN_PUBLIC_WITH_COPY)) in
 let layout,_=dest_imp general in
 let fixed=[`word 0x40000b0:int64`,`outer:int64`;`word 0x5000000:int64`,`dst:int64`;
     `word 0x6000000:int64`,`wire:int64`;`word 0x7000000:int64`,`ad:int64`;
     `word 0x8000000:int64`,`result:int64`;`word 0x9000000:int64`,`keyptr:int64`;
     `word len:int64`,`cap:int64`] in
 let one g n a=vsubst[mk_small_numeral n,`len:num`;mk_small_numeral a,`alen:num`] (vsubst fixed g) in
 GEN_ALL(prove(list_mk_conj[one short 1 0;one short 64 33;one layout 65 16;one layout 16401 0;one layout 65519 0],
   REWRITE_TAC[aead_poly_decrypt_tag_layout;chacha20_stream_geometry;chacha20_bulk_address;chacha20_counter;chacha20_ietf_state;
      ALLPAIRS;ALL;APPEND;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]));;
