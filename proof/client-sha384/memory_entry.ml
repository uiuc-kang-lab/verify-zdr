(* The client and service link the same musl memcpy. The service proof uses
   the short prefix, while 65..128-byte transfers also enter the medium path. *)
needs "arm/proofs/base.ml";;
let client_memcpy_bytes=load_file(Sys.getenv "ZDR_CLIENT_MEMCPY");;
let candidate_memcpy_mc=define_word_list "candidate_memcpy_mc"
  (term_of_bytes(Bytes.sub client_memcpy_bytes 0 188));;
let CANDIDATE_MEMCPY_EXEC=ARM_MK_EXEC_RULE candidate_memcpy_mc;;
let client_copy_mc=define_word_list "client_copy_mc"
  (term_of_bytes(Bytes.sub client_memcpy_bytes 0 252));;
let CLIENT_COPY_EXEC=ARM_MK_EXEC_RULE client_copy_mc;;
let CLIENT_SHORT_COPY_LOADED = REWRITE_RULE[ADD_CLAUSES]
  (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_copy_mc candidate_memcpy_mc 0);;

(* The 97 through 112-byte path skips the DCZID_EL0 and DC ZVA instructions.
   Every decoded entry below follows from a real sublist of the complete code.
   Entering the omitted region would leave the simulator without a step rule. *)
let client_clear_mc = define_word_list "client_clear_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CLIENT_MEMSET")));;
let client_clear_size=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:(byte list)->num` client_clear_mc);;
let client_clear_exec =
  let entries=Array.make 260 None in
  let include_slice name offset len =
    let _,slice,(_,decoded)=mk_sublist_of_mc name client_clear_mc
        (mk_small_numeral offset,mk_small_numeral len) client_clear_size in
    let loaded=(REWRITE_RULE[ADD_CLAUSES](ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_clear_mc slice offset)) in
    let pc=if offset=0 then `pc:num` else vsubst[mk_small_numeral offset,`off:num`]`pc+off` in
    Array.iteri(fun j->function None->() | Some rule->
      let full=`aligned_bytes_loaded s (word pc) client_clear_mc` in
      let chunk=MP(SPEC_ALL loaded)(ASSUME full) in
      let dec=MP(SPECL[`s:armstate`;pc]rule)chunk in
      let dec'=CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[GSYM ADD_ASSOC] dec) in
      entries.(offset+j)<-Some(GENL[`s:armstate`;`pc:num`](DISCH full dec'))) decoded in
  include_slice "client_clear_head" 0 152;include_slice "client_clear_tail" 220 40;
  client_clear_size,entries;;
let CLIENT_CLEAR_EXEC=client_clear_exec;;
