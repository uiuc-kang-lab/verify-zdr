(* Candidate request through the preceding absent nonce. The split equality
   ties these bytes to the same canonical encoding seen at the actual ioctl. *)
let nsm_request_through_nonce = new_definition
 `nsm_request_through_nonce (binding:byte list) =
    APPEND [word 161;word 107;word 65;word 116;word 116;word 101;word 115;word 116;word 97;word 116;word 105;word 111;word 110;word 163;word 105;word 117;word 115;word 101;word 114;word 95;word 100;word 97;word 116;word 97;word 88;word 32] (APPEND binding [word 101;word 110;word 111;word 110;word 99;word 101;word 246])`;;

let NSM_WIRE_PUBLIC_KEY_SPLIT = prove
 (`!binding. nsm_request_wire binding = APPEND (nsm_request_through_nonce binding)
     [word 106;word 112;word 117;word 98;word 108;word 105;word 99;word 95;word 107;word 101;word 121;word 246]`,
  REWRITE_TAC[nsm_request_wire;nsm_request_through_nonce;GSYM APPEND_ASSOC;APPEND]);;

let NSM_THROUGH_NONCE_LENGTH = prove
 (`!binding. LENGTH binding = 32 ==> LENGTH(nsm_request_through_nonce binding) = 65`,
  SIMP_TAC[nsm_request_through_nonce;LENGTH_APPEND;LENGTH] THEN ARITH_TAC);;

let NSM_PUBLIC_KEY_WIRE_NUM =
 let append = prove
  (`!a b. num_of_bytelist(APPEND a b) = num_of_bytelist a + 2 EXP (8 * LENGTH a) * num_of_bytelist b`,
   LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;LENGTH;num_of_bytelist] THEN
   ASM_REWRITE_TAC[MULT_SUC;EXP_ADD;MULT_ASSOC;LEFT_ADD_DISTRIB;MULT_CLAUSES;EXP;ADD_CLAUSES] THEN ARITH_TAC) in
 prove (`!binding. LENGTH binding = 32 ==> num_of_bytelist(nsm_request_wire binding) =
      num_of_bytelist(nsm_request_through_nonce binding)+2 EXP(8*65)*106+
        2 EXP(8*66)*573277202590661022479728+2 EXP(8*76)*246`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NSM_WIRE_PUBLIC_KEY_SPLIT;append] THEN
  ASM_SIMP_TAC[NSM_THROUGH_NONCE_LENGTH;num_of_bytelist] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN ARITH_TAC);;

(* At the actual 65/128 Vec, specialized field index two and arbitrary binding,
   convert both machine memory assertions to their exact byte lists. *)
let CANDIDATE_NSM_CANONICAL_PUBLIC_KEY_FIELD =
 let length = ASSUME `LENGTH(binding:byte list)=32` in
 let byte_fact l n facts =
   GSYM(GEN `s:armstate` (REWRITE_RULE facts
     (SPECL [`buf:int64`;l;n;`s:armstate`] READ_BYTELIST_EQ_BYTES))) in
 let prefix = `nsm_request_through_nonce binding` and wire = `nsm_request_wire binding` in
 let input = byte_fact prefix `65` [MATCH_MP NSM_THROUGH_NONCE_LENGTH length]
 and output = byte_fact wire `77` [MATCH_MP NSM_REQUEST_WIRE_LENGTH length;
                                    MATCH_MP NSM_PUBLIC_KEY_WIRE_NUM length] in
 let machine = SPECL [`pc:num`;`ms:int64`;`serializer:int64`;`fields:int64`;`vec:int64`;`buf:int64`;
                      `slot:int64`;`out:int64`;`65`;`128`;`num_of_bytelist(nsm_request_through_nonce binding)`;
                      `word 2:int32`;`lr:int64`] CANDIDATE_NSM_PUBLIC_KEY_FIELD_COMMITTED in
 let machine = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) machine in
 GENL [`pc:num`;`ms:int64`;`serializer:int64`;`fields:int64`;`vec:int64`;`buf:int64`;`slot:int64`;
       `out:int64`;`binding:byte list`;`lr:int64`]
   (DISCH (concl length) (REWRITE_RULE[input;output;ARITH_RULE `77<=128`;ARITH_RULE `128<2 EXP 63`;
       WORD_RULE `word_add (word 2:int32) (word 1)=word 3`] machine));;
