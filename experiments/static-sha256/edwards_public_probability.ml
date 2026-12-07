(* Membership selects only actual ARM paths and the bytes in their returned
   buffers. Both starts may be any inhabited state satisfying the call ABI. *)
let edwards_public_output = new_definition
 `edwards_public_output raw observed <=>
    ?s t. edwards_observed_entry raw s /\ edwards_return_reached s t /\
          edwards_return_memory t=observed`;;

let CANDIDATE_EDWARDS_PUBLIC_OUTPUT_EXACT =
  let returns = CONJ CANDIDATE_EDWARDS_OBSERVED_ENTRY CANDIDATE_EDWARDS_OBSERVED_RETURNS in
  let target = `!raw:int256. !observed:byte list. edwards_public_output raw observed <=>
    observed=bytelist_of_num 32 (x25519_rfc7748_value raw (word 9))` in
  let characterize = prove(mk_imp(concl returns,target),REWRITE_TAC[edwards_public_output] THEN MESON_TAC[]) in
  MP characterize returns;;

let edwards_native_public_collision = new_definition
 `edwards_native_public_collision =
   {(a,b) | LENGTH a=32 /\ LENGTH b=32 /\
            ?observed. edwards_public_output (word(num_of_bytelist a)) observed /\
                    edwards_public_output (word(num_of_bytelist b)) observed}`;;

let CANDIDATE_EDWARDS_NATIVE_COLLISION_EVENT =
  let target = `edwards_native_public_collision =
    {(a,b) | LENGTH a=32 /\ LENGTH b=32 /\
      bytelist_of_num 32 (x25519_rfc7748_value (word(num_of_bytelist a)) (word 9)) =
      bytelist_of_num 32 (x25519_rfc7748_value (word(num_of_bytelist b)) (word 9))}` in
  let transfer = prove(mk_imp(concl CANDIDATE_EDWARDS_PUBLIC_OUTPUT_EXACT,target),
    DISCH_THEN(fun outputs -> REWRITE_TAC[edwards_native_public_collision;EXTENSION;FORALL_PAIR_THM;
      IN_ELIM_PAIR_THM;outputs]) THEN MESON_TAC[]) in
  MP transfer CANDIDATE_EDWARDS_PUBLIC_OUTPUT_EXACT;;

let CANDIDATE_EDWARDS_NATIVE_COLLISION_COUNT = prove
 (`edwards_native_public_collision HAS_SIZE
      ((2 EXP 251 + 27742317777372353535851937790883648493 + 1) * (32*32))`,
  REWRITE_TAC[CANDIDATE_EDWARDS_NATIVE_COLLISION_EVENT;DALEK_TWO_DRAW_BYTE_COLLISION_EVENT;
              RFC7748_TWO_DRAW_BYTE_COLLISION_COUNT]);;

let CANDIDATE_EDWARDS_NATIVE_COLLISION_PROBABILITY = prove
 (`&(CARD edwards_native_public_collision) /
   &(CARD {(a:byte list,b:byte list) | LENGTH a=32 /\ LENGTH b=32}) =
   &(2 EXP 251 + 27742317777372353535851937790883648493 + 1) / &((2 EXP 251) EXP 2)`,
  REWRITE_TAC[CANDIDATE_EDWARDS_NATIVE_COLLISION_EVENT;DALEK_TWO_DRAW_BYTE_COLLISION_PROBABILITY]);;
