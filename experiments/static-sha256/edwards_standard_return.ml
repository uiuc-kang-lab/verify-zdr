(* Substitute the identified standard value into the complete native ABI. *)
let CANDIDATE_FIXED_BASE_RFC7748 =
 let th=REWRITE_RULE[EDWARDS_STANDARD_FIXED_RFC7748] CANDIDATE_FIXED_BASE_CALLABLE_BYTES in
 if can (find_term (fun t->is_const t && fst(dest_const t)="rfcx25519")) (concl th) then th
 else failwith "fixed-base postcondition did not reduce to rfcx25519";;
