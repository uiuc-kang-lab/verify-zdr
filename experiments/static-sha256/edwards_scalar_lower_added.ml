(* The linked selector consumes the current stack digit before the true
   extended/Niels group addition returns to the counter branch. *)
let CANDIDATE_EDWARDS_SCALAR_LOWER_ADDED = edwards_scalar_add_selected
 CANDIDATE_EDWARDS_SCALAR_LOWER_LOOKUP CANDIDATE_EDWARDS_SCALAR_DIGIT_ADD_RETURN true;;
