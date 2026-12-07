(* The lower selector receives digit[k] and preserves the copied addend
   during its complete signed scan of the eight projective Niels multiples. *)
let EDWARDS_SCALAR_LOWER_LOOKUP_DATA=edwards_scalar_lookup_data_stable CANDIDATE_EDWARDS_SCALAR_LOWER_SELECT_FIELDS;;
let CANDIDATE_EDWARDS_SCALAR_LOWER_LOOKUP = edwards_scalar_invoke_lookup CANDIDATE_EDWARDS_SCALAR_LOWER_SELECT_FIELDS
 EDWARDS_SCALAR_LOWER_LOOKUP_DATA 1440 `(ex,ey,ez,et):(num->num)#(num->num)#(num->num)#(num->num)`;;
