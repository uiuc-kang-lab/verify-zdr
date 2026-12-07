let CANDIDATE_EDWARDS_DOUBLE_VALUE = edwards_completed_value CANDIDATE_EDWARDS_DOUBLE_NATIVE
 [`x:num->num`;`y:num->num`;`z:num->num`]
 `edwards_completed_double_limbs (x,y,z)` edwards_completed_double_limbs
 EDWARDS_COMPLETED_DOUBLE_RANGES EDWARDS_COMPLETED_DOUBLE_RESIDUES;;
let CANDIDATE_EDWARDS_DOUBLE_ABI = edwards_group_abi CANDIDATE_EDWARDS_DOUBLE_VALUE
 `MAYCHANGE[X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE[memory :> bytes(sp,320);memory :> bytes(low,96);memory :> bytes(out,160)]`;;
