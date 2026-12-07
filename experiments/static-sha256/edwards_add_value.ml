let CANDIDATE_EDWARDS_ADD_VALUE = edwards_completed_value CANDIDATE_EDWARDS_ADD_NATIVE
 [`x:num->num`;`y:num->num`;`z:num->num`;`t:num->num`;`ny:num->num`;`nm:num->num`;`nz:num->num`;`nt:num->num`]
 `edwards_completed_add_limbs (x,y,z,t) (ny,nm,nz,nt)` edwards_completed_add_limbs
 EDWARDS_COMPLETED_ADD_RANGES EDWARDS_COMPLETED_ADD_RESIDUES;;
let CANDIDATE_EDWARDS_ADD_ABI = edwards_group_abi CANDIDATE_EDWARDS_ADD_VALUE
 `MAYCHANGE[X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE[memory :> bytes(sp,352);memory :> bytes(low,224);memory :> bytes(out,160)]`;;
