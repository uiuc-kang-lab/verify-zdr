(* The upstream extended-coordinate formulas use X1, X2 and X3 as free
   field variables. Restore any visible ARM register names after that import. *)
let edwards_import_registers = filter
  (fun name -> can get_const_type name && not(is_hidden name)) ["X1";"X2";"X3"];;
do_list hide_constant edwards_import_registers;;
needs "EC/exprojective.ml";;
do_list unhide_constant edwards_import_registers;;

needs "EC/family25519.ml";;
needs "EC/x25519.ml";;
