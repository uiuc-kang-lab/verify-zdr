(* Row zero is the input in Niels form. Each later row represents one more
   addition of that same input, using the projective Edwards25519 formula. *)
let edwards_table_multiple = new_recursive_definition num_RECURSION
 `(edwards_table_multiple p 0=p) /\
  (edwards_table_multiple p (SUC k)=edwards_extend_completed
    (edwards_completed_add p (edwards_niels_coords edwards_table_d(edwards_table_multiple p k))))`;;
let EDWARDS_TABLE_MULTIPLES = prove
 (`!p. edwards_table_extended_ok p ==> !k. edwards_coordinates(edwards_table_rows p k)=
   edwards_niels_coords edwards_table_d(edwards_table_multiple (edwards_coordinates p) k)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[edwards_table_rows;edwards_table_multiple;EDWARDS_TABLE_NIELS_COORDS;
    EDWARDS_TABLE_NEXT_COORDS;EDWARDS_TABLE_ROWS_OK]);;
let EDWARDS_TABLE_MULTIPLE_STEP = prove
 (`!p k. edwards_int_coords(edwards_table_multiple p (SUC k))=
   edwards_extended_add4 (&edwards_table_d) (edwards_int_coords p) (edwards_int_coords(edwards_table_multiple p k))`,
  let any=prove(`!p q. edwards_int_coords(edwards_extend_completed(edwards_completed_add p (edwards_niels_coords edwards_table_d q)))=
      edwards_extended_add4 (&edwards_table_d) (edwards_int_coords p) (edwards_int_coords q)`,
   REWRITE_TAC[FORALL_PAIR_THM;EDWARDS_PROJECTIVE_NIELS_ADD;edwards_int_coords]) in
  REWRITE_TAC[edwards_table_multiple;any]);;
