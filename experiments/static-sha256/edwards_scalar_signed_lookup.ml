(* The scalar caller passes an unsigned 8-bit LDRB result. The selector
   sign-extends that same byte before scanning all eight constructed rows. *)
let CANDIDATE_EDWARDS_SCALAR_SIGNED_LOOKUP =
 let b=`digit:byte` and p=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` in
 let neg=mk_comb(`edwards_digit_negative`,b) and mag=mk_comb(`edwards_digit_magnitude`,b) in
 let rows=`\i. edwards_niels_row(edwards_table_rows (x,y,z,w) i)` in
 let callee=BETA_RULE(INST[`0xb4653c`,`pc:num`;`selsp:int64`,`sp:int64`;`sp:int64`,`table:int64`;
   `word_add sp (word 1792):int64`,`out:int64`;rows,`rows:num->num->int64`;neg,`neg:bool`;mag,`mag:num`](SPEC_ALL CANDIDATE_EDWARDS_SELECT_VALUE)) in
 let guard=`edwards_select_layout 0xb4653c selsp bb sp /\ nonoverlapping(selsp,224)(word_add sp (word 1792),160) /\
  nonoverlapping(word_add sp (word 1792),160)(word 0xb4653c,628) /\ edwards_table_extended_ok (x,y,z,w) /\
  --(&8)<=ival(digit:byte) /\ ival digit<= &8` in
 let ctx=ASSUME guard in let all=CONJUNCTS ctx in
 let legal=MP(SPEC b EDWARDS_SIGNED_BYTE_SELECTOR)(CONJ(el 4 all)(el 5 all)) in
 let bound=MP(SPEC p EDWARDS_TABLE_SELECTOR_BOUND)(el 3 all) in
 let run=MP callee(end_itlist CONJ [el 0 all;CONJUNCT1 legal;CONJUNCT1(CONJUNCT2 legal);el 1 all;el 2 all;bound]) in
 GEN_ALL(DISCH guard(REWRITE_RULE[GSYM(CONJUNCT2(CONJUNCT2 legal))]run));;
