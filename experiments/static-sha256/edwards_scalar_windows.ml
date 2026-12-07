(* The 163-instruction nibble expansion and its 63 native carry steps
   return 64 physical selector bytes encoding precisely the input scalar. *)
let edwards_scalar_windows = new_definition
 `edwards_scalar_windows digits (raw:int256) s <=>
     edwards_scalar_horner digits s 63 = &(val raw) /\
     !i. i<64 ==>
       let b=read(memory :> bytes8(word_add digits (word i))) s in
       edwards_digit_magnitude b<9 /\ (edwards_digit_negative b ==> 0<edwards_digit_magnitude b) /\
       b=word_zx(edwards_select_signed(edwards_digit_negative b)(edwards_digit_magnitude b))`;;
let CANDIDATE_EDWARDS_SCALAR_WINDOWS =
 let th=SPEC_ALL CANDIDATE_EDWARDS_SIGNED_DIGIT_BOUNDS in
 let guard,en=dest_imp(concl th) in let h,v=strip_comb en and s=`s:armstate` in
 let _,old=dest_abs(el 2 v) and d=`word_add sp (word 1280):int64` in
 let post=mk_abs(s,mk_conj(old,list_mk_comb(`edwards_scalar_windows`,[d;`raw:int256`;s]))) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd v;el 1 v;post;el 3 v])),DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 v) THEN BETA_TAC THEN CONJ_TAC THENL
    [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[edwards_scalar_windows;LET_DEF;LET_END_DEF] THEN
     CONJ_TAC THENL[MATCH_MP_TAC(SPECL[`pc:num`;d;`raw:int256`;s]EDWARDS_SCALAR_HORNER_VALUE) THEN ASM_REWRITE_TAC[];
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC EDWARDS_SIGNED_BYTE_SELECTOR THEN ASM_SIMP_TAC[]];
     MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]]));;
