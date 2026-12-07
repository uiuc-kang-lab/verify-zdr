(* A wire key identifies natural coordinates; the ECDSA group uses integers. *)
let wire_p384_key = new_definition
 `wire_p384_key key (q:num#num) <=>
    sec1_wire key (FST q) (SND q) /\
    SOME(&(FST q),&(SND q)) IN group_carrier p384_group`;;

let WIRE_KEY_DECODE = prove
 (`!key q. wire_p384_key key q <=> sec1_decode key = SOME q`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM;wire_p384_key;FST;SND;SEC1_DECODE_RELATION]);;

let encoded_es384_shape = new_definition
 `encoded_es384_shape (d:num list) rb sb <=>
    LENGTH d=48 /\ LENGTH rb=48 /\ LENGTH sb=48 /\
    ALL (\v. v<256) d /\ ALL (\v. v<256) rb /\ ALL (\v. v<256) sb`;;

(* State the signature predicate in group terms, independently of the callback. *)
let encoded_signature_witness = new_definition
 `encoded_signature_witness Q d rb sb K <=>
   0 < native_digest_be rb /\ native_digest_be rb < n_384 /\
   0 < native_digest_be sb /\ native_digest_be sb < n_384 /\
   K IN group_carrier p384_group /\
   (?x y:int. K = SOME(x,y) /\ num_of_int x MOD n_384 = native_digest_be rb) /\
   group_pow p384_group K (native_digest_be sb) =
     group_mul p384_group (group_pow p384_group G_384 (native_digest_be d))
                          (group_pow p384_group Q (native_digest_be rb))`;;

let P384_SIGNATURE_WITNESS_UNIQUE = prove
 (`!Q d rb sb K L. Q IN group_carrier p384_group /\
     encoded_signature_witness Q d rb sb K /\ encoded_signature_witness Q d rb sb L
     ==> K=L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[encoded_signature_witness] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p384_group`;`n_384`;`G_384`;`Q:(int#int)option`;
       `native_digest_be d`;`native_digest_be rb`;`native_digest_be sb`;
       `inverse_mod n_384 (native_digest_be sb)`;`K:(int#int)option`] EQUATION_UNIQUE_ROOT) THEN
  MP_TAC(ISPECL [`p384_group`;`n_384`;`G_384`;`Q:(int#int)option`;
       `native_digest_be d`;`native_digest_be rb`;`native_digest_be sb`;
       `inverse_mod n_384 (native_digest_be sb)`;`L:(int#int)option`] EQUATION_UNIQUE_ROOT) THEN
  ASM_SIMP_TAC[SIZE_P384_GROUP;ABELIAN_P384_GROUP;GENERATOR_IN_GROUP_CARRIER_384;
               EQUATION_SCALAR_INVERSE] THEN MESON_TAC[]);;

let P384_CALLBACK_UNIQUE_WITNESS = prove
 (`!Q d rb sb. Q IN group_carrier p384_group ==>
    (native_linked_callback p384_group G_384 Q d rb sb = &1 <=>
     ?!K. encoded_signature_witness Q d rb sb K)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LINKED_CALLBACK_IS_EQUATION] THEN
  MP_TAC(ISPECL [`p384_group`;`G_384`;`Q:(int#int)option`;
       `d:num list`;`rb:num list`;`sb:num list`] ECDSA_NATIVE_ACCEPTS_IFF_WITNESS) THEN
  ASM_REWRITE_TAC[SIZE_P384_GROUP;ABELIAN_P384_GROUP;GENERATOR_IN_GROUP_CARRIER_384] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[encoded_signature_witness] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[P384_SIGNATURE_WITNESS_UNIQUE]];
    REWRITE_TAC[encoded_signature_witness] THEN MESON_TAC[]]);;

let callback_for_decoded_key = new_recursive_definition option_RECURSION
 `(callback_for_decoded_key NONE d rb sb = (&0:int)) /\
  (!q:num#num. callback_for_decoded_key (SOME q) d rb sb =
      native_linked_callback p384_group G_384 (SOME(&(FST q),&(SND q))) d rb sb)`;;

let encoded_es384_status = new_definition
 `encoded_es384_status key d rb sb =
   if encoded_es384_shape d rb sb then callback_for_decoded_key (sec1_decode key) d rb sb
   else &0:int`;;

let ENCODED_P384_OPTION_CASES = prove
 (`!p:(num#num)option. p=NONE \/ ?q. p=SOME q`,
  REWRITE_TAC[FORALL_OPTION_THM] THEN MESON_TAC[]);;

let ENCODED_ES384_REJECTS = prove
 (`!key d rb sb.
    (~encoded_es384_shape d rb sb \/ ~(?q. wire_p384_key key q))
    ==> encoded_es384_status key d rb sb = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[encoded_es384_status;WIRE_KEY_DECODE] THEN
  ASM_CASES_TAC `encoded_es384_shape d rb sb` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN SUBGOAL_THEN `sec1_decode key = NONE` SUBST1_TAC THENL
   [ASM_MESON_TAC[ENCODED_P384_OPTION_CASES];REWRITE_TAC[callback_for_decoded_key]]);;

let ENCODED_ES384_ACCEPTS_IFF = prove
 (`!key d rb sb. encoded_es384_status key d rb sb = &1 <=>
     encoded_es384_shape d rb sb /\
     ?!q. wire_p384_key key q /\
          ?!K. encoded_signature_witness (SOME(&(FST q),&(SND q))) d rb sb K`,
  REPEAT GEN_TAC THEN REWRITE_TAC[encoded_es384_status] THEN
  ASM_CASES_TAC `encoded_es384_shape d rb sb` THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&0:int = &1)`] THEN
  MP_TAC(SPEC `sec1_decode key` ENCODED_P384_OPTION_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_TAC `p:num#num`)) THENL
   [ASM_REWRITE_TAC[WIRE_KEY_DECODE;callback_for_decoded_key;EXISTS_UNIQUE_THM;
       option_DISTINCT;INT_ARITH `~(&0:int = &1)`];
    SUBGOAL_THEN `SOME(&(FST(p:num#num)),&(SND p)) IN group_carrier p384_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[WIRE_KEY_DECODE;wire_p384_key];ALL_TAC] THEN
    ASM_SIMP_TAC[callback_for_decoded_key;P384_CALLBACK_UNIQUE_WITNESS;WIRE_KEY_DECODE;
                 option_INJ;EXISTS_UNIQUE_THM] THEN MESON_TAC[]]);;

(* Connect the physical row order from the native wNAF loop to the same
   byte-indexed status, under its ordinary scalar-recoding condition. *)
let ENCODED_ES384_NATIVE_ROWS = prove
 (`!key q d rb sb qds gds.
    wire_p384_key key q /\ encoded_es384_shape d rb sb /\
    (0 < native_digest_be rb /\ native_digest_be rb < n_384 /\
     0 < native_digest_be sb /\ native_digest_be sb < n_384 ==>
      let w = (native_digest_be sb) EXP (n_384-2) MOD n_384 in
      native_low_value qds = &((native_digest_be rb*w) MOD n_384) /\
      native_low_value gds = &((native_digest_be d*w) MOD n_384)) ==>
    native_row_status p384_group G_384 (SOME(&(FST q),&(SND q))) rb sb qds gds =
        encoded_es384_status key d rb sb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WIRE_KEY_DECODE;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[encoded_es384_status;callback_for_decoded_key;
     LINKED_CALLBACK_IS_EQUATION] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] NATIVE_ROW_STATUS) THEN
  ASM_REWRITE_TAC[]);;
