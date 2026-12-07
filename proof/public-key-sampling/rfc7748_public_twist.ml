(* The square class of x*z*(x^2+A*x*z+z^2) records the side of the
   Montgomery curve. Doubling only multiplies it by a square. *)
let noise_mont_side = new_definition
 `noise_mont_side a (x:int,z:int) = x*z*(x pow 2+a*x*z+z pow 2)`;;
let noise_mont_double = new_definition
 `noise_mont_double p a (x:int,z:int) =
    ((x pow 2-z pow 2) pow 2 rem p, (&4*x*z*(x pow 2+a*x*z+z pow 2)) rem p)`;;
let noise_mont_square = new_definition
 `noise_mont_square p x <=> ?h:int. (h pow 2 == x) (mod p)`;;

let NOISE_MONT_DOUBLE_SIDE = prove
 (`!p a q. ?scale:int. (noise_mont_side a (noise_mont_double p a q) ==
        noise_mont_side a q * scale pow 2) (mod p)`,
  REWRITE_TAC[FORALL_PAIR_THM;noise_mont_side;noise_mont_double] THEN
  MAP_EVERY X_GEN_TAC [`p:int`;`a:int`;`x:int`;`z:int`] THEN
  EXISTS_TAC `&2*(x pow 2-z pow 2)*(x pow 4 + &2*a*x pow 3*z + &6*x pow 2*z pow 2 +
                &2*a*x*z pow 3 + z pow 4):int` THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC INT_RING);;

let NOISE_MONT_SQUARE_TRANS = prove
 (`!p a b c x y:int. (b == a*x pow 2) (mod p) /\ (c == b*y pow 2) (mod p)
    ==> (c == a*(x*y) pow 2) (mod p)`,
  REWRITE_TAC[INT_POW_2] THEN CONV_TAC INTEGER_RULE);;

let NOISE_MONT_EIGHT_SIDE = prove
 (`!p a q. ?scale:int.
     (noise_mont_side a (noise_mont_double p a (noise_mont_double p a (noise_mont_double p a q))) ==
       noise_mont_side a q * scale pow 2) (mod p)`,
  REPEAT GEN_TAC THEN
  let d=mk_comb(mk_comb(`noise_mont_double`,`p:int`),`a:int`) and q=`q:int#int` in
  let apply q=SPECL[`p:int`;`a:int`;q] NOISE_MONT_DOUBLE_SIDE in
  MAP_EVERY (fun (name,q)->X_CHOOSE_TAC(mk_var(name,`:int`))(apply q))
    ["k",q;"l",mk_comb(d,q);"m",mk_comb(d,mk_comb(d,q))] THEN
  EXISTS_TAC `(k*l)*m:int` THEN ASM_MESON_TAC[NOISE_MONT_SQUARE_TRANS]);;

let NOISE_MONT_SQUARE_CANCEL = prove
 (`!p a b scale:int. int_prime p /\ (b == a*scale pow 2) (mod p) /\ ~((b == &0) (mod p))
    ==> (noise_mont_square p b <=> noise_mont_square p a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides (scale:int))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`b:int`;`(a*scale pow 2):int`;`p:int`] INT_CONG_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_CONG_0_DIVIDES;INT_POW_2;INT_DIVIDES_LMUL];ALL_TAC] THEN
  SUBGOAL_THEN `coprime(scale:int,p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_PRIME_COPRIME_EQ;INT_COPRIME_SYM];ALL_TAC] THEN
  MP_TAC(SPECL[`scale:int`;`&1:int`;`p:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `cinv:int`) THEN
  REWRITE_TAC[noise_mont_square] THEN EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `h:int`) THENL
   [EXISTS_TAC `h*cinv:int`; EXISTS_TAC `h*scale:int`] THEN
  ASM_MESON_TAC[REWRITE_RULE[GSYM INT_POW_2] (INTEGER_RULE
   `!h b a k j p:int. (h*h == b) (mod p) /\ (b == a*(k*k)) (mod p) /\ (k*j == &1) (mod p)
                      ==> ((h*j)*(h*j) == a) (mod p)`);
    REWRITE_RULE[GSYM INT_POW_2] (INTEGER_RULE
   `!h b a k p:int. (h*h == a) (mod p) /\ (b == a*(k*k)) (mod p)
                    ==> ((h*k)*(h*k) == b) (mod p)`)]);;

let NOISE_MONT_TWIST_EIGHT = prove
 (`!p a q. int_prime p /\ ~noise_mont_square p (noise_mont_side a q)
    ==> let v = noise_mont_side a (noise_mont_double p a (noise_mont_double p a (noise_mont_double p a q))) in
         (~((v == &0) (mod p)) ==> ~noise_mont_square p v)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN MESON_TAC[NOISE_MONT_EIGHT_SIDE;NOISE_MONT_SQUARE_CANCEL]);;

let NOISE_MONT_AFFINE_SIDE = prove
 (`!p a h x z:int. (x == h*z) (mod p) ==>
     (noise_mont_side a (x,z) == noise_mont_side a (h,&1)*z pow 4) (mod p)`,
  REWRITE_TAC[noise_mont_side;INT_POW_2;INT_ARITH `z pow 4=(z*z)*(z*z):int`] THEN
  CONV_TAC INTEGER_RULE);;

let NOISE_MONT_FINITE_TWIST_SEPARATION = prove
 (`!p a q h x z. int_prime p /\ ~noise_mont_square p (noise_mont_side a q) /\
    noise_mont_double p a (noise_mont_double p a (noise_mont_double p a q))=(x,z) /\
    ~((z == &0) (mod p)) /\ ~((noise_mont_side a (h,&1) == &0) (mod p)) /\
    noise_mont_square p (noise_mont_side a (h,&1)) ==>
    ~((x == h*z) (mod p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL[`p:int`;`a:int`;`h:int`;`x:int`;`z:int`] NOISE_MONT_AFFINE_SIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((noise_mont_side a (x,z) == &0) (mod p))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`noise_mont_side a (x,z)`;`(noise_mont_side a (h,&1)*z pow 4):int`;`p:int`] INT_CONG_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`p:int`;`noise_mont_side a (h,&1)`;`(z pow 4):int`] INT_PRIME_DIVPROD_EQ) THEN
    MP_TAC(SPECL[`4`;`p:int`;`z:int`] INT_PRIME_DIVPOW) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_CONG_0_DIVIDES]) THEN
    ASM_REWRITE_TAC[INT_CONG_0_DIVIDES] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `noise_mont_square p (noise_mont_side a (x,z))` MP_TAC THENL
   [MP_TAC(SPECL[`p:int`;`noise_mont_side a (h,&1)`;`noise_mont_side a (x,z)`;`(z pow 2):int`]
      NOISE_MONT_SQUARE_CANCEL) THEN ASM_REWRITE_TAC[INT_ARITH `(z pow 2) pow 2 = (z:int) pow 4`];
    MP_TAC(SPECL[`p:int`;`a:int`;`q:int#int`] NOISE_MONT_TWIST_EIGHT) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]]);;
