(* The differential caller needs its saved registers and copied BB limbs after the arithmetic cuts. *)
let CANDIDATE_DALEK_FIELD_SETUP_LIVE = prove
 (`!pc sp p q difference x z u w fp lr r19 r20 r21 r22 r23 r24 r25 r26 r28.
    aligned 16 sp /\ nonoverlapping (sp,880) (word pc,960) /\
    nonoverlapping (sp,880) (p,80) /\ nonoverlapping (sp,880) (q,80) /\
    (!i. i<5 ==> x i < 2 EXP 52 /\ z i < 2 EXP 52 /\ u i < 2 EXP 52 /\ w i < 2 EXP 52)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc /\ read PC s = word pc /\
          read SP s = word_add sp (word 880) /\ C_ARGUMENTS [p;q;difference] s /\
          read X29 s=fp /\
          read X30 s=lr /\
          read X28 s=r28 /\
          read X26 s=r26 /\
          read X25 s=r25 /\
          read X24 s=r24 /\
          read X23 s=r23 /\
          read X22 s=r22 /\
          read X21 s=r21 /\
          read X20 s=r20 /\
          read X19 s=r19 /\
          dalek_field51_at p x s /\ dalek_field51_at (word_add p (word 40)) z s /\
          dalek_field51_at q u s /\ dalek_field51_at (word_add q (word 40)) w s)
     (\s. read PC s = word_sub (word pc) (word 776) /\ read X30 s = word(pc+380) /\
          read SP s = sp /\ read X19 s = q /\ read X20 s = p /\ read X21 s = difference /\
          read(memory :> bytes64(word_add sp (word 784))) s=fp /\
          read(memory :> bytes64(word_add sp (word 792))) s=lr /\
          read(memory :> bytes64(word_add sp (word 800))) s=r28 /\
          read(memory :> bytes64(word_add sp (word 816))) s=r26 /\
          read(memory :> bytes64(word_add sp (word 824))) s=r25 /\
          read(memory :> bytes64(word_add sp (word 832))) s=r24 /\
          read(memory :> bytes64(word_add sp (word 840))) s=r23 /\
          read(memory :> bytes64(word_add sp (word 848))) s=r22 /\
          read(memory :> bytes64(word_add sp (word 856))) s=r21 /\
          read(memory :> bytes64(word_add sp (word 864))) s=r20 /\
          read(memory :> bytes64(word_add sp (word 872))) s=r19 /\
          read X23 s=word_add sp (word 496) /\
          read X26 s=word_add sp (word 216) /\
          read X29 s=word_add sp (word 784) /\
          read X22 s=word 36028797018963952 /\
          read X24 s=word 36028797018963664 /\
          read X25 s=word 19 /\
          C_ARGUMENTS [word_add sp (word 56);word 1] s /\ read X8 s = word_add sp (word 216) /\
          dalek_field51_at (word_add sp (word 56)) (\i. x i + z i) s /\
          dalek_field51_at (word_add sp (word 96)) (dalek_field51_diff x z) s /\
          dalek_field51_at (word_add sp (word 136)) (\i. u i + w i) s /\
          dalek_field51_at (word_add sp (word 176)) (dalek_field51_diff u w) s)
     (MAYCHANGE [PC;SP;X0;X1;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X22;X23;X24;X25;X26;X29;X30] ,,
      MAYCHANGE [memory :> bytes(sp,880)] ,, MAYCHANGE [events])`,
  DALEK_FIELD_SETUP_TAC);;

let CANDIDATE_DALEK_SQUARE_DIFF_LIVE = prove
 (`!pc sp aa bb. aligned 16 sp /\ nonoverlapping (sp,880) (word pc,960) /\
      (!i. i<5 ==> aa i < 2 EXP 52 /\ bb i < 2 EXP 52)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc /\ read PC s = word(pc+396) /\
           read SP s = sp /\ read X26 s = word_add sp (word 216) /\
           read X22 s = word 36028797018963952 /\ read X24 s = word 36028797018963664 /\
           read X25 s = word 19 /\ dalek_field51_at (word_add sp (word 216)) aa s /\
           dalek_field51_at (word_add sp (word 256)) bb s)
      (\s. read PC s = word(pc+1092) /\ read X30 s = word(pc+536) /\ read SP s = sp /\
           C_ARGUMENTS [word_add sp (word 56);word_add sp (word 176)] s /\ read X8 s = word_add sp (word 336) /\
           read(memory :> bytes64(sp)) s=word(bb 0) /\
          read(memory :> bytes64(word_add sp (word 8))) s=word(bb 1) /\
          read(memory :> bytes64(word_add sp (word 16))) s=word(bb 1) /\
          read(memory :> bytes64(word_add sp (word 24))) s=word(bb 2) /\
          read(memory :> bytes64(word_add sp (word 32))) s=word(bb 3) /\
          read(memory :> bytes64(word_add sp (word 40))) s=word(bb 4) /\
          dalek_field51_at (word_add sp (word 296)) (dalek_field51_diff aa bb) s)
      (MAYCHANGE [PC;X0;X1;X8;X9;X10;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4] ,,
       MAYCHANGE [memory :> bytes(sp,48);memory :> bytes(word_add sp (word 296),40)] ,, MAYCHANGE [events])`,
  DALEK_SQUARE_DIFF_TAC);;

let CANDIDATE_DALEK_CROSS_MIX_LIVE = prove
 (`!pc sp da cb. aligned 16 sp /\ nonoverlapping (sp,880) (word pc,960) /\
      (!i. i<5 ==> da i < 2 EXP 52 /\ cb i < 2 EXP 52)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc /\ read PC s = word(pc+552) /\
           read SP s = sp /\ read X22 s = word 36028797018963952 /\ read X24 s = word 36028797018963664 /\
           read X25 s = word 19 /\ dalek_field51_at (word_add sp (word 336)) da s /\
           dalek_field51_at (word_add sp (word 376)) cb s)
      (\s. read PC s = word_sub (word pc) (word 776) /\ read X30 s = word(pc+720) /\ read SP s = sp /\
           C_ARGUMENTS [word_add sp (word 416);word 1] s /\ read X8 s = word_add sp (word 496) /\
           dalek_field51_at (word_add sp (word 416)) (\i. da i + cb i) s /\
           dalek_field51_at (word_add sp (word 456)) (dalek_field51_diff da cb) s)
      (MAYCHANGE [PC;X0;X1;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X30] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 416),80)] ,, MAYCHANGE [events])`,
  DALEK_FIELD_CROSS_MIX_TAC true);;
