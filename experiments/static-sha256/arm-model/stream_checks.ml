(* Decode and execute the two instruction forms used to clean up four bytes
   after the vectorized stream XOR. Load with the stream-tail supplement. *)
needs "arm/proofs/base.ml";;

let ARM_STREAM_TAIL_DECODE = prove
 (`decode (word 0x0e001800) = SOME (arm_UZP1_8B Q0 Q0 Q0) /\
   decode (word 0x0e0418a0) = SOME (arm_UZP1_8B Q0 Q5 Q4) /\
   decode (word 0xbc404541) = SOME (arm_LDR (SREG 1) X10 (Postimmediate_Offset (word 4))) /\
   decode (word 0xbc404561) = SOME (arm_LDR (SREG 1) X11 (Postimmediate_Offset (word 4))) /\
   decode (word 0xbc5fc561) = SOME (arm_LDR (SREG 1) X11 (Postimmediate_Offset (word 18446744073709551612)))`,
  CONV_TAC (ONCE_DEPTH_CONV DECODE_CONV) THEN REWRITE_TAC[]);;

let ARM_STREAM_TAIL_DECODE_BOUNDARIES = prove
 (`decode (word 0x0ec01800) = NONE /\
   decode (word 0x0e401800) = NONE /\
   decode (word 0x0e005800) = NONE /\
   decode (word 0xbc004541) = NONE`,
  CONV_TAC (ONCE_DEPTH_CONV (GEN_REWRITE_CONV I [decode] THENC BITMATCH_SEQ_CONV)) THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let arm_stream_uzp_mc = define_word_list "arm_stream_uzp_mc"
  `[word 0xa0;word 0x18;word 0x04;word 0x0e]:byte list`;;
let arm_stream_ldr_mc = define_word_list "arm_stream_ldr_mc"
  `[word 0x41;word 0x45;word 0x40;word 0xbc]:byte list`;;
let ARM_STREAM_UZP_EXEC = ARM_MK_EXEC_RULE arm_stream_uzp_mc;;
let ARM_STREAM_LDR_EXEC = ARM_MK_EXEC_RULE arm_stream_ldr_mc;;

let arm_stream_even_bytes = new_definition
 `arm_stream_even_bytes (v:int128) =
    word_join (word_join (word_subword v (48,8):byte) (word_subword v (32,8):byte):int16)
              (word_join (word_subword v (16,8):byte) (word_subword v (0,8):byte):int16):int32`;;

let ARM_STREAM_UZP1_8B_LANES = prove
 (`!pc left right. ensures arm
    (\s. aligned_bytes_loaded s (word pc) arm_stream_uzp_mc /\ read PC s = word pc /\
         read Q5 s = left /\ read Q4 s = right)
    (\s. read PC s = word (pc+4) /\
         read Q0 s = (word_zx (word_join (arm_stream_even_bytes right) (arm_stream_even_bytes left):int64):int128))
    (MAYCHANGE [PC] ,, MAYCHANGE [Q0])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC ARM_STREAM_UZP_EXEC [1] THEN
  REWRITE_TAC[arm_stream_even_bytes;usimd2;usimd4] THEN CONV_TAC (DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_BLAST);;

let ARM_STREAM_LDR_S_POST = prove
 (`!pc src value trace. ensures arm
    (\s. aligned_bytes_loaded s (word pc) arm_stream_ldr_mc /\ read PC s = word pc /\
         read X10 s = src /\ read (memory :> bytes32 src) s = value /\ read events s = trace)
    (\s. read PC s = word (pc+4) /\ read X10 s = word_add src (word 4) /\
         read Q1 s = (word_zx value:int128) /\ read events s = CONS (EventLoad (src,4)) trace)
    (MAYCHANGE [PC;X10] ,, MAYCHANGE [Q1] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC ARM_STREAM_LDR_EXEC [1] THEN CONV_TAC WORD_BLAST);;

(* The checker extracts this symbol from the authenticated ELF; the execution
   array requires a decoder theorem for each of its 227 four-byte instructions. *)
let stream_tail_apply_mc = define_word_list "stream_tail_apply_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_AEAD_STREAM_APPLY_BIN")));;
let STREAM_TAIL_APPLY_EXEC = ARM_MK_EXEC_RULE stream_tail_apply_mc;;
let () =
  let instructions = snd STREAM_TAIL_APPLY_EXEC in
  if Array.length instructions <> 908 then failwith "unexpected stream wrapper length";
  for i = 0 to 226 do
    if instructions.(4*i) = None then failwith ("missing stream decode at offset " ^ string_of_int (4*i))
  done;;

let ARM_STREAM_LINKED_CLEANUP_BYTES = prove
 (`LENGTH stream_tail_apply_mc = 908 /\
   SUB_LIST (576,4) stream_tail_apply_mc = [word 0x41;word 0x45;word 0x40;word 0xbc] /\
   SUB_LIST (596,4) stream_tail_apply_mc = [word 0x00;word 0x18;word 0x00;word 0x0e] /\
   SUB_LIST (792,4) stream_tail_apply_mc = [word 0x61;word 0x45;word 0x40;word 0xbc] /\
   SUB_LIST (812,4) stream_tail_apply_mc = [word 0x00;word 0x18;word 0x00;word 0x0e]`,
  REWRITE_TAC[fst STREAM_TAIL_APPLY_EXEC;stream_tail_apply_mc] THEN
  CONV_TAC (ONCE_DEPTH_CONV SUB_LIST_CONV) THEN REWRITE_TAC[]);;
