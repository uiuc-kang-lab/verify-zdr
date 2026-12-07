(* Little-endian memory word for the 32 protocol-name bytes shared by both executables. *)
let noise_nk_protocol_name = new_definition
 `noise_nk_protocol_name:int256 =
    word 0x3635324148535f796c6f506168436168435f39313535325f4b4e5f6573696f4e`;;
