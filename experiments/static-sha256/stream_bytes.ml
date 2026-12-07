(* Bytewise images used by the cached prefix and generated-block tail. *)
let chacha20_stream_bytes = new_definition
 `chacha20_stream_bytes p n (f:num->byte) s <=>
    !j. j < n ==> read (memory :> bytes8(word_add p (word j))) s = f j`;;
