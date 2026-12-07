(* The accepted branch retains the original output pointer and return address
   while it tests the two halves of the shared point. *)
let CANDIDATE_NOISE_WRITER_RECORD_GATE =
  noise_writer_shared_gate
   [`read X20 s=dst /\ read(memory :> bytes64(word_add ms (word 5432))) s=lr`];;
