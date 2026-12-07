# Inline response buffer through the candidate's authenticated transport

The combined private-ingress guest enrolls client `e52a72f9…`. The
worker calls `PaddedAwaiting::read_and_deliver` at 0xa7d510 with a 50-byte
inline wire slice, a separate 30-byte scratch allocation, and a separate
26-byte response allocation. The live caller replay carries these pointers
across the compiled call. The receive witness starts there, instantiates
the established receive session, and runs the actual reader through the
first instruction boundary of the ChaChaPoly provider at 0xd14180.

The receive witness keeps the 32-byte directional key and all 46 received
ciphertext bytes symbolic. The four-byte network length prefix denotes 46.
Each positive kernel return must write to the next prefix of the original
inline slice on the caller's actual descriptor. At the provider entry the
reader has installed that same key, selected nonce zero and empty associated
data, and points exactly four bytes into the inline slice. Its ciphertext and
plaintext extents are 46 and 30 respectively. This execution assumes the
reported successful receive grants, an established unused receive state, and
the stated warm libc resolver and thread-state class.

| Successful kernel returns | Candidate instructions before provider entry |
|---|---:|
| 50 | 405 |
| 4, 17, 29 | 601 |
| Fifty one-byte returns | 5,207 |

Run `check_stack_receive_entry.py COMBINED_CLIENT` in the Triton proof
environment. Moving the ciphertext start by one byte or changing its nonce
fails the ABI checks.

Run `check_stack_transport_relocation.py ORIGINAL_CLIENT COMBINED_CLIENT`
in the same environment for the remainder of the transport correspondence.
The checker reconstructs the two ordered paths from the original enrolled
worker's Verus ordinal tables. At every witnessed PC it checks the candidate
symbol and offset, opcode, non-address operands, direct transfers, relative
address operands, immutable memory loads, and GOT relocation targets. It
checks every fall-through and return plus the recorded indirect target pairs.
Replacing the copy resolver by the fill resolver fails even though both
instructions still use a correctly encoded indirect call.

From reader entry through its own RET the authentic path maps to 8,574
candidate instructions and the rejected-tag path to 6,836. The single-grant
405-instruction prefix exactly matches the live replay. Across both paths
the correspondence checks 3,489 distinct instructions and 88 relative
operand references. The rest of each path is a relocated schedule conditional
on matching predicate outcomes, runtime data and dynamic dispatch, including
48 distinct indirect or IFUNC edges on success and 44 on rejection. It does
not establish that the candidate actually executes all those later sites on
every allocation, CPU or scheduler outcome. Caller stack/heap absolute
addresses differ between the two images. This comparison concerns instructions
and relocated static operands; it cannot transfer certificates about ordered
absolute memory addresses wholesale.

[Combined caller and provider](stack-response-wire.md) ·
[Private ingress hardware qualification](private-ingress-fixture/README.md)
