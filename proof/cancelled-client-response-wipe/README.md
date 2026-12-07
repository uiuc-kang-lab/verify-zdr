# Authenticated cancellation and the returned response owner

An authenticated `Cancelled` response has status 2 and an initialized record length of ten. Its body slice is empty. On the selected client's ordinary returning path, the CLI refuses output, packages an error, and calls the real response destructor on the same descriptor it used to borrow the response. The final HOL theorem reaches the Rust deallocator with the original pointer, the original capacity and alignment one. Every capacity byte is zero and the descriptor length has been cleared. [Verified caller and destructor composition](join.ml) · [Linked binary binding](bindings.py)

The source lemma uses the original production `response_valid` predicate and the checked request effect's condition that the returned status equals byte nine. It proves the record contains the expected eight-byte request ID and no response body. The native constructor proof separately shows that code 2 and initialized length ten preserve the descriptor's pointer and capacity when the response is constructed, and set its status field to 2. The composed caller theorem begins after the successful request and the ordinary return from dropping the distinct encoded request. It requires the authenticated record and its valid moved response owner to be present at that cut. [Source lemma](cancel.rs) · [Production request](../../tee/nitro/src/protocol.rs) · [Prior owner proof](../client-buffer-lifetime/README.md)

| Selected client location | Checked outcome |
| --- | --- |
| Main at `0x38aad0` | Read the stored status at frame pointer minus 24 and pass the descriptor at frame pointer minus 48 to `Response::body`. |
| `Response::body` at `0x513518` | For the ten-byte record, return the original pointer plus ten and a body length of zero. |
| Output guard at `0x3890a8` | Status 2 takes the branch to the actual error constructor. The guard's only architectural events are its two control transfers. It performs no body access or stdout operation. |
| Error return to `0x38aaf4` | A nonzero error requests an eight-byte box. After normal allocation the caller stores the error in that box. |
| Main at `0x38ab0c` | Recompute frame pointer minus 48 and call the selected `Response` destructor at `0x389578`. Its original theorem is replayed and composed into the caller proof. |
| `__rust_dealloc` at `0x38b0c8` | The original capacity is at least ten. All its bytes are zero in architectural memory. The link register points back to the caller after the destructor call. |

The error constructor and the error-box allocator have explicit normal-return and memory-frame premises. They may use their private scratch and the caller-saved registers. The error value must be nonzero and the allocator must yield an eight-byte slot inside its writable region. That region excludes the response, its descriptor and the executed code. The guard proof covers the seven resolved instructions before the error constructor. The proof ends before deallocation itself. An interrupted thread or fatal termination before the proved cut has no guarantee of completed cleanup. [Native destructor evidence](../native-client-buffer-wipe/README.md)

## Replay

Use the selected client ELF, Verus toolchain, built HOL Light and stock ARM model from the parent proofs. Put the HOL OCaml toolchain on the path.

```sh
source scripts/env.sh
python3 -B proof/cancelled-client-response-wipe/check.py \
  --client "$REFERENCE_CLIENT" --hol "$HOL_LIGHT" --model "$S2N_BIGNUM"
```

The checker reproduces the original sixteen HOL exports, checks the caller exports in the same kernel process and runs the strict source lemma. It rejects a complete response substituted for cancellation, a shifted owner pointer, and a guard claimed to enter the eligible output path. [Checker](check.py)
