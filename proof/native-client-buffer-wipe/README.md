# Native erasure of the selected client's owned vectors and responses

For both reference releases, the trusted client contains two ordinary 80-byte AArch64 destructors. One destroys a `Zeroizing<Vec<u8>>`. The other destroys the wiping storage in a returned `Response`. For each function, a HOL Light theorem starts at the actual first instruction with a valid vector descriptor. With positive capacity, execution reaches the linked Rust deallocator entry with every byte of the allocation zero in architectural memory and its vector length reset. With zero capacity, execution returns directly to the original caller. [HOL Light article](drop.ml) · [Original owner and control-flow evidence](../client-buffer-lifetime/README.md)

| Native path | Architectural effect |
| --- | --- |
| Load descriptor | Read the pointer at offset 8 and initialized length at offset 16. |
| First pass | Store a zero byte at each index from 0 through initialized length minus one. An empty initialized slice skips this pass. |
| Length reset | Read the capacity at offset 0 and store eight zero bytes in the descriptor's length field. |
| Second pass | Store a zero byte at each index from 0 through capacity minus one. This covers previously initialized bytes again, then the original spare slots. |
| Nonempty handoff | Branch to `__rust_dealloc` with the original pointer, capacity and alignment one. Preserve the caller's link register. |
| Empty handoff | Return to the caller after clearing the descriptor length. Both byte loops perform zero stores. |

The machine proof requires disjoint code, the 24-byte descriptor, and the allocation, with initialized length at most capacity, capacity below 2⁶³ and a nonwrapping end address. The two parametric loop invariants establish prefix zeroing. A separate single-step theorem for each store instruction proves its exact one-byte store event at the addressed index. The full entry theorem confines memory changes to the allocation and the descriptor length field. It stops before the deallocator executes. The selected client bytes retain the stores required by the locked zeroize implementation. Its source compiler fence gives no hardware ordering or physical erasure claim here. [ELF binding](binding.py) · [Locked source and scope](../client-buffer-lifetime/README.md)

The checker searches the executable load segments for direct branches to either destructor. It finds four calls to the vector destructor and two to the response destructor, all inside the selected client main. Each call has its own architectural proof of its target, link and preserved owner argument. The call locations correspond to the prompt after successful encoding, the request body after a successful request, prompt and request-body error continuations, and the two post-output response paths. The binary also contains privately inlined cleanups inside the protocol adapter. Their preservation and the validity and reachability of every concrete owner descriptor at these calls remain separate proof obligations. [Ordinary client](../../tee/nitro/src/bin/client.rs) · [Protocol adapter](../../tee/nitro/src/protocol.rs)

An interruption before the proved cut can leave only a prefix overwritten. Asynchronous cleanup, recollection of other copies, physical persistence and allocator behavior require their own evidence. The checker reads the published executable and symbol table as files and evaluates the stock ARM transition system on symbolic states.

## Replay

Use the selected client executable, the repository's pinned built HOL Light revision `096417cac706ff0818f739bbc19f2ed499e43283`, and the stock s2n-bignum ARM model at `3ab28d28cda13171b41b572cb97091d9737810b9`. Put their OCaml build tools on the path.

```sh
python3 -B proof/native-client-buffer-wipe/check.py \
  --client "$REFERENCE_CLIENT" --hol "$HOL_LIGHT" --model "$S2N_BIGNUM"
```

The checker authenticates the full client, the inlined stock ARM semantics, the native HOL core and the source evidence. A fresh process replays 16 closed theorem exports and checks the allowed axioms. Two altered postconditions must fail, one claiming a nonzero stored byte and the other claiming execution has stepped past the deallocator entry. [Checker](check.py)
