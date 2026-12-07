# Trusted-client buffer lifetime

The selected honest client's returned response owns an allocation distinct from its request record and response workspace. Dropping those two temporary buffers leaves the returned response due for cleanup. Borrowing the result for output leaves the same owner responsible. When ordinary scope exit runs and returns from that owner's destructor, the accounting discharges its obligation exactly once. The source evidence covers both published reference profiles. [Client](../../tee/nitro/src/bin/client.rs) · [Protocol adapter](../../tee/nitro/src/protocol.rs) · [Response type](../../tee/src/channel.rs)

| Point in the client | Outstanding plaintext owners |
| --- | --- |
| Prompt read or validation error | The prompt remains due until its destructor returns. |
| Encoding succeeds | The prompt and encoded request briefly coexist. The CLI explicitly drops the prompt before invoking the protocol adapter. |
| Adapter effect returns an error | The workspace and request record drop in reverse creation order. The caller then drops its encoded request. |
| A checked effect returns a response | The exact response allocation moves into the result. The workspace and record drop before the result returns to the CLI. The CLI explicitly drops the encoded request before it lends the response to the output function. |
| Application rejection, cancellation, failure, output error or success returns | The result owner drops on normal return. An interruption before this point can leave it live. |
| Execution stops during a destructor | The owner remains due. Only completed individual writes receive byte-level credit in the abstract pass. |

The original verified effect contract ties the status to byte nine and requires a valid response of at least ten bytes within the configured bound. The Verus proof uses the original response predicate to establish the adapter constructor's length and status conditions. Three defensive cases deliberately supply malformed success results at the fixture boundary to exercise the constructor's own error branch. [Effect contract](../../tee/boundary/src/effects.rs) · [Record predicate](../../tee/boundary/src/records.rs)

## What the byte count measures

Let `L` denote the encoded request length, `M` the negotiated response-body maximum, and `N` the validated response-record length. The prompt reserves 16,385 bytes and overlaps with `L` during encoding. At response promotion, the four concurrent declared extents are `L`, `L + 9`, `M + 10` and `N`. Their sum is `2L + M + N + 19`. Since `N ≤ M + 10`, the full-path bound is `max(16385 + L, 2L + 2M + 29)`. For the reference limits `L ≤ 16,392` and `M ≤ 61,440`, it reaches 155,693 bytes in a public synthetic success. A deployed response of that length has not been established. The accounting covers the five named request/response owners. Spare capacity, ciphertext, additional copies, stack temporaries and total process or protected memory have separate lifetimes. [Reference configuration](../../tee/nitro/src/config.rs)

The explicit `SecretBuffer::clear` zeroes the initialized slice and retains its length. Ordinary destruction instead invokes the `Zeroizing<Vec<u8>>` field. In the Cargo.lock-selected zeroize 1.8.2 source, its vector pass zeroes initialized elements, clears the length, then zeroes the spare-capacity slice. At that point the slice spans the original capacity. A ghost sequence models initialized and previously uninitialized slots. If the initial length was `l` and the second pass has completed exactly `k` byte writes in order, the first `max(l,k)` slots contain zero in the model and the later slots preserve their initial abstract values. Returning after all capacity writes covers every slot, subject to the source volatile-write contract. The fixture traces ordinary destructor return around the original Rust owner. It never examines freed storage. [Memory primitive](../../tee/src/memory.rs) · [Locked dependency](../../tee/Cargo.lock) · [Verus article](owners.rs)

## Reproduction

Source the repository's tool environment, then run the checker with the selected dependency archive available in the Cargo cache. An explicit archive path can be supplied with `--zeroize-crate`.

```sh
source scripts/env.sh
python3 -B proof/client-buffer-lifetime/check.py
```

The checker pins the same client and service digests as the published queue and receipt proofs, verifies the original source and selected toolchain, and invokes strict Verus with one worker. Its Rust fixture compiles the original prompt-reader, encoder, request function, response constructor and CLI ownership-bearing suffix with public substitutes for session and I/O effects. It runs all owner traces through the verified executable transition. Rust must reject use after move and an escaping borrow. Four deliberate Verus mutations must fail. The selected images identify the artifacts to which a subsequent native refinement would apply. Linking these Rust semantics to the native client's writes, proving eventual cleanup after a nonreturning interruption, and proving platform disposal remain open. [Queue evidence](../native-request-queue/README.md) · [Receipt evidence](../forwarded-offer-receipt/README.md) · [Compiler and source evidence](../request-header-source-view/README.md)
