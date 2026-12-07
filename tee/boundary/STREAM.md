# Checked stream adapter

`src/stream.rs` implements the exact-read and write-all loops used by the Nitro
server and client protocol paths in `../nitro/src/protocol.rs`. These paths now
instantiate `Checked<StreamIo<_>>`; they no longer trust the standard library's
`read_exact` or `write_all` loops to establish the protocol's I/O contract.

## Proved properties

The executable loops maintain the number of bytes transferred and their exact
relationship to the original argument. Under the single-call contracts below:

- A successful `read_exact` fills the complete destination with exactly the
  bytes received in order. On failure, every byte already received remains in
  the corresponding destination prefix. Neither path writes application bytes.
- A successful `write_all` emits exactly the supplied bytes in order. On any
  failure it emits only a prefix of those bytes. Previously emitted bytes are
  never duplicated when a short write or interruption causes another call.
- `Checked<S>` satisfies the existing `effects::Io` contract, so the checked
  protocol framing and approved-emission proofs apply to the resulting stream.

The executable control flow completes empty reads and writes without a primitive
call, treats zero progress on a nonempty request as failure, retries interrupted
operations on the untransferred suffix, and stops on other errors. These concrete
retry/stop choices have runtime tests; the formal contracts establish transfer
safety and exactness on reported success. The proof deliberately
does not promise termination, eventual transfer, or network availability: an
attacker or OS can interrupt a call forever or never return from it. The loop
invariants establish safety for each finite execution prefix.

## Remaining native premise

`Raw` has only `read_once`, `write_once`, and `flush_once` operations. Its ghost
state records the cumulative application bytes received and emitted.

| Primitive outcome | Assumed native behavior |
| --- | --- |
| `read_once: Progress(n)` | `n` is within the destination length; exactly its first `n` returned bytes were received; no application bytes were emitted. |
| `write_once: Progress(n)` | `n` is within the supplied length; exactly the first `n` supplied bytes were emitted; no input bytes were received. |
| `Interrupted` or `Failed` | No input/output transfer occurred. A read may modify its supplied destination, so the checked loop does not rely on untouched unread bytes. |
| `flush_once` | No application bytes are emitted or received, whether it succeeds or fails. |

This is the interpretation of the deployed unbuffered TCP/VSOCK streams. The
VSOCK dependency's `Read` and `Write` implementations delegate to `recv` and
`send`, and its flush is a no-op. The error-kind mapping and those native calls
remain trusted, as do the OS, compiler, and memory-safety assumptions in the
main assurance inventory. Successful partial transfers are represented by a
positive count; errors represent zero transfer. A failure after earlier
successful calls can still leave a nonempty emitted prefix, which the checked
loop and the enclosing framing proof retain.

The Rust bounds `Read + Write` alone do not establish these contracts. A
buffered writer whose flush emits bytes, or an arbitrary custom implementation
that emits data from a read, does not meet this premise. Compatibility callers
must supply implementations with the same behavior; the production entrypoints
use the audited unbuffered stream types.

## Reproducible checks

From the repository root:

```sh
source scripts/env.sh
bash tee/boundary/verify.sh
python3 tee/boundary/check-stream-proofs.py
cargo test --manifest-path tee/Cargo.toml -p confined-boundary --test stream --locked --offline
cargo test --manifest-path tee/Cargo.toml -p confined-nitro protocol::tests --locked --offline
cargo test --manifest-path tee/Cargo.toml -p confined-nitro --test observable_writes --test session --locked --offline
```

The stream proof adds nine checked obligations. The mutation checker rejects
twelve semantic regressions involving skipped, repeated, or miscounted bytes,
and false success after EOF, zero progress, interruption, or failure. Compiler
errors, timeouts, and solver-budget exhaustion do not count as rejection.
Six runtime stream tests cover every partial failure cut in representative
reads, writes, and complete frames, plus interrupted operations, empty buffers,
zero progress, and flush failure. A Nitro unit test runs the actual native
adapter with interrupted, one-byte reads and writes. Existing observable-write
and encrypted-session tests exercise the integrated protocol paths.
