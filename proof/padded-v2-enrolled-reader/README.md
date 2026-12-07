# Read outcomes on the enrolled V2 prompt pipe

The Linux adapter owns one checked nonblocking pipe descriptor. On a poll
for the enrolled address with the descriptor still open, it attempts one
read into a 64-byte buffer. A poll for a foreign address leaves the stream
alone. It passes the result to the verified reader and drops the descriptor
on EOF, a malformed record, or a fatal error. The caller can deliver the
returned typed notice before making the original stock request selection.
[Linux adapter](live.rs) · [Verified reader](read.rs)

| Read outcome | Gate and notice |
| --- | --- |
| Would block or interrupted | Keep the gate exactly as it was and deliver no notice. |
| Positive bytes | Feed the original parser once. Only the transition from pending to a complete enrolled record yields a notice. Malformed input retires the reader. |
| EOF | Drop the reader. A truncated record yields invalid data. A previously completed record retains its ready or spent slot for the original request decision. |
| Fatal error | Stop the gate and return the original I/O error. |

For any finite sequence on one enrollment, the read calls can return
**at most 114 bytes across at most 51 positive reads**, with at most one
typed notice. Before the retiring read, every positive chunk must still
fit the canonical record or one of its prefixes, which together account
for at most 50 bytes. The retiring read can contribute another 64 bytes.
The proof charges that whole last chunk even if the parser rejects it
before inspecting a byte. An unlimited sequence of would-block results
costs zero positive-read units. Its syscall, scheduling and timing costs
depend on how often the host polls and on the platform.
[Wire parser byte-update bound](../padded-v2-wire-byte-work/README.md)

The full replay strengthens the imported notice function's proof
postcondition to expose its original input, live flag and slots. It
recompiles the original body against that postcondition. A finite trace
retains the remaining byte, positive-read and notice budgets while the
descriptor is open and discards them at retirement. Its application to
Linux requires the original descriptor and publisher custody, actual
read results, a single enrolled lifetime, and the correct decision cut.
The status and typed notice are trusted adapter results. This proof
introduces no new V2 disclosure.
[Original notice proof](../padded-v2-enrolled-notice-count/README.md)

## Replay

Select the qualified Verus launcher and tools directory. Supply the
authenticated boundary and roster exports.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-enrolled-reader/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Strict receipt](evidence.json) · [Focused x86-64 pipe replay](x86/README.md)
