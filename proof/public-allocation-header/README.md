# Obtaining the first request header from a public allocation observation

The selected stock ARM64 client requests a byte-aligned allocation of exactly `body.len() + 25` before sealing an issued request. That quantity is the unsigned length encoded in the four-byte header. For both reference profiles the body ranges from 8 through 16,392 bytes. A slot with timely, authorized access to the allocation and subsequent control-flow observations can offer that header without possession of the request, ciphertext, private receiver or seal ticket. [V1 exposure boundary](../../assurance/security-experiment.md) · [Selected native encoding](../native-encoder-access/README.md)

| Selected client event | What the online policy can do |
| --- | --- |
| Call at `0x38a080` to `0x38b0d0` | Recognize the next requested allocation layout on the registered thread. |
| Exact requested size, then the nonnull branch after allocator return from `0x38a084` to `0x38a088` | Retain the size on that connection and generation. Other connections can interleave. The null branch or a reported gap closes this candidate. |
| First header branch from `0x384130` to `0x384144` | Release the one-use permit on synchronous delivery of this reached edge. Sealing can still fail after allocation. |
| Each original raw call | Offer the full remaining suffix through the same writer and recorder. Advance by its returned count, retain the cursor on interruption, terminate on zero or failure, or stop before another call. |

The capture automaton uses constant memory per registered slot and constant work per delivered row after route lookup. The downstream writer and recorder have their own costs. Histories used in specifications are erased. This sufficient policy requires ordered, faithful delivery of the requested byte count and site/thread attribution, including an honest indication of projection gaps. A page size or an undifferentiated allocator statistic cannot supply the specified observation. The same occurring events with later delivery of the header edge produce a different decision. The repository TCP/vsock relay copies network bytes and supplies no client-local allocation feed. Actual origin, delivery deadline and elapsed time of all required V1 observations remain deployment obligations. Other timely V1 observations could determine the length. [Relay source](../../tee/nitro/src/bin/relay.rs) · [Per-slot policy](capture.rs)

At a reached returned prefix the public driver can stop with its original writer and monitor. Alternatively it can bind a subsequently posted packet after checking slot, generation and exact length, retaining the returned checkpoint. Continuing the genuine application requires the matching honest wire packet, honest private receiver and separately established matching-key responder. The receipt and private-result theorem uses that actual issued continuation. A pending raw call may have peer-visible effects before its return. Those effects and arbitrary failure suffixes require their own evidence. [Public adapter](public.rs) · [Original transfer](../issued-header-transfer/README.md) · [Concurrent bank](../returned-header-bank/README.md)

## Conditional separation at the deadline

The original joint ideal activation factors the prediction through the host history, explicit signal, simulator state and tape, and actual functionality release. A coupled pair can use different honest commands, private replies and functionality coins. For the original stopped header/receipt test, compare two equally likely menu inputs that require different prefixes at a chosen cut. Count a pair as overlapping only when its full available simulator information agrees and both observed prefixes were irrevocably determined by that same rule and tape. Later bytes and private replies may differ. A partial write with intervening observations needs a valid deadline witness for the bytes to which the argument is applied. [Joint experiment](../ideal-attestation/joint_environment.rs) · [Deadline proof](deadline.rs)

For total pair weight `M > 0`, overlap weight `B`, and number of real rejections `F` counted with those same two-arm weights, the absolute acceptance gap is at least `max(0, B - F) / (2 M)`. This assumes genuine coupled marginals, including an independent private menu choice and the actual observer's checkpoints. No deployed value for these masses is certified. For genuinely observed timely lengths, a returned prefix agrees with the original menu test and the remaining verdict is its original final-length predicate. The ordinary fixture evaluates the original verdict at both the third- and fourth-byte deadlines. [Checker](check.py) · [Ordinary cases](vectors.rs)

The checker replays the selected binary with two SMT backends, checks the full staged crate with strict Verus, falsifies altered deadline, routing and packet checks, and runs the pinned offline Snow fixture twice. It binds both service images and their common client. Run it with the repository toolchain and native-analysis dependencies.

```sh
source scripts/env.sh
python3 -B proof/public-allocation-header/check.py --client /path/to/selected/client.elf
```
