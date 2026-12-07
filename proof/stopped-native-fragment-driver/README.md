# Stopping during the native client's second handshake flight

A host observing the selected client's socket-read returns can retain a partially read Noise flight, an observed zero return, and all earlier public events. For a fixed public candidate flight, the additional error in the full-byte application theorem is exactly the ticket mass on which **bytes returned before the observer stops disagree with the candidate**. A difference confined to the unread suffix costs zero on that ticket. [Finite-law theorem](fragment.rs) · [Full-byte application theorem](../observed-full-byte-driver/README.md)

## Observation and mathematical result

The addressed operation is the client's positive-demand read of its framed 48-byte second flight. A return can provide up to the remaining four-byte header, then up to the remaining 48-byte body. Each positive return publishes one fragment with its exact bytes and read boundary. The alphabet covers nonnegative returns. Observing EINTR, other errors, syscall addresses or elapsed time requires a corresponding larger observation law. A zero return publishes one empty fragment. At active exhaustion the word simply ends. A read that has not yet returned provides no item. EOF closes the selected read and leaves the global terminal flag clear. A public rule can stop on the EOF or earlier, including on the previously observed first flight. The observer examines the entire returned fragment at that boundary. The stopped cuts keep the prior public history from the same execution. [Original client cursor and scheduler](../native-partial-handshake-stop/README.md)

The public reference supplies the 52 bytes of one candidate second flight, common to both comparisons and fixed independently of the future returned bytes. The decoder uses only the prior public offset, the returned length and the addressed label. It makes a single bounded slice copy for each accepted label. The executable cursor distinguishes unsupported labels, an already closed read and an actual decoded return. A valid EOF remains visible even though the concatenated payload stays the same. The host can distinguish a pending cutoff from EOF with a test on the number or contents of the observed read items.

For every legal fragment word and arbitrary adaptive public rule, `stopped` proves that the first-error predicate in the existing literal observer is false exactly when the concatenation of the **stopped** read bytes is a prefix of the candidate. This holds even if an incorrect reconstructed byte changes the decoder's own stopping time. `eof_visible` proves the exact post-EOF cut and preservation of the first-error index. `counted` invokes the previous two oriented vote inequalities and replaces their error mass, including for repeated and zero-weight tickets. The equality can be substituted independently for each corresponding arm's error numerator in `literal_application::complete`. This keeps the original issuer and packet costs and its single packet comparison. [Observation and executable cursor](fragment.rs) · [Application composition](../observed-full-byte-driver/application.rs)

## Independent execution check

Both pinned responders reproduce the same published 48-byte fixture reply on QEMU Max and Cortex-A53. On each CPU the unchanged linked client reader receives every proper prefix of that framed reply through a local socket with a write-side EOF, plus a complete-frame control. The parent harness verifies the complete first flight, each observed demand and return count, and the actual client return. The checker sends that same ordered word to the compiled genuine packet scheduler and the compiled full-byte observer. The fixture computes each fragment from the actual returned count and the ordered bytes sent on that socket. It retains the observed first flight in every observer result. [Native fixture](native.py) · [Compiled comparison](runner.rs)

The independently built table includes all 53 fixture cut positions before selecting the execution under test. It uses a candidate that is exactly right, a candidate differing only in the first payload byte, and one differing only in the last byte. Only the candidate is changed. The native sources all receive the original public fixture. On the 53 unit-weight cases per CPU, a candidate differing at the last byte incurs one charge with an always-running observer. Changing only the fifth byte charges 48 cases. Stopping on the retained first flight avoids both charges. The checker compares the actual and simulated complete observation independently at every earlier return boundary, including cuts before an eventual EOF and a rule that stops according to the returned payload. The confirmed EOF leaves the scheduler with its genuine earlier first-flight call and zero later calls on that owner.

This is the public read-return surface of an addressed fixture endpoint. A relay's completed frame, returned send group and peer's actual reads have different observation boundaries. Applying the bound to another host requires faithful access to this surface, actual fragment length words for the same positive source rows, one common decoder and observer, and a justified law for subsequent inputs and scheduling. The two emulated CPUs and the assigned unit weights describe the fixture. Other owners can continue after this EOF. The remaining application, timing, storage, key and private observation assumptions retain their original scope.

## Replay

With the project Python native dependencies, pinned Verus and Rust, LLVM, and a local Unix-socket-capable workspace, run

```sh
source scripts/env.sh
python3 -B proof/stopped-native-fragment-driver/check.py --check \
  --client "$TRUSTED_CLIENT" --original "$ORIGINAL_SERVICE" --framed "$FRAMED_SERVICE" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64"
```

The optional `--sources` argument points a sparse leaf at the complete repository.
