# Paired-client receipt prefixes at the peer socket

The peer can learn that a complete 36-byte receipt is queued before reading its first octet. In six fresh paired executions on QEMU `max` and `cortex-a53`, Linux `FIONREAD` returned 36 on the completed sibling's local socket. The controller then received four individual bytes, `00 00 00 20`. Its next availability call returned 32. Meanwhile the earlier client had a pending one-byte response-body receive and zero bytes available at its peer. The guest and socket identities, public fixture handshake inputs, and post-approval client runner match the earlier blocked-pair runs.

Three policies have the same first sixteen public observations. The first supplies the earlier client’s pending byte after reading the sibling's receipt header. It reads the earlier client’s entire receipt before the sibling's remaining body. The second waits for the sibling's complete receipt and reverses their observed completion order. The third half-closes the earlier client's input after the header. An explicit read on that peer returns EOF with zero receipt octets while the sibling’s body is still available. Only the second observed peer EOF ends the paired observation. The earlier client’s half-close and the first observed EOF remain visible as separate events.

The monitor exposes the actual endpoint, direction, returned bytes, explicit availability count, and EOF at the recording interface. On each lane the 52-byte first flight and 30-byte request are observed as completed read-exact groups. Every receipt octet is the result of an actual separate `recv(1)`. Each peer write is one returned `sendall`. All operations run on one controller thread. The controller sends the completed record to the compiled monitor and receives its acknowledgment before starting its next public operation. The selected live branch uses the monitor’s verified receipt guard. It has access to receipt bytes already read. Linux can buffer later bytes before that read.

Each paired run starts two separate processes from the selected linked post-approval fixture. Ordinary process exit and QEMU's outstanding syscall establish synchronization at the nominated samples. Timestamps, private client records, watched instructions and process exits are outside the reported stream. No hidden service-worker order is inferred. Frame construction uses public regression seeds. Physical hardware, an authorized deployed socket observer and a population of schedules remain separate obligations.

## Checked properties

`socket_prefix::Port::offer` refines the existing `stopped_public_observer::cut` for any rule on the common seed and seen items. It records an item once while the observer is active. Adding an availability report preserves both observed receipt prefixes, and a positive receipt read extends only its addressed lane by the exact returned bytes. Receipt offsets are grounded in the independently matched 52-byte first flight and 30-byte request on each selected client. `release_guards` returns the exact four-byte-header and whole-36-byte conditions. The erased monitor’s acknowledgment is compared after every actual action against an independent fold. Every public stopping length, from the empty prefix to the paired EOF, is also replayed with a malformed suffix after the selected stop. Each profile has 231 such stopped replays across its three live traces.

The earlier archive supplies the frame and endpoint commitments and the held guest’s syscall totals. The one-byte reads, availability samples, alternative interleavings and both explicit EOF observations are fresh. The comparison covers only these paired native fixture executions. The record includes no deployment probability.

## Replay

Source `scripts/env.sh` and run the following with the pinned AArch64 client, Clang, LLD, QEMU and Python dependencies (Capstone, pyelftools and cryptography). Use `--sources` to point a sparse proof checkout at a complete repository. The host must permit local Unix socketpairs and the Linux `FIONREAD` operation. No external address or device is used.

```bash
python3 -B proof/paired-socket-prefix-projection/check.py "$CLIENT_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --check
```
