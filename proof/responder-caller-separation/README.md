# The responder constructor at its native call site

The selected original and framed ARM64 services pass the receiver, private scalar and binding from their active stack frames to `build_responder`. For an invocation whose two caller frames belong to the process stack and whose ELF mappings retain their own addresses, HOL Light discharges all 30 pairwise separation checks in the [constructor overlay theorem](../service-handshake-profile-transfer/README.md). Starting at the final six instructions of `server::start`, ARM execution reaches the actual constructor, with the source memory intact, then reaches the saved return PC `0xb0e724` with the original constructor's Noise results. The separate profile-overlay conclusion applies to that same called state. [Kernel article](caller.ml) · [Checked receipt](evidence.json)

## Tracing the arguments

The checker follows the worker at `0xb05778` to its call of `server::start` at `0xb0599c`, then follows `server::start` at `0xb0e428` to its call of the constructor at `0xb0e720`. The worker allocates 2,176 bytes and `start` allocates another 1,136 bytes. Let B be the constructor's incoming SP, which is also the bottom of the two active caller frames. Worker entry SP is B+3,312 and the worker's own frame SP is B+1,136. These symbolic identities hold for every stack address covered by the caller analysis. [Caller checker](native.py)

| Constructor input | Native argument | Relative to B | Read by the constructor entry predicate |
| --- | --- | --- | --- |
| Primitive receiver | X0 | +1,200 | Eight bytes at +1,208, +1,224, +1,232 and +1,240 |
| Private scalar | X1 | +960 | 32 bytes |
| Supplied public key | X2 | +32 | The argument is traced. The successful constructor derives the public key from the private scalar. |
| Offer binding digest | X3 | +104 | 32 bytes |
| Return storage | X8 | +544 | The constructor writes its result here. |

The control-flow analysis intersects register facts at joins across 133 worker and 191 `start` instruction entries on paths that can reach the selected calls. Each returning helper has the ordinary AAPCS64 callee-save contract. The last reaching definitions of SP, X29 and X21 are inside the `start` prologue and its success branch. At `0xb0e70c`, HOL executes all six original instructions through BL and checks all argument registers, LR, PC and unchanged memory. The original responder-owner proofs supply the value provenance for the generated private scalar and the binding digest. The six observed intervals include the receiver's pointer fields. The pointed-to heap objects retain their original constructor validity conditions. [Original caller and values](../model-decoder/RESPONDER-OWNER.md) · [Framed caller and values](../model-decoder/FRAMED-RESPONDER-OWNER.md)

## The remaining placement fact

A predicate records which guest addresses belong to the process stack. It must hold on the two active frames starting at B. It must be false on the first and third ELF load segments, which contain the two ELF-header slots and three diagnostic slots respectively. From these membership facts the kernel proves separation of each runtime interval from each overlay slot using modular 64-bit address arithmetic. The production stack address can vary, and this proof needs no numerical lower bound on SP or on a heap address.

The final joined theorem assumes the original successful constructor theorem, its specialized layout, and its original **memory-only** entry facts about the selected images, live objects, private key and binding. It obtains the seven entry register equalities by actual ARM execution and preserves the same memory before applying those facts. It gives both the ordinary eventual return from the reached state and every qualified profile-overlay return from that state. It does not model a live change of executable files between BL and RET. The placement predicate and ordinary helper returns are runtime premises when applying the result to a deployed process. A panic, an absent primitive or an earlier failure has its own behavior.

The checker also starts all four unmodified ELF files with the recorded QEMU Linux-user loader. At binary load, the startup SP was in a distinct writable stack mapping, the ELF header page was read-only, and the three panic fields were on a writable page. Each guest exited with status 1 on the unprovisioned host. This observation covers startup. Continued ownership of the worker's active frames in a particular live session remains a platform fact. Five native instruction substitutions and a substituted startup-SP observation are rejected. [Loader checks](mappings.py) · [Original image and placement metadata](../service-handshake-profile-transfer/evidence.json)

## Replay

Use the pinned compiled HOL Light core, s2n-bignum model, QEMU and Capstone from the native service checks. The full replay rechecks the three parent theorems in the same fresh kernel before checking all three caller theorems. Use a fresh `--work` directory to retain the expanded proof and kernel log. A sparse checkout can select a complete repository with `--source`.

```sh
python3 proof/responder-caller-separation/check.py \
  ORIGINAL_RELEASE_ELF ORIGINAL_STRIPPED_ELF FRAMED_RELEASE_ELF FRAMED_STRIPPED_ELF \
  --hol /path/to/compiled-hol-light --s2n /path/to/extended-s2n --qemu /path/to/qemu-aarch64 \
  --check proof/responder-caller-separation/evidence.json
```
