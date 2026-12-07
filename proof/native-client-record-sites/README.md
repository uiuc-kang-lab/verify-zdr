# Count the selected ARM64 client's first record operations

The request-seal call is the instruction at `0x3840b0`. The response-open call is at `0x38579c`. The latter returns to `0x3857a0`, where the caller tests bit zero of W0. The fall-through at `0x3857a4` starts processing an accepted opening. The taken edge to `0x385858` rejects it. Other checks can also reach that error block, so an observer identifies this verdict by the edge **from the actual opening return**. Both operations use nonce zero and empty associated data. The client SHA-256 is `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Instruction check](sites.py) · [Numerical seal](../model-decoder/client_request_seal_evidence.json) · [Numerical open](../model-decoder/client_response_open_evidence.json)

## Control flow and execution

The checker decodes all 395 instructions in the selected `effects::request` and `Awaiting::finish` symbols. It explores both arms of every conditional branch, enters and returns from the nested finish call, and includes arbitrary socket-loop repetitions. Other calls have their ordinary return edge. The named panic is terminal and the early caller guard can tail-return via the drop helper. This conservative graph proves that an execution entering at `effects::request` reaches each application crypto call at most once and that reaching open requires one prior seal return. At the three response header/body/length stop blocks the opening count is zero. The graph assumes ordinary helper behavior, exclusive control of this invocation and the decoded AArch64 instructions. Earlier work supplies the public methods' numerical results, caller argument provenance and ordered local I/O contracts. [Transport handoff](../model-decoder/client_transport_handoff_evidence.json) · [Application verdict](../model-decoder/client_application_verdict_evidence.json)

The host replay captures the **executed guest PC**, using one ARM64 instruction per QEMU translation block, on both the `max` and `cortex-a53` CPU profiles. It checks the exact sequence of reached call, entry, return and decision sites. It also checks actual socket syscall byte counts, the guest's private result, the request ciphertext, each attempted response opening against an independent ChaCha20-Poly1305 calculation, and the successful receipt digest. The nine paths have these outcomes on both CPUs.

| Path | Seal returned expected length | Opening verdict | Receipt bytes |
| --- | --- | --- | --- |
| Destination one byte too small at original effect entry | No | No call | 0 |
| First request-socket write fails | Yes, zero request bytes sent | No call | 0 |
| Two response-header bytes, then EOF | Yes | No call | 0 |
| Complete header and seven payload bytes, then EOF | Yes | No call | 0 |
| Complete 25-byte response frame | Yes | No call | 0 |
| Full response with a rejected tag | Yes | Rejected | 0 |
| Authenticated response with reserved application status | Yes | Accepted | 0 |
| Authenticated response, failed receipt write | Yes | Accepted | 0 |
| Authenticated complete response | Yes | Accepted | 36 |

An encryption return can therefore count even when no application ciphertext reached the socket. A complete authenticated opening can count despite a later protocol or receipt error. The journal retains the digest of the submitted response ciphertext only when open was called, and the digest of bytes actually received by the peer only when available. It records early input failures distinctly from a genuine numerical rejection. [Receipt](evidence.json)

## Replay and scope

The fixture reuses the selected client ELF's original load segments; the inherited linker verifies their bytes and addresses. The inserted driver supplies public fixture inputs to the existing post-approval Ready path, obtains an Established channel through the original client Noise handshake, and calls the genuine request effect. One case changes the driver's output-capacity argument from 26 to 25 while keeping its backing allocation. The local peer uses deterministic public Noise test inputs. This is a native execution boundary for one connection. Admission by Nitro, a deployed client entry from its approved policy, physical socket identity and completeness of a multi-session event collector remain separate obligations.

With the dependencies and pinned tools from the native application verdict, run from the repository root

```sh
python3 -B proof/native-client-record-sites/check.py "$CLIENT_ELF" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --check
```

The host requires local Unix-domain socket pairs, a writable temporary directory, Python cryptography and Capstone. The checker also revalidates the four prior receipts, their source pins and the native tool digests. Four changes to the observer's event history exercise the distinctions between early return, failed send, partial read and protocol rejection.
