# ARM64 client receipt writes and the local flush

On both checked client binaries a completed receipt body leads directly to a successful return. The optimized TCP receipt writer executes six instructions from `0x382a14` through `RET` at `0x382a28`. They set the success value and restore registers and the stack. The source’s final `flush()` therefore contributes **zero socket calls** on this specialization. A scheduler that reports the physical client socket operations can account for the local return without asking the host for a flush result.

| Binary | SHA-256 |
| --- | --- |
| Original selected ARM64 client | `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38` |
| Revised ARM64 development client | `bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa` |

The checker resolves direct calls inside the ordinary CLI to the TCP request adapter, the request effect, the response-ciphertext hash and the 32-byte receipt writer. The revised client checks start at the genuine complete-frame consumer and use its conditional public open, digest and ordinary cleanup contracts. Both an authenticated complete response and a valid nonzero status reach the receipt. The original acceptance and refusal cases are in the pinned application verdict.

For the revised image, Z3 and Bitwuzla check all 32 transfer case families previously checked on the selected image. At Linux `sendto` entry, both phases offer the connected descriptor, current suffix, remaining length, `MSG_NOSIGNAL` and a null destination. The first phase writes the four bytes `00 00 00 20`. The second writes the digest of the received ciphertext including its tag.

| Returned send result | Next action |
| --- | --- |
| Positive count within the offer | Advance that many bytes. A complete header starts the digest. A complete digest reaches the unconditional local return. |
| `EINTR` | Retry the same suffix. |
| Zero or another Linux errno | Return an I/O failure. Prior successful transfers remain visible. |

The proof checks the native arguments at instruction entry, before supplying any syscall return. Its scope includes both ordinary musl send paths, arbitrary admitted cursors and positive counts, and the checked errno range 1–4095. The symbolic cases assume live separated buffers, the linked TLS and error-classifier state, and ordinary execution without thread cancellation. A task can be preempted between the last body send and the local success return. That interval has no new public send or flush. A blocked syscall can remain pending. Which bytes a peer observes before that syscall returns requires a transport and scheduling law.

The optional offline capture replay uses the existing non-debug development run. Its observer received 4 header bytes and 32 body bytes from the client and forwarded one 36-byte frame upstream. Its timestamps bracket the **relay’s** TCP calls. The mapping above from client instructions to syscall entries comes from the ELF proof. CLI output, kernel packetization, and production timing each have their own observation boundary.

## Replay

From the repository root, use Python with Capstone and the pinned Triton `1.0.0rc4` package containing both solvers. The executable symbol checks use GNU `nm`. Supply the two client ELFs in the table.

```sh
python3 -B proof/receipt-native-cuts/check.py "$ORIGINAL_CLIENT_ELF" "$REVISED_CLIENT_ELF"
```

Adding `--capture "$SESSION_JSON"` also verifies the byte commitment and complete return order in the retained development archive. The checker pins its digest. The ordinary binary proof can run without that archive.

The staged lower verifier differs from the archived verifier only at the enumerated ELF address relocations. The additional write-step observer checks each executed instruction for other system-call traps and records the reached pending instruction. No service launch, issuance, signature or network traffic is needed. The original proof and development acquisition are documented in [Client validation and receipt attempt](../model-decoder/client_application_verdict.md) and [Receipt on the authenticated client connection](../v2-arm64/README.md#receipt-on-the-authenticated-client-connection).
