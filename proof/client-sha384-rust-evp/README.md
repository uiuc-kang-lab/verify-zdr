# Nitro client's one-message Rust and OpenSSL SHA-384 path

For the pinned Linux ARM64 client, a successful ordinary provider lookup followed by the documented allocation and ABI contracts carries one message through `NativeVerifier::hash384`, `openssl::hash::hash`, `EVP_DigestInit_ex`, `EVP_DigestUpdate`, and `EVP_DigestFinal_ex`. The numerical SHA-384 routines receive the same owned context throughout. The Rust hash returns success with length 48, the 48 final bytes in order, and sixteen zero bytes in the unused digest array tail. The adapter returns `Some` with those same 48 bytes. This covers empty input and every length from 1 through 16,405, the maximum encoded COSE signing structure in the parent proof.

| Original entry | Checked argument or result |
| --- | --- |
| Nitro adapter `0x38f7fc` → Rust hash `0x38fe28` | Legacy SHA-384 descriptor, original slice and length, actual hidden return address in the adapter's frame |
| `evp_md_init_internal` → `evp_generic_fetch` at `0x405898` | Original static OID record for NID 673, NUL-terminated `SHA384`, default library context, digest operation 1, empty properties, original method constructor and reference-management callbacks |
| Provider newctx → `SHA384_Init` at `0x45cf3c` | The fetched method's provider context and a fresh 216-byte SHA state |
| `EVP_DigestUpdate` → `SHA384_Update` at `0x45d360` | One public Update on both paths. A nonempty slice reaches numerical Update once with the original pointer and full length. Empty input returns directly with the initialized empty state. |
| `EVP_DigestFinal_ex` → `SHA384_Final` at `0x45d274` | The checked size-lookup path derives capacity 48 from the original descriptor. The provider receives that capacity, an actual local size pointer and the same state. Its finalizer writes 48 bytes into the Rust frame and the original continuation sets the reported size. |
| Rust hash return to `0x38f834` → adapter return | Actual success discriminant, full Rust digest, length, unused zero tail and complete 49-byte Nitro option. Caller SP and general callee-saved registers are restored. |

## Numerical and deployment premises

The existing HOL Light contracts `CLIENT_SHA384_INIT_MESSAGE_CONTEXT`, `CLIENT_SHA384_UPDATE_ONE_MESSAGE`, and `CLIENT_SHA384_FINAL_MESSAGE_DIGEST` specify the state for the empty message, the state for the entire single update, and the 48-byte digest `sha384_message_digest msg`. This replay checks their frozen proof sources and theorem hashes. It discharges the surrounding machine argument, control-flow, allocation-order and dataflow obligations with Triton's AArch64 semantics and both Z3 and Bitwuzla. It leaves the 48 numerical result bytes universally symbolic through to both native return layouts. Interpreting the numerical calls by those HOL contracts identifies the result with the digest of the original message. The new check composes two proof systems at named call contracts.

The positive path requires successful process initialization, separate live zeroed allocations of 72 and 216 bytes, and a successful fetch of the selected provider method. The fetched method supplies its four original callback addresses and a null optional size-parameter callback, points to its provider, and the provider supplies its context. The checker validates the linked dispatch entries and follows the real OID lookup. The earlier HOL registration result supplies the callback entries when the constructor reaches its proved selected-table state. Choosing that provider under the process's configuration, and the lookup's success and lifetime, remain premises.

The caller provides readable stable message bytes, a disjoint output and a 1,024-byte stack region with a 16-byte-aligned top. Nonempty input is disjoint from those owned stack, output and provider objects. Ordinary AAPCS64 return and memory-frame contracts apply at external boundaries, including deallocation. In particular the numerical HOL Update and Final frame specifications permit some callee-saved registers to change. Using those specifications together with the ordinary ABI requires their preservation separately. The loading and stability of code, SHA-512 constants, CPU capability word and RELRO data are also premises. At the Update entry, the numerical theorem's 224-byte scratch begins 992 bytes below the adapter's entry SP. At Final its 208-byte scratch begins 864 bytes below. The checked final-output range lies above that workspace.

## Replay

Use the client and tools pinned by the parent COSE receipt, the `triton-library==1.0.0rc4` environment, and the pinned cryptography module. All large intermediates honor `TMPDIR`.

```sh
python proof/client-sha384-rust-evp/check.py "$CLIENT" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" > /tmp/sha384-rust-evp.json
cmp /tmp/sha384-rust-evp.json proof/client-sha384-rust-evp/evidence.json
```

The replay executes the original Rust hash and original Nitro adapter in one ordinary process using exact prefixes of the archived AWS sample's signing structure. Both QEMU CPU profiles check empty, one-byte, padding-boundary, block-boundary and full 4,309-byte inputs. Each reported field agrees with an independent SHA-384 calculation. The full digest also agrees with the digest forwarded to the native P-384 verifier in the parent COSE receipt. The result covers this software artifact and the stated successful path. A deployed client identity, live provider configuration, hardware execution, and application privacy require separate evidence.
