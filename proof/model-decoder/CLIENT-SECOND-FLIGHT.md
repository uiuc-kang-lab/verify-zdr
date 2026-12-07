# The selected client's second flight and returned channel

In the selected AArch64 client, the successful `effects::connect` continuation returns a channel with **T1 for sending and T2 for receiving**, starting with clear transport flags. The native path starts at `0x3833a0`, after the accepted offer has produced the Ready handshake, before the original call to `handshake::initiate`. It ends at the original caller's return address. The earlier original-responder result puts T1 into that worker's first application decrypt call with nonce zero. Together these caller checks give reciprocal traffic keys under the same approved offer, honest keys, byte-for-byte matching flights and the cryptographic contracts below. [Original responder](RESPONDER-OWNER.md)

## What the machine checks

| Native cut | Checked result |
| --- | --- |
| `effects::connect → initiate` at `0x3833c0` | The original client obtains its scalar, hashes the approved binding and static public key, invokes the selected first-flight writer and saves its exact packet, scalar and committed CK/H. These bytes survive the 416- and 688-byte state moves surrounding the framed I/O. |
| Socket sends and receives at `0x383554`, `0x383590`, `0x3835e0` and `0x383648` | All four loops use the same borrowed stream. For 2,372 possible strict prefix extensions, the actual instructions pass the remaining slice and advance by the returned count. For the ordinary successful path, the 48-byte outgoing body is the writer's packet and the 48-byte incoming body is the second reader's exact input. |
| Selected `read_handshake`, `0x384398` | Its DH uses the original initiating scalar and the 32-byte peer public value from this reply. The native SIMD reduction branches to rejection on an all-zero contribution. With a nonzero contribution, HKDF receives the same shared result and the previous chaining key. The original empty-payload authentication call uses the derived handshake key, nonce zero, the mixed 32-byte handshake hash as AD, and the final 16 bytes of this reply as its tag. The cipher object is cleared after the call. |
| Returned reader verdict at `0x3837f0` | A rejected reader leaves the previous CK/H intact and reaches `0x383bc8` before Split. On acceptance the reader commits the second CK/H. The caller copies that exact state and passes the Rust empty slice, pointer 1 and length zero, into the original linked HKDF at `0x384cb4`. |
| Channel construction `0x383840 → 0x3838e4 → RET` | Both HKDF outputs are saved across the original state clear and copied into the channel. The final 291-byte transfer places T1 at return offset 0, T2 at 32, the accepted static public key and binding at 64 and 96, the same provider at 128, and the two handshake records at 192 and 240. Bytes 288 through 291 are zero on this success path. |

Six HOL Light results check the full native 3-HMAC empty-input computation, the selected second reader's zero test, the share/reject branches after authentication, the four key-half saves, and the installed key slots. The zero-length Extract imposes no readable-memory condition on address 1. Each result contains a single machine execution and no execution premise. All six statements were exported from one native HOL Light kernel after the pinned client HMAC/HKDF prerequisites and `check_axioms()`. The new statements, the checked kernel log and the released-image hashes are recorded in the receipt. An independent clean build can use the full source driver. [Kernel transcript](client-second-kernel.log.gz) · [Replay receipt](client-second-evidence.json) · [HOL driver](../../experiments/static-sha256/check_client_second_crypto.py)

The byte-addressed native caller checker uses an initialized Ready object, the worker's approved public key and binding, ordinary Rust memory/layout contracts, two nonempty owned buffers and a valid return frame. It summarizes generation, hash, the selected client's first writer and DH, 32-byte HKDF, and successful stream transfers by their stated return effects. The sender's private seed and its first record are outputs of these original calls. The keyed Snow decrypt method at `0x514534` supplies the empty-payload authentication verdict; its selected-client RFC 8439 value and both caller branches are proved in [the native receiving-adapter article](CLIENT-OPEN.md). The new result verifies the actual method selection, the 32-byte key installation and retirement, verdict checks, subsequent CK/H and returned key slots. It also checks the panic branch for an inconsistent positive plaintext length. The service and selected client are separate measured programs. The byte-agreement and valid-evidence hypotheses still require an authenticated peer-origin argument or a real deployment event. The Noise NK exchange identifies an approved responder public key and has no authenticated client identity.

## Cross-image test

Eight QEMU sessions use one continuing selected client per session, four seeds per CPU profile on `max` and `cortex-a53`. The fixture supplies the client's Ready object, input entropy, public key, binding and an inherited AF_UNIX stream socket. The client emits its first framed packet using its linked socket implementations. The host passes those emitted bytes to the original responder constructor and `Started::finish`, then writes the returned second flight to the same socket. The selected client runs its original reader, HKDF and native channel return. Its 52 sent and 52 received syscall bytes are counted on that descriptor. Both emitted records and both returned transport keys are checked against an independent X25519, SHA-256, HMAC-SHA256 and ChaCha20-Poly1305 computation. The complete returned transcript and peer/binding fields are also checked.

The symbolic checker follows 48 successful choices of maximum I/O chunk, all four individual positive-count prefix loops, and the absent-DH, zero-DH, tag-rejection and invalid-return-length paths. Eleven decoded instruction substitutions each fail at their specified handoff.

Run the paired caller and fixture checks from the repository root with the recorded service and client ELFs

```sh
python3 proof/model-decoder/check_client_second.py ORIGINAL_SERVICE_ELF SELECTED_CLIENT_ELF \
    --clang clang --lld ld.lld --qemu qemu-aarch64 --output /tmp/client-second.json
```

To rebuild the six HOL proofs with the pinned HOL Light/s2n tool directory, run

```sh
python3 experiments/static-sha256/check_client_second_crypto.py SELECTED_CLIENT_ELF \
    --tools /path/to/pinned-tools --output /tmp/client-second-hol
```
