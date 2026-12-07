# Linux ARM64 client randomness

The production client uses the same Snow OS RNG for its public 32-byte challenge and its private 32-byte Noise ephemeral. Its successful draws preserve the bytes supplied by the operating system, in order, even when a read completes in pieces. This result applies to the 5,138,936-byte static Linux/musl client built from `984584d05b04b3012ecb52ed03c71751a395fee9`, with SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Reproduced client build](../../experiments/arm64-client/README.md)

## From the application to Linux

| Source operation | Linked path |
| --- | --- |
| The client passes Snow’s `DefaultResolver` to `protocol::connect_nitro`. `ClientStart::new` fills its nonce before starting the protocol. | The call at `0x389e80` reaches `ClientStart::new`. The immutable resolver vtable at `0x58ced0` selects `resolve_rng`. The returned vtable at `0x5f0c80` points to `OsRng::try_fill_bytes` at `0x513f08`. The challenge calls it at `0x5133a4`. |
| The production Noise initiator constructs `confined_tee::noise::Primitives` from its resolver. The checked Noise handshake calls `p.generate()`. | The initiator builds those primitives at `0x513c14`. The call at `0x384ff8` reaches their `generate` implementation. It passes its own zero-initialized 32-byte scratch slice to the RNG at `0x513b14`. |
| Snow’s `OsRng` uses `getrandom::fill` from locked crate version 0.3.4. | The initialization probe at `0x5177e8` calls musl `getrandom` with length and flags zero. Linux `EPERM` or `ENOSYS` selects the file fallback. Other probe outcomes select the direct function. The direct read passes the advanced pointer, remaining length and zero flags. Musl forwards syscall number 278 to its cancellation point. |
| The crate’s Linux file fallback waits for RNG readiness and opens `/dev/urandom`. | The checked loop starts with an initialized cached descriptor, passing it and the current slice to musl `read` at `0x517740`. The libc wrapper selects syscall 63. Descriptor initialization, device identity and readiness polling remain external to the loop proof. |

The binding checks the selected executable and symbol bytes, both read-only-after-relocation method tables and the call sites. The source paths above use the ordinary trusted client build. [Client startup](../../tee/nitro/src/protocol.rs) · [Challenge](../../tee/src/channel.rs) · [Noise primitive](../../tee/src/noise.rs) · [Checked Noise handshake](../../tee/boundary/src/noise_nk.rs) · [Snow resolver](../../tee/vendor/snow/src/resolvers/default.rs)

## Functional and public-history guarantees

Two bit-vector queries execute the scalar instructions from each OS call's return to its next read, success or error cutpoint. They cover every 64-bit pointer, every positive slice length through `isize::MAX`, every signed return word and every 32-bit errno. Register arithmetic is modulo the architectural width. Memory use requires an ordinary valid destination slice and ABI register preservation across the OS and errno calls.

- A positive return smaller than the remainder advances the pointer and decreases the length by exactly that return. An exact fill succeeds. Zero, an oversized return, a negative return other than −1, or −1 with errno other than `EINTR` leads to an error.
- An interrupted read keeps the same pointer and length. A stream of interruptions can keep the call pending. A successful OS read must have written the reported prefix in order, and subsequent calls must preserve bytes before their destination. The unreported suffix can be arbitrary.
- A symbolic-byte prefix invariant covers all 528 positive updates and 32 retry states for a 32-byte draw. These checks are closed under any finite sequence of valid short returns and interruptions. The terminal buffer contains one copy of each OS tape byte. The native consumer cuts transfer those exact bytes to the challenge result or to the ephemeral secret. The ephemeral error path clears all 32 temporary bytes and returns `None`. The challenge error path sets its failure tag. Partial fills never become a successful value.
- Fix prior public history and the observable success/length/error schedule of a successful draw. The returned value is the identity map on the 32 newly supplied OS bytes. Under a jointly uniform OS-byte law conditional on this information, each 32-byte output has probability `2^-256`. With the corresponding joint assumption for two draws, each ordered raw pair has probability `2^-512`. The later ephemeral draw may condition on the already revealed challenge. The proof establishes the transfer function. Linux CSPRNG quality, independence from earlier observer information, and content-dependent success selection remain explicit premises. The two-call result below covers scalar clamping. Disclosure of a derived public key and the system-wide cryptographic game require separate arguments.

The scalar decoder and byte-copy semantics cover the listed cutpoints. The verifier uses Z3 for their bit-vector equations. It binds but does not symbolically execute the full musl cancellation runtime, TLS setup, kernel or relay. The byte-copy cuts require disjoint scratch and owner-result storage. Timing, hardware erasure and physical entropy lie outside these guarantees.

The two-call sampling proof gives exact finite counts when the second schedule can depend on the revealed challenge, including the 32 raw preimages of each admissible challenge and clamped ephemeral. It also places repeated challenges observed at distinct client draws under the finite birthday bound. [Two-call proof and replay](SAMPLING.md)

## Reproduce

Run from the repository root against the client ELF named above. The solver defaults to the local Linux Verus distribution’s Z3.

```sh
python3 proof/client-entropy/check_rng.py /path/to/nitro-client
python3 proof/client-entropy/test_controls.py /path/to/nitro-client
python3 proof/client-entropy/vectors.py /path/to/nitro-client --clang clang --lld ld.lld --qemu qemu-aarch64
```

Five altered loop instructions admit solver counterexamples. Three altered consumer copies or wipe instructions violate symbolic-byte equality. Two additional controls reject a changed RNG method pointer and the modified ELF. QEMU executes 147 cases on the original loaded client bytes. They include every two-piece partition, a 32-read fill, retries, errors after partial progress, both concrete callers actual musl reads on an injected cached descriptor, and three successful first-use OS-backed calls with the cache initially empty. The direct-path test callback supplies deterministic bytes and statuses. These tests exercise scheduling and data flow. [Checker](check_rng.py) · [Instruction transitions](transition.py) · [Consumer cuts](consumer.py)
