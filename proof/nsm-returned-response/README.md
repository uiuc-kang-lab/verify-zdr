# Successful NSM ioctls that return no attestation

Both pinned ARM64 services report missing evidence and poison the issuer handle when a status-zero attestation ioctl returns an empty iovec or a canonical CBOR `Response::Error`. This includes all nine error codes in the vendored API. Even `Error(Success)` carries the outer Error tag. The issuer accepts only the Attestation variant. [Native proof](returned.py) · [Evidence](evidence.json)

| Returned response | Native serde result | Driver result | Application model after a separate grant |
| --- | --- | --- | --- |
| Zero-length iovec | Decode error at end of input | Error(InternalError) | Missing |
| One-entry CBOR map with text key Error and an ErrorCode name | Error with that exact code | Error with that exact code | Missing |
| Canonical Attestation with a zero-length document | Attestation with an empty Vec | Attestation | Malformed |
| Ioctl still pending | No return | No return | Authorization-only prefix |

The first two rows are new. The last two use the length-parametric response proof and the preceding failure-prefix proof. Verus checks that these three public histories are pairwise distinct where their outcomes differ. [Canonical response](../nsm-issuer/response-interval-evidence.json) · [Failure prefix](../nsm-failed-issuance/evidence.json) · [Disclosure lemmas](disclosure.rs)

## Native execution

The checker reads the ErrorCode names and implicit discriminants from the vendored Rust enum. Each tested map contains the exact case-sensitive UTF-8 name, encoded as a definite-length CBOR string. The covered codes are Success, InvalidArgument, InvalidIndex, InvalidResponse, ReadOnlyIndex, InvalidOperation, BufferTooSmall, InputTooLarge and InternalError, in declaration order. [NSM response types](../../tee/vendor/aws-nitro-enclaves-nsm-api/src/api/mod.rs)

The original request runs with a symbolic 32-byte binding and fd until the worker reaches the ioctl at `0xb891ac`. From that same state the kernel contract returns status zero, preserves the original response pointer, and sets the associated iovec length and bytes. Each of the ten cases starts from that point and executes the original Rust and musl instructions. The classifier and two fixed wipe loops use their replayed machine transfer rules. The two successful frees follow the existing allocator contract. The real decoder reads exactly the returned offsets, writes none of them, and never reads the unreported part of the 12,288-byte backing allocation. The proof consequently permits arbitrary contents in the unused tail.

At `0xb14094`, serde returns either the specified device error code or its decode-error tag. The driver returns the typed Error to its caller at `0xb13a20`. Its EOF fallback selects InternalError. It wipes the full response allocation twice and releases that allocation and the live 128-byte request allocation. The outer issuer sets the poison byte at offset 4, keeps its fd, restores SP and X19–X30, and returns the Rust Err discriminant and `Error::Evidence` at `0xb13adc`. The checker then replays the original caller slice, which passes its actual result slot to the issuer and tests that slot before storing the absent-offer discriminant at `0xb0e7c4`. That caller proof ends at responder cleanup entry. Z3 and Bitwuzla both discharge the address, value and path obligations. [Driver](../../tee/vendor/aws-nitro-enclaves-nsm-api/src/driver/mod.rs) · [Issuer](../../tee/nitro/src/nsm.rs) · [Caller proof](../nsm-failed-issuance/failure.py)

The QEMU check independently calls the linked serde entry `0xb33ff8` with an initialized slice decoder, reproducing the original driver's field layout. It observes the actual returned Result tag and code for each case under Cortex-A72 and max CPU emulation on each ELF. The harness uses standard input and output and a local emulated process. Its scope ends at the serde return. The full post-syscall and caller checks above use symbolic execution. [Guest fixture](decoder.S) · [Guest runner](guest_cases.py)

## Public result and assumptions

The new projection takes the native issuer's returned Result discriminant, models the existing adapter's `.ok()`, and passes the resulting raw issue event through the original application's `view` and `disclose` definitions. The Err case permits arbitrary inactive payload bytes. The separately verified sticky-handle rule extends that completed Missing result to any finite sequence of later granted calls on the same poisoned handle. The proof also compares the native empty-Attestation descriptor and the absence of any returned descriptor at a pending call. [Projection](disclosure.rs) · [Original application disclosure](../application-issuance-refinement/refinement.rs) · [Channel adapter](../../tee/src/channel.rs)

The execution assumes the predecessor's valid TLS, stack and disjoint storage geometry, returning ABI-conforming allocator calls, and an otherwise state-preserving syscall with the specified response. The public join assumes the selected claim and its separate setup grant correspond to this evidence call. No probability or authorization law for actual devices is supplied. Live Nitro issuance, attestation-root trust, other wire encodings, other response variants and allocator failure remain outside the result. The pending prefix is a journal in the issuer model.

## Replay

Use the pinned Triton wheel, Verus, clang, rust-lld and QEMU from the predecessor. Set `PYTHONPATH` to the installed wheel when needed, and select a temporary directory with space for one offline linked guest. All seven declarations/obligations reported by the previous prefix stage are rechecked together with the three new lemmas. Three scalar or tag instruction mutations and three projection mutations must fail at their designated semantic obligations.

```sh
source scripts/env.sh
PYTHONDONTWRITEBYTECODE=1 python3.12 proof/nsm-returned-response/check.py \
  --original "$ORIGINAL_SERVICE_ELF" --framed "$FRAMED_SERVICE_ELF" \
  --verus "$ZDR_VERUS" --clang "$CLANG" --lld "$RUST_LLD" --qemu "$QEMU_AARCH64"
```

The default command compares the entire generated receipt to the frozen evidence. The `native_post_syscall` rows and `direct_decoder_guest` rows identify the respective checks for each profile. [Checker](check.py) · [Pinned wheel](../nsm-issuer/request-requirements.txt)
