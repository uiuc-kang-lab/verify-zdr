# Checked AEAD buffer bridge

`src/crypto_bridge.rs` adapts a combined in-place AEAD interface to the separate
input/output buffers used by the checked Noise engine. It is exercised by the
nonproduction [RustCrypto compatibility pilot](../../proof/crypto-reuse/adapter/README.md).
It is available in the boundary crate, but production primitive selection and
production dependency versions are unchanged.

## Contract

The module proves these properties for every normally returning call, assuming
the `InPlace` primitive contract:

| Operation | Proved behavior |
| --- | --- |
| `seal`, invalid capacity | Returns `None`, preserves all output bytes, makes no native call. |
| `seal`, valid capacity | Copies exactly the plaintext to a bounded buffer, calls encryption with the original key/nonce/associated data, returns exactly the native ciphertext/tag prefix, preserves output tail. |
| `open`, invalid capacity | Calls only output wipe; returns `None` with the complete output zero. |
| `open`, authentication succeeds | Stages the exact ciphertext/tag bytes, calls decryption with the original inputs, copies exactly its authenticated plaintext, preserves output tail, wipes every initialized staging byte before return. |
| `open`, authentication fails | Wipes every initialized staging byte, then wipes the complete output, and returns `None`. Native failure may have changed staging arbitrarily. |

Limits match Noise: plaintext at most 65,519 bytes, ciphertext including tag
between 16 and 65,535 bytes. Checked short-circuit conditions avoid subtraction
underflow and reject insufficient output before native encryption/decryption.
The staging buffer holds ciphertext before decryption. Capacity is reserved
before pushing those bytes; the standard library allocation contract supplies
its memory behavior.

`InPlace::encrypted` and `InPlace::decrypted` describe the selected primitive's
functional result. They are not security axioms. The native implementation must
independently establish those results, the output length, the key/nonce/AD
interpretation, and the wipe postcondition. The pilot native implementations
are ordinary Rust test adapters, not Verus-checked implementations of those
contracts. A ghost call trace establishes the
native call sequence and cleanup order. It does not model timing or leakage.

## Validation

The standalone module passes Verus with `--no-cheating`: **4 obligations**. The
checker below also rejects **17 semantic mutations**. It requires proof failures
at the changed module; compiler errors, timeout, and solver resource exhaustion
are not accepted as mutation evidence.

```sh
source scripts/env.sh
python3 tee/boundary/check-crypto-bridge-proofs.py
bash proof/crypto-reuse/adapter/check.sh --offline
```

The mutation receipt records the exact source hash in
`target/crypto-bridge-regressions/receipt.json`, and logs are retained beside it.
The pilot compiles this exact module and tests successful copying/tail behavior,
capacity boundaries and rejection cleanup, in addition to primitive and Noise
compatibility tests.

## Explicit limits

The proof does not connect a Rust native implementation to the upstream x86
machine theorem, verify the compiler, or prove cryptographic security. Published
primitive theorems still need their exact code, ABI, layout, address-range,
separation and stack/processor hypotheses connected to this interface.

Cleanup is conditional on the native wipe contract and covers initialized
staging/output bytes on normal return. It does not prove wipe execution after
panic, allocation failure or process termination; erasure of native primitive
state, compiler temporaries or registers; lack of allocator/compiler copies;
or physical memory erasure. Those are separate obligations. The candidate
adapter remains unsuitable as a production erasure replacement until those
obligations are addressed.
