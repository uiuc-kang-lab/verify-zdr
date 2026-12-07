# Successful responder construction on both ARM64 services

For the original and framed service, replacing the original constructor's loaded image bytes with the selected profile's bytes preserves its successful entry predicate. Under the published layout conditions, the constructor at `0xb080e0` reaches the caller's saved return address with the expected Noise NK state. The result holds for arbitrary private-key and binding bytes and any incoming machine state satisfying the original predicate and the separation conditions below. [Checked receipt](evidence.json) · [Original kernel theorem](constructor.term)

The returned 401-byte object has tag 1 at offset 400. At offsets 56 and 88 it contains the protocol chaining key and the transcript hash after mixing the binding and the derived public key. Offsets 120, 152 and 184 contain the private key, X25519 public key and binding. Offsets 336 and 368 repeat the public key and binding. The original stack-pointer and permitted-write postconditions apply with the updated machine state as the starting state. [Original constructor evidence](../../experiments/static-sha256/native-responder-constructor-evidence.json)

## The four files

The release selector uses the full ELF hash in the **Release ELF** column. The stripped executables are separately identified companions for comparing the loaded data. SHA-256 values are complete-file digests.

| Profile | Release ELF | Stripped ELF |
| --- | --- | --- |
| Original | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` | `2d86906790623a987399e7ee7b9b50dcf0cc455bbe80d19e1fcd873038eee5fb` |
| Framed | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` | `bc5501603489a5a48edd4fdd35f311cba4daddb3b575761260cb615e80343b3c` |

The checker compares the ELF entry point, all program headers, and every byte of all four load segments, including zero-fill. All four files are static AArch64 ET_EXEC images. The checker rejects a dynamic interpreter, dynamic segment or allocated relocation section. The executable segment is identical. The stripped profiles differ in six bytes in three Rust panic line numbers in `boundary/src/effects.rs`. At virtual addresses `0xbabcd0`, `0xbabce8` and `0xbabd00`, the lines change from 255 to 321, 224 to 290 and 213 to 279, respectively. Both builds retain the source file and columns 59, 81 and 50. These values can change a printed panic diagnostic. [Image checks](images.py) · [Framing build](../../experiments/static-sha256/framing-profile-evidence.json)

The unstripped release ELFs also differ at virtual address `0x200028`, the low byte of the mapped eight-byte ELF64 header field `e_shoff`. Its full little-endian value is `0x9f6028` in the original and `0x9f6020` in the framed release. Both stripped files use `0x9917c0`. Stripping also changes section-count and section-name-index metadata at `0x20003c` and `0x20003e`. The five HOL writes cover the eight-byte `e_shoff`, the adjacent pair of two-byte section fields, and the three four-byte diagnostic fields. The checker reconstructs every profile's mapped memory from the original release using only its recorded five values. [Per-image load digests and changed addresses](evidence.json)

## What the kernel checked

The focused replay parses the parent conclusion recorded by the original joint kernel. The new kernel prints the parsed schema and checks its canonical SHA-256 against the published theorem. The four state-independent geometry and cryptographic parameters are universally quantified at their original types. The new return theorem takes the original successful constructor theorem as its explicit premise. Specializing those four parameters to the original definitions discharges that premise with the published proof. The ARM model body loaded by this replay has the same location-normalized digest as the model in the authenticated upstream program. The higher-level X25519, SHA-256 and Noise proofs are reused. [Kernel article](transfer.ml) · [Staging](stage.py)

The kernel expands the original predicates into 23 fixed byte regions, seven registers and six runtime byte intervals. The checker reads all fixed instructions, dispatch entries, tables and constants from each ELF. The runtime intervals are the 32-byte private key, the 32-byte binding, and the eight-byte receiver fields at offsets 8, 24, 32 and 40. Each of those six intervals must be disjoint from each of the five overlay writes. All original constructor geometry and primitive-availability conditions still apply. The original optional-primitive failure case, panic output and equivalence of intermediate traces have separate scopes.

`SERVICE_CONSTRUCTOR_OVERLAY_ENTRY` proves entry-predicate equivalence for any values written into the five fields. `SERVICE_CONSTRUCTOR_OVERLAY_RETURN` applies the original ARM `ensures` conclusion to that updated state, yielding its eventual return, result and write frame. `SERVICE_CONSTRUCTOR_BINDING_ALIAS_CONTROL` proves that a 32-byte input starting at the third diagnostic field observes different values when its line changes from 213 to 279, for any prior machine memory. Additional controls independently change a constructor instruction, an indirect method pointer and a byte outside the overlay. [Evidence and control results](evidence.json)

Actual loader mappings and live disjoint caller storage remain deployment premises. The separate honest-handshake theorem exhibits matching writer and reader executions under specified honest inputs. Connecting a particular pair of live sessions, approving a release and attesting an EIF require their own evidence. [Framed responder owner](../model-decoder/FRAMED-RESPONDER-OWNER.md) · [Honest-handshake proof](../../experiments/static-sha256/native-honest-handshake-evidence.json)

## Replay

Use the pinned native HOL Light toolchain and the extended s2n-bignum model from the original service endpoint replay. Put the matching OCaml compiler, findlib and Camlp5 on `PATH`. The checker verifies the native HOL core, recomputes the full model-body digest, compiles the focused proof in a clean directory, checks closure and axioms, and compares the complete receipt. A sparse checkout can supply a complete copy of the repository with `--source`. Use `--work /path/to/new-directory` to retain the expanded program, binary, and kernel log.

```sh
python3 proof/service-handshake-profile-transfer/check.py \
  ORIGINAL_RELEASE_ELF ORIGINAL_STRIPPED_ELF FRAMED_RELEASE_ELF FRAMED_STRIPPED_ELF \
  --hol /path/to/compiled-hol-light --s2n /path/to/extended-s2n \
  --check proof/service-handshake-profile-transfer/evidence.json
```
