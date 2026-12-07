# Native first DescribeNSM response

For the wire profiles below, the service turns the first NSM ioctl's returned bytes into a Rust-owned `Response::DescribeNSM`, applies its admission checks, and passes the original clean descriptor into the guarded child. The check binds and runs the original image `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` and framed image `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` independently. [Machine evidence](describe-evidence.json) · [Caller](../../tee/nitro/src/nsm.rs) · [Vendor API](../../tee/vendor/aws-nitro-enclaves-nsm-api/src/api/mod.rs)

## From raw bytes to the worker

The execution starts at `Nsm::open`, checks the returned nonnegative Linux fd and the actual request bytes for the unit variant `DescribeNSM`, and reaches the ioctl instruction at `0xb891ac`. The kernel premise supplies status zero, the unchanged response-buffer address, the specified CBOR bytes, their exact length in the output iovec and the ordinary syscall frame. The checker resumes at the instruction after the syscall. It follows the linked musl return, vendor driver and general serde decoder. Every decoder load from the response allocation must fit inside the reported reply length. [Original device-open and worker handoff](DEVICE-HANDOFF.md) · [Native execution](describe_reply.py)

| Checkpoint | Established value or ownership |
| --- | --- |
| Deserializer returns at `0xb14094` | At driver `SP + 160`, the String descriptor has the original new allocation, length and capacity. Its bytes equal the module ID on the wire. Empty IDs use Rust's empty descriptor. The owned set contains the decoded keys, and the digest, three version words and PCR limit equal the decoded integers. |
| Driver returns at `0xb13768` | The same fields occupy the actual caller's result slot. A nonempty set in the symbolic profiles is one owned leaf with a null parent, zero root height and the specified key count and contents. The driver restores its stack and callee-saved general registers. Before releasing the 12,288-byte response allocation both native loops clear every byte. The encoded request allocation is separately released. |
| Caller uses the result | A nonempty ID, the SHA-384 digest variant and at least three PCRs admit the device. On success, the String and any set node are passed to deallocation with their actual pointers, sizes and alignments before the fork. The guarded child takes the same nonnegative fd with poison byte zero at `0xb0cab0`. The four symbolic rejected profiles enter the caller’s rejection block at `0xb137c8`, drop any owned module and PCR node, and issue Linux `close` (syscall 57) on the original fd. After its successful return, `RET` at `0xb13844` sends `Error::Evidence` to the original controller with the restored stack and callee-saved general registers. The independent guest also checks the actual close trap and error return. |

### Symbolic wire coverage

The top-level CBOR value is a definite one-entry map. Its `DescribeNSM` value is a definite seven-field map in deterministic key order. Each canonical unsigned integer uses its shortest CBOR encoding. The basic matrix crosses the following domains on the direct open path with debug logging disabled.

| Field | Symbolic inputs |
| --- | --- |
| `module_id` | All ASCII byte strings of length 8 or 39. The latter includes the length of the ID in the published AWS attestation fixture. |
| `max_pcrs` | All values from 3 through 65,535, split at the CBOR encoding boundaries 24 and 256. |
| `locked_pcrs` | The empty set or any three strictly increasing indices from 0 through 23. These inputs are independent of the reported PCR count. |
| `version_major`, `version_minor`, `version_patch` | Independently arbitrary from 0 through 23 in the basic matrix. At length 39, three keys and PCR limit 24 through 255, all 27 width combinations establish three independently arbitrary u16 versions. |
| `digest` | The text variant `SHA384` on the accepted path. |

For the 39-byte ID, three-key, 24-through-255 PCR limit and inline-version profile, the checker also crosses all three supported open cancellation-state routes with both debug logging branches. It includes a 36-byte ID profile and a 39-byte ID with a full single leaf holding any eleven strictly increasing indices from 0 through 23. Four additional families independently exercise an empty module ID, fewer than three PCRs, SHA-256 and SHA-512. Z3 and Bitwuzla discharge each path, address and value query over the stated domain. [Profile matrix and controls](check_describe.py)

### Linked guest fixtures

The guest uses the selected ELF's linked allocator, serde deserializer, driver and real caller. The fixture inspects its ioctl arguments, injects wire bytes, inspects the owned return, and checks the final fd or `Error::Evidence` and restored return frame. Positive fixtures include an actual multibyte UTF-8 ID, mixed-width versions, the 65,535 PCR limit and a constructed Describe response using the 39-byte ID from the AWS sample and eleven locked indices. Only the ID in that fixture comes from the sample. The guest also accepts one nonminimal CBOR integer and a reordered map. A truncated value, malformed UTF-8, trailing byte, missing or duplicate required field, and complete JSON encoding of a valid Describe object each return an error. The kernel/hardware interaction is simulated at its ABI. [Guest cases](describe_vectors.py) · [Sample provenance](../../tee/nitro/tests/fixtures/aws-attestation/provenance.json)

### Remaining premises

The symbolic result covers the finite encoding shapes and field domains above. Other String lengths, general UTF-8 validation, arbitrary field order, larger or differently ordered PCR sets, other response variants, short/error ioctls and allocation failures require additional proofs. String and tree deallocation establish an ownership transfer to the allocator. Only the raw response allocation has a checked physical byte-overwrite before release.

On rejection, the checker takes the ordinary successful close with no active musl AIO. It binds the AIO flag to its initially zero-filled ELF segment and models the linked DMB ISH as an ordering barrier on this single-threaded path. The execution assumes the linked allocator returns valid disjoint live storage, ABI-conforming allocation/deallocation and logging, ordinary Linux syscall effects, and private mapped stack/TLS with the documented alignment. Symbolic placement of the bulk response, owned module and PCR node assumes 16-byte alignment. Issuance also requires Linux to open the intended NSM and preserve its binding across the protected fork, the hardware to supply truthful responses, and the deployed measured image to be one of the selected binaries. The probe authorizes the returned handle from its fields. Actual module identity, PCR contents and attestation cryptographic validity are separate deployment and verifier obligations.

## Reproduce

Use the pinned Triton wheel from [request-requirements.txt](request-requirements.txt), Capstone 5.0.6 and the Clang, LLD and QEMU binaries identified in the receipt. The checker needs access to a private local Unix socket for the QEMU debugger. Its nine control runs mutate linked instructions after ELF binding. One increases the admission threshold from three to four with a concrete witness of 17. The witness still succeeds and the solver finds the divergent boundary case.

```sh
python3.12 proof/nsm-issuer/check_describe.py "$ORIGINAL_ELF" "$FRAMED_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --output replay.json
cmp replay.json proof/nsm-issuer/describe-evidence.json
```
