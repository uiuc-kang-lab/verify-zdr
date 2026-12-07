# Which NSM descriptor issues the attestation?

When the traced openat returns a descriptor on its first attempt and the guarded worker reaches issuance, the attestation ioctl receives the same nonnegative descriptor that Linux returned when the service opened `/dev/nsm` before the fork. The worker passes its inherited attestation handle with its poison byte clear. Snow's entropy resolver independently calls `Nsm::open` when constructing an RNG. The two roles do not require the same descriptor number. [Rust adapter](../../tee/nitro/src/nsm.rs) · [Machine evidence](probe-evidence.json)

The check pins the original ELF `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` and framed ELF `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded`. It checks each image independently. The [hardening-to-probe proof](../native-lifecycle/HARDENING.md) supplies the native controller's entry into `Nsm::open` at `0xb13728`, its return link `0xb0bea0` and the platform object. Main initializes that object's NSM option to None. [Controller contract](../machine/lifecycle/README.md)

## From the path to the worker

1. The linked vendor driver constructs Rust's read/write open options. The code copies the eight path bytes, appends and checks their NUL terminator, and calls musl. At the Linux `openat` trap the checker reads all nine bytes, `/dev/nsm\0`, from the actual path pointer and verifies `AT_FDCWD`, flags `0xa0002` and mode zero. It covers the direct route and both enabled cancellation-state branches when cancellation is clear. Any nonnegative 32-bit descriptor can be returned. Musl's follow-up `F_SETFD(FD_CLOEXEC)` receives that descriptor. Any returning fcntl value leaves the open result intact.
2. Rust returns the same descriptor through `File::open_c`, `OpenOptions::_open` and `nsm_init`. The actual `DescribeNSM` serializer emits the twelve CBOR bytes `6b44657363726962654e534d`. At `0xb891ac` the Linux ioctl arguments are syscall 29, the opened descriptor, command `0xc0200a00` as extended by musl, the twelve encoded bytes and a 12,288-byte response allocation. This route covers all three cancellation-state branches crossed with both Rust debug-logging branches.
3. The proof resumes at the native driver's return under an explicitly modeled successful, typed `DescribeNSM` response. A separate two-solver check enumerates every caller decision over arbitrary returned fields. The accepted route requires a clear discriminant sign bit, digest tag 1 (SHA-384), nonzero module ID length and `max_pcrs >= 3`. Each failing predicate reaches the actual rejection block at `0xb137c8`. A valid owned, nonempty module ID has positive length and sufficient capacity. On typed success the original descriptor becomes the low word of the clear-poison handle returned to the controller.
4. The supervisor PID is saved before the child fork return. Successful `PR_SET_PDEATHSIG(SIGKILL)` and a matching `getppid()` reach the worker with the selected descriptor and clear flag. The worker takes the platform option and stores those five bytes in its own frame. The previously certified negative controller paths cover denied hardening, unsuccessful probe, fork failure, mismatched parent and teardown.

## From the worker to evidence

Write `W` for the worker's stack pointer after allocating the full session frame. The must-value analysis follows ordinary control paths that can reach each call. It checks all explicit stores in all three callers, carries the same stack coordinates across the calls, and checks both normal returns of the key-generation adapter and the normal return of the responder-build adapter.

| Native call | Checked values |
|---|---|
| Worker calls the protocol at `0xb0d37c` | `X2 = W + 72`. The descriptor occupies four bytes at that address and the clear flag is at `W + 76`. |
| Protocol calls the server at `0xb0599c` | `X0 = W - 2112`. The receiver's first field contains `W + 72`. |
| Server calls `Nsm::evidence` at `0xb0e77c` | `SP = W - 3312`, `X0 = W + 72`, `X1 = W - 2768`, `X8 = W - 2280`, and the link is `0xb0e780`. The same four descriptor bytes and zero poison byte are live. |

The checker reruns the existing [complete attestation request proof](README.md) with these relational pointer placements and an arbitrary nonnegative open result. Both Z3 and Bitwuzla verify the actual issuer and serializer up to ioctl, including each of the 77 request bytes for an arbitrary 32-byte binding. The FD, caller storage geometry and unpoisoned entry are now connected to the native bootstrap. The binding's meaning still comes from the separate identity and transcript proofs.

## Remaining premises

Linux must open the intended character device at the measured path, implement clone/fork descriptor inheritance and preserve the binding of that descriptor through the attestation ioctl. The configuration must prevent descriptor replacement, unexpected asynchronous effects and service restart. Kernel/device association, truthful device replies and physical Nitro isolation require deployment evidence. The checker issues no host NSM ioctl or fork.

Earlier openat failures and the Rust retry path that can follow EINTR are outside this successful-open trace. The first ioctl's *request* bytes are executed. This handoff proof uses a typed first response as a contract. The [native response proof](DESCRIBE-RESPONSE.md) discharges that contract from actual CBOR bytes for its stated wire profiles on both ELFs. The solver checks the admission predicate on that returned representation. Allocation, reallocation, logging, Rust destruction and the syscall effects have their ordinary scoped contracts. The middle caller analysis uses each called routine's ordinary ABI and frame: while live, the caller-owned five handle bytes and the stored eight-byte borrow must survive writes through passed buffers or pointers. All ordinary call sites are listed in the receipt. This work covers the two Noise adapters' own stores. Deeper callees and memory safety outside the checked code remain assumptions. The result applies to reaching finite successful paths, with valid private stack mappings and disjoint live allocations. It supplies neither termination nor a new deployment approval.

## Reproduce

Use the Triton wheel and solver versions in [the request requirements](request-requirements.txt) with Capstone 5.0.6. The checker uses both SMT engines for path and value checks, then reruns the linked issuer at the resulting worker coordinates. Controls patch the extracted image after identity binding and require failure at the intended instruction-level property. Fifteen mutations per ELF are rejected. One truncates the Linux descriptor to eight bits. It preserves the concrete descriptor witness 37 and is rejected by the solver for other valid descriptors.

```sh
python3.12 proof/nsm-issuer/check_probe.py "$ORIGINAL_ELF" "$FRAMED_ELF" \
  --output probe-evidence.json
```
