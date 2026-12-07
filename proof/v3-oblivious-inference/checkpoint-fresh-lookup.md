# Fresh stack-minimum lookup on the scalar checkpoint route

The enrolled framed client returns NULL from its first `dlsym(RTLD_DEFAULT, "__pthread_get_minstack")` on the qualified ordinary checkpoint prestate. The dlsym body, including its RET, executes **1,807** instructions. Rust then executes 23 instructions, caches NULL, selects a 2 MiB stack and calls `pthread_create`. Admission and refusal have identical ordered instruction PCs and architectural memory addresses and widths through this interval for arbitrary prepared wire and session bytes. [Native replay](check_checkpoint_lookup.py)

| From successful release return through the indicated boundary | Allocator key miss | Allocator key match |
| --- | ---: | ---: |
| Before dlsym entry | 4,048 | 4,062 |
| Before pthread_create entry | 5,878 | 5,892 |
| Through the clone3 syscall instruction | 6,880 | 6,894 |
| Before child start_thread entry, projecting the child after clone | 6,886 | 6,900 |
| Before the parent pthread_create epilogue at 0xdb4461, projecting the parent after clone | 6,914 | 6,928 |

The last two rows count each projection from the same release boundary. They share the 1,002-slot pthread prefix through clone3. Adding the two totals would double count that prefix and all preceding work. Each projection inherits the actual lookup allocation and cache state. The native replay checks the child TLS, stack, closure pointer and clone arguments under the successful syscall results used by the worker-construction checker. There is no scheduling assumption that forces a particular interleaving after birth. [Fresh worker replay](check_fresh_worker_clone.py) · [Worker construction](checkpoint-worker-clone.md)

## Loader evidence and remaining premises

The ELF's dynamic symbol table contains only its all-zero undefined sentinel. The ordinary symbol table has a local libc implementation, which dynamic lookup cannot select. The Linux host probe runs only the pinned client, stops at its actual first main instruction, and reads selected public loader fields from the new child. Its initial namespace has two objects, the main image and vDSO. The main object's default scope contains one list with one member, the main object. Its initialized hash-bucket count is zero. The probe normalizes main-image, vDSO and loader-object addresses. It preserves no user record or security key. [Probe](checkpoint_loader_state.py) · [Normalized capture](checkpoint-loader-fields.json)

The replay uses these public fields as its pre-authentication loader prestate, and computes the mapped vDSO end from the enrolled guest kernel. It follows the actual default-scope lookup, zero-bucket miss, error formatter, allocator, caught loader exception, TLS error result, unlock and Rust cache store. At offsets 861 and 1,554 from dlsym entry libc calls malloc for 69 and 24 bytes respectively. One arbitrary pointer guard protects the setjmp and longjmp pair. The original stack canary is preserved. There are no syscalls in the 1,830-slot continuation.

The scope assumes the documented single-threaded scalar CPU and allocator class, unresolved Rust cache, an uncontended initialized recursive loader lock, empty thread-local dlerror and exception state, the public process name `/opt/v3/nitro-framed-client`, and the stated argv and map layout. Public TID 31337 is a witness for an ordinary main task. The main-entry probe is local host evidence. The signed guest captures do not attest those loader fields at the later checkpoint. Extra objects, previous loader diagnostics, different IFUNC choices, allocation failures or concurrent mutations require their own execution evidence.

## Reproduction

Run the public loader observation on a Linux x86-64 host that permits tracing a fresh child, then run the native checks in the same Triton environment as the checkpoint replay.

```sh
python3 checkpoint_loader_state.py "$CLIENT"
python3 check_checkpoint_lookup.py "$CLIENT" "$BZIMAGE" --pcs fresh.json
python3 check_fresh_worker_clone.py "$CLIENT" "$BZIMAGE" --pcs fresh-clone.json
```

The lookup checker rejects inversion of the zero-bucket conditional and removal of the actual cache store. Its JSON contains the `miss` and `match` streams starting at 0xa79577 and ending at the CALL at 0xd44222. Encoding each PC as little-endian u64 gives SHA-256 `b8e7ed3a426642f13301b0c2f5836f83cb969f845dfece793b323d32e1bd5ece` and `75246fc6bf038ae76b7ce901d310189b71cb1d139bbc7c3d39fcbcfd16593971`, respectively. The fresh-clone export appends the caller-selected parent or child projection on the same machine.
