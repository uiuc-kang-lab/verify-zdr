# Fixed-profile Noise transport on the enrolled binaries

The service and direct framed client implement the Noise NK transport through `Channel::open_once` and `Channel::seal_once`. Both are inlined into the linked `confined_boundary::operations::{open,send}`. The primitive adapters call the enrolled Snow ChaChaPoly provider through the cipher table. The transport uses nonce zero independently in each direction. Each operation sets its direction’s use bit before calling the provider. A repeated use or a failed channel returns an error.

The 1,052-byte application request and 16-byte response capacity give padded plaintexts of 1,065 and 30 bytes respectively. The authenticated frames occupy 1,085 and 50 bytes including their four-byte public prefixes.

| Transport route | Operations wrapper | Primitive adapter | Two key sets | Total surrounding instructions |
| --- | ---: | ---: | ---: | ---: |
| Send accepted record | 102 | 44 | 10 | 156 |
| Open authentic frame | 115 | 47 | 10 | 172 |
| Open with authentication failure | 107 | 42 | 10 | 159 |

The totals include call instructions and both native key copies. Add the [provider cost](noise-aead-count-evidence.json) at its actual output alignment, and the bodies of the codec and workspace-cleanup calls listed in the [transport receipt](noise-transport-count-evidence.json). In particular, a failed open also calls the workspace wipe. The receive wrapper executes the same 172 surrounding instructions when the codec rejects an authenticated record. The codec and the provider each retain their own outcome-specific cost.

The [checker](check_noise_transport_count.py) executes the enrolled x86 instructions symbolically from the operations entry to return. It checks nonce, direction, key installation and reset, provider arguments, frame prefix and returned lengths. It checks the actual default resolver’s cipher vtable slots and assumes that this table and valid, disjoint slices reached the operation. The sender’s record length and the successful decoder's returned length are symbolic. The checked caller receives a completed codec result. Short wire and scratch buffers, repeated use, previous failure, an inconsistent public prefix, and failed authentication have separate receipt rows. The short-buffer cases each shorten the canonical size by one byte.

Replay `check_noise_transport_count.py SERVICE_ELF DIRECT_FRAMED_CLIENT_ELF` in the pinned x86 proof environment with Triton on the Python path. It also changes the nonce-setting instruction at each send/open call site and requires the altered programs to fail. The two normal architecture entry points bind both receipts and the enrolled binary hashes.

## Counts including the codec and workspace cleanup

The [codec replay](check_transport_codec_count.py) composes the wrapper ledger with the provider, record validation, fixed-capacity unpack, pack, memset, memcpy and the failed-open wipe. For authenticated receives, the existing [symbolic unpack proof](check_uniform_unpack.py) covers every encoded length, record header and padding byte. The complete unpack costs 25,545 instructions for the service request and 722 for the client response.

| Ordinary operation | Service user instructions across public alignments | With both buffer bases 16-byte aligned |
| --- | ---: | ---: |
| Open authentic request | 38,781–38,836 | 38,781 |
| Reject request authentication | 10,530–10,585 | 10,530 |
| Seal selected response | 6,170–6,232 | 6,202 |

These totals run from the operations wrapper entry through return. Opening uses the scratch and record destination bases. Sealing uses the scratch and wire bases, with the provider writing after the four-byte frame prefix. A REP string instruction counts once. The [receipt](noise-transport-codec-evidence.json) gives its public qword iteration counts separately. For a successful client request seal, authentic response open and failed response authentication respectively, the corresponding totals are 12,944, 6,762 and 5,505 plus the listed glibc calls at their actual public operands and selected implementation.

On the enrolled service’s ordinary supervised path, either eligibility value returns `Complete(16)`. The compiled caller passes that result to `encode_response` and forwards its 26-byte record to the sender. The replay starts at the successful selector return with the public buffer layout, Running gate and complete authenticated request. It also checks the selector's branch-free output and rejects a changed send-length register. The generic codec accepts a 10-byte status-only record. Its shorter copy belongs to a different input class than this supervised send. [Selected-response proof](service_supervisor.rs) · [Compiled selector](check_supervised_selector.py)

The outer count from handler return through the call into send is 42 instructions plus the 78-instruction response encoder, a 1,061-byte clear and a 291-byte channel copy. This prefix is outside the operations-entry totals above.
