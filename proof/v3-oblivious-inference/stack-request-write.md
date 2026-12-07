# Candidate framed request retirement

The inline-buffer client reaches its first 1,085-byte request write at instruction 15,301 of the framed sender. A full successful write returns a pending response after another 142 instructions. Native replay checks the prepared 1,052-byte input, request type, eight-byte identity, directional key, authenticated frame, descriptor, public offsets and zeroization of both plaintext buffers. The accepted and refused candidate tokenizer examples and the arbitrary-payload replay agree at every instruction and effective memory address for each registered grant schedule. [Sender replay](check_stack_request_write.py)

| Public grant schedule in bytes | Retired sender instructions |
| --- | ---: |
| 1,085 | 15,443 |
| 1, 512, 572 | 15,637 |
| EINTR, 1, EINTR, 1,084 | 15,854 |

Each observed short write adds 97 instructions to reach the next syscall. An initial interrupt adds 161 because the Rust error path installs its function table. A subsequent interrupt adds 153. The raw-count theorem accepts a cut at any retired instruction within a registered phase, using the last PC and its occurrence number. Complete preceding phases add their measured counts. Other tasks retain their own counts. Applying this theorem requires task-resolved raw records and their instruction positions. [Cut theorem](stack_send_window.rs)

The count starts at the framed-send entry. It assumes the caller has allocated its three request buffers, a live authorized channel, the enrolled warm libc copy and fill implementations, the vector cipher dispatch and the ordinary threaded cancellation state. Syscall results and scheduler choices are external. The concrete ciphertext check evaluates the candidate's own provider and compares its bytes to an independent execution of the enrolled framed sender over a local stream. For symbolic control and address checking, vector data results may be arbitrary. The live continuation also checks the identity, owner pointers, keys, mode and response limit of the returned pending session before the worker resumes. [Caller and buffer allocations](check_stack_response_wire.py) · [Concrete stream replay](check_stack_client_transport.py)
