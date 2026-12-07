# Consumed bytes on a fixed-width frame read

The padded reader requests one frame in a caller-sized buffer. On every return, the inbound stream extends by exactly the prefix present in that buffer and the outbound stream is unchanged. A successful read consumes the full width. A failed read consumes strictly fewer bytes, including the possibility of zero. The caller selects the width from the public session limit and validates the encrypted frame only after this operation succeeds.

The checked stream adapter implements this I/O contract with a loop over native reads. Interruption can delay a return indefinitely. The statement about returned reads alone assigns no probability or elapsed time to a stop. [Reader](reader.rs) · [Stream adapter](../../tee/boundary/src/stream.rs)

Run `python3 -B proof/padded-fixed-read/check.py /graph/applications/exports` with the repository's pinned Verus environment. The controls skip the read or treat a short read as complete. [Verification evidence](evidence.json)
