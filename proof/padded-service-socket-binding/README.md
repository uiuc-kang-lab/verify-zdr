# Accepted VSOCK descriptor in the padded ARM64 worker

For the retained service executable, suppose the worker reaches its listener call and libc returns an ordinary nonnegative descriptor from `accept4`. The worker puts that descriptor in the stream passed to `serve_model`. Its cancellation closure points to a second stack word containing the same descriptor. The intervening `close` takes the listener descriptor. An accept error takes an exit path that cannot reach this protocol call. [Checker](check.py) · [Replay result](evidence.json)

The checker decodes the candidate's ARM64 instructions and applies the existing frame-relative register and memory analysis. It follows the listener pointer and result buffer, the signed test on the returned descriptor, the writes of the success tag and descriptor, and the worker's branch on that tag. It checks the stream, cancellation word and pointer on every ordinary path from the success branch to the protocol call, including stores that overlap tracked cells. [Instruction semantics](../model-decoder/accepted_socket_machine.py)

This result uses ordinary ABI returns, the divergent Rust allocation and slice-index failure contracts, valid stack frames, and the writable ranges of the called constructors, libc routines and floating-point check. The kernel must implement the accepted descriptor's socket semantics and keep the descriptor live. Assigning an accepted guest connection to a specific external TCP peer still requires evidence for the relay and platform.

With Python 3 and the repository's Capstone verification environment, run the following on the restored padded service.

```sh
python3 -B proof/padded-service-socket-binding/check.py /path/to/selected-service > /tmp/service-binding.json
cmp /tmp/service-binding.json proof/padded-service-socket-binding/evidence.json
```
