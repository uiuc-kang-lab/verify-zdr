# Live pauses in the selected ARM64 client

The checker runs the selected client's successful first request using the predecessor's post-approval Ready fixture, original native load segments, public deterministic Noise inputs, and an unnamed Unix socket pair. Each CPU profile runs the ordinary baseline, an execution gated only by the peer's response bytes, and an execution held at native milestones by QEMU. All runs finish the same successful request. [Native fixture and selected sites](../native-client-record-sites/README.md)

For the peer-gated execution, the host keeps the peer connected and withholds bytes at offsets 0, 2, 4, 11 and 35 of the 36-byte encrypted response frame. It waits for QEMU's syscall observer to report both the exact total already consumed and the outstanding receive size. While that receive is outstanding, the checker polls the real peer socket and the guest's fixture-result pipe. Both remain empty and the process is live. The host resumes each time by forwarding the next original bytes. The host keeps its write direction open through guest completion.

For the milestone execution, the emulator suspends at the original request entry, seal entry, first instruction after seal entry, seal return, completed request send, open entry, first instruction after open entry, open return, successful verdict branch, returned receipt call and request return instruction. Each stop is confirmed using the AArch64 program counter through a private Unix socket. The original straight-line prologue distinguishes arriving at a helper from having executed its first instruction. The observation checks the peer and the guest-result pipe and records completed public socket transfer sizes before resuming. A stop at the caller return address precedes its result check. At the request's own return instruction the guest has sent the receipt and the calling fixture has yet to publish its result.

The final checks compare both flights, the request, the response receipt digest, and the client's returned status, record length, and ten-byte prefix exported by the original fixture. The six runs use the same public vector. The two CPUs are QEMU configurations. The observations support the native examples for held prefixes. Extending them to all native sessions, a real Nitro approval, a production observer, or a distribution of stop points requires additional evidence. [Receipt](evidence.json)

On Linux, provide the recorded clang, LLD and QEMU ARM64 tools, the selected client ELF, Python Capstone and cryptography, and an executable toolchain with local Unix socket access. For a sparse checkout pass a full source checkout at the same revision using `--sources`. The checker verifies the inherited fixture and tool digests.

```sh
python3 -B proof/paused-native-client/check.py "$CLIENT_ELF" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --check
```
