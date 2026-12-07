# A second client finishes while the first waits for one byte

Two independently keyed ARM64 clients run simultaneously. The first receives all but the last byte of its framed response. QEMU records a live one-byte socket receive before and after the second client completes its handshake, sends its request, accepts its own response, returns its receipt and exits. At both cuts the first client has sent 82 bytes and received 87. Its result pipe and its peer socket have no bytes ready. Its pending receive holds it in the guest's ordinary I/O path. [Two-client controller and inputs](../two-client-access-observation/README.md) · [Native read accounting](../paused-native-client/README.md)

From the latter cut three separate executions give the waiting client the original last byte, the same byte with one bit flipped, or a peer write-side EOF. The first client accepts and sends its 36-byte receipt, rejects the full response at authentication, or returns an I/O error before calling open, respectively. On both emulated CPUs every run has exactly the same ordered watched instructions, peer transfer groups and bytes through that cut. The compiled public monitor sees only guest selection and the thirteen watched instruction locations. Its output before the continuation includes one finished seal for the first client and one acceptance for the second. The private results and syscall state are separate fixture checks. [Verified monitor](../client-access-monitor/README.md) · [Recorded prefixes and continuations](evidence.json)

The public prefix admits all three observed continuations. An observer can learn the first client's outcome when the later evidence arrives. The experiment places no probability on the three cases. It compares the recorded instruction and transfer projections, each with its own order. It does not establish equality of timestamps, every hardware access, or all possible thread schedules. The debugger controls the selected instruction stream and the peer controls its final socket action. Physical attestation, the deployed collector and the joint distribution of native leakage remain open.

```sh
source scripts/env.sh
python3 -B proof/blocked-client-continuations/check.py "$CLIENT_ELF" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --check
```
