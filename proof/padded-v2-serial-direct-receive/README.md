# Check a V2 serial receive that returns before any pending observation

A qualified direct-return source supplies the committed receipt for the
actual fresh `Packet(Receive)` selected by the timing-aware policy. The
driver checks the enrolled address, original request and full native
ordinal, and retains the projected gate's own ordinal. It checks the
reached frame prefix, raw lane, original environment choice, returned
bytes and original geometry. [Receipt checks](direct_receive.rs) · [Raw receive correspondence](../padded-native-stop-successor/README.md)

The one machine step delegates to the original scored receive and
appends exactly its existing packet row and private fields. The existing
timing permit governs whether that row also contains the returned
timing observation. The protected serial ledger records admission and
successful completion of the same original token in this step. The
source supplies the recorded wrapper-before sample from the original
observer clock and the committed return. That sample bounds the socket
invocation from the wrapper; kernel entry requires separate evidence.
The step emits the packet reply only. [Exact step and disclosure](direct_receive.rs)

The existing serial driver handles other operations. The direct path
requires the gate to be open and both operation slots empty. At that
fresh receive cut an invalid direct grant stops, even if the boundary
source supplies an ordinary grant. A valid fresh direct step is the
only admitted operation at that cut. Deployment
must prove the grant derives from the trusted original callback, that
its two observed cuts have no intervening selected observation, and
that the complete runtime ledger projects to this retained ledger.
Worker qualification and the exterior laws must use the exact augmented
driver and fuel when applying an application bound.

Replay with the pinned Verus toolchain and authenticated warm exports
from the serial timing driver receipt.

```sh
python3.11 -B proof/padded-v2-serial-direct-receive/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
