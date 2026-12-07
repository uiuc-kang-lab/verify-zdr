# Direct client in the service-bound recipient

Both signed v2 fixtures execute the genuine request branch of the same framed client. The origin guest's command is `/usr/bin/v3-recipient-origin`. It launches `/opt/v3/nitro-framed-client`, SHA-256 `f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be`. In the independently measured Qwen guest, the command is `/service`, SHA-256 `926eb519e4918aab47768c5ee2e7410d6b558520e39e2ef763cbc3a8a15c8e03`. The client policy embedded in the origin guest names that service and its PCRs. [Origin enrollment](recipient-pair-v2-fixture/guest-image.json) · [Service and recipient receipts](recipient-pair.md)

The native replay reads the actual commands, executables and client policy from both pinned EIFs. In the origin ELF it checks that the command constructor receives the client path, the environment is cleared, and the role key is set to `genuine` before spawn. Those calls dominate the successful relay finish and acquisition result. Successful acquisition is a prerequisite for the signed completion. In the client ELF, the seven-byte role comparison selects the machine call at `0xa7a02d` to `genuine_request` at `0xa79270`. This applies to selector 1 even though its private input is refused. Two negative controls modify the enrolled role string and the compiled client's comparison respectively. [Verified executable and epoch mapping](recipient-pair-v2-fixture/client-role.json) · [Compiled replay](check_recipient_client_role.py) · [Acquisition implementation](../../tee/nitro/src/bin/recipient_origin/pipeline.rs)

The receipt authenticates the guest PCRs and public transcript. The dispatch conclusion uses the measured program's ordinary successful execution semantics, including its standard-library command and environment operations. This establishes which caller the native instruction proof applies to. The receipt provides no retired-instruction count for that caller.

To reproduce, run in the release proof image with both original EIFs and the two pinned verifiers.

```bash
source scripts/env.sh
export RUST_MIN_STACK=67108864
cd proof/v3-oblivious-inference
python3 -B check_recipient_client_role.py "$origin_eif" "$service_eif" \
  "$V3_BOUND_RECIPIENT_VERIFIER" "$V3_OFFER_VERIFIER"
```
