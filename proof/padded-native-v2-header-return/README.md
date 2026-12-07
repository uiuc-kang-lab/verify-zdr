# Match an enrolled Qwen response header to the original raw receive

For the selected padded profile, a published response frame has 61,474 bytes
and begins with `00 00 f0 1e`, the big-endian encoding of the 61,470-byte
ciphertext length. For a read within these first four bytes, the current lane,
its previous bytes and the actual returned slice suffice to check byte
agreement with **every** published frame of that form. This also covers a
short header return and reached EOF. The header is independent of the private
result and of the ciphertext bytes that follow.
[Profile and encoder proof](../padded-header-scheduling/README.md)

`header_agreement` establishes the byte and cursor premise of the original
native successor. `original_header` uses the frame already in the selected
model state's addressed bank. It proves the original receive appends the
corresponding physical return to the original history, updates the addressed
lane and consumes a tape entry. Applying it requires a published canonical
frame, the original reached receive, and agreement of the return geometry.
No comparison of the model's ciphertext body to a captured body is needed
at this cut. A different time, absence, EOF or return length can still incur
a discrepancy. [Joined proof](header.rs) · [Verification receipt](evidence.json)

## Hardware observation

On the rebuilt Qwen release, the development installation nominated the first
four-byte upstream response receive at ordinal 15 on socket 0. A fresh
non-debug Nitro launch returned exactly `0000f01e`. The collector stopped
at that commit and retained the original socket journal and stop. The
distinct development observer signed the ordinary stopped statement. Replay
checked the operator and observer signatures, signed Nitro offer and launch
identity, sampled relay and VSOCK custody, and header lane advancing from
zero to four. Its wrapper calls bracket 1,829,923,248 ns. Timing authority
and deployment frequency still require qualification.
[Hardware receipt](hardware.json)

The first acquisition attempt passed a nomination file path to the Python
collector API, which takes a decoded nomination. It failed before capture.
The second used the decoded request. Both launches restored the enclave
inventory and small huge-page allocation. The original protected captures
remain in the operator workspace. The public receipt records only the
development cut and its checks.

## Replay

Use the boundary and roster exports from the strict enrolled-controller x86
build. Use the existing serial installation, capture, and ordinary stopped
statement signing procedure. The relying party supplies its current request,
lane and trusted key fingerprints to `header.py`. The observer signs the
committed journal as part of the stopped statement. The adapter authenticates
that statement and the exact journal bytes it uses, and writes a new protected
header result. It has a distinct output format from a signed full-frame
return nomination. The existing full-frame return path applies to body
receives. [Serial qualification](../padded-native-v2-serial-qualification/README.md) ·
[Full-frame return](../padded-native-v2-signed-return-cut/README.md)

```sh
source scripts/env.sh
article=proof/padded-native-v2-header-return
python3 -B "$article/check.py" "$BOUNDARY_EXPORTS" "$ROSTER_EXPORTS" > "$WORK/header-proof.json"
python3 -B "$article/replay.py" "$HEADER_CAPTURE" "$X86_CLIENT" "$REBUILT_VERIFIER" > "$WORK/header-cut.json"
cmp "$WORK/header-cut.json" "$article/hardware.json"
```

To create a release timing sample from the same capture, supply a new
output directory under an owner-only parent. The first command also verifies
the original hardware offer and signed stop. The second independently
reconstructs the sample from the resulting digest-named files.

```sh
python3 -B "$article/replay.py" "$HEADER_CAPTURE" "$X86_CLIENT" "$REBUILT_VERIFIER" \
  --timing-output "$PRIVATE_OUTPUT" > "$WORK/timing.json"
cmp "$WORK/timing.json" "$article/timing.json"
python3 -B proof/padded-v2-serial-release-bound/native_return_timing.py \
  "$PRIVATE_OUTPUT" "$(jq -r .descriptor_sha256 "$WORK/timing.json")"
```

The [timing receipt](timing.json) identifies the unsigned draft and the
original typed observation. Assigning this cut probability mass requires a
reviewed occurrence on an original arm and an authorized timing disclosure.

## Fresh capture with signed readiness and retirement

A second development capture used a single held relay pidfd and durable
one-use lease from readiness through retirement. The pre-launch inventory
was empty. The readiness verifier checked the non-debug running enclave,
measured policy and idle listener before admitting the capture. The stopped
journal contained eight upstream custody samples. The selected header
returned `0000f01e` in a wrapper interval of 1,801,839,834 ns. After the
original relay exited and the enclave terminated, the observer signed the
empty retirement inventory. The host restored its initial huge-page count.

The [route and timing digests](custody-timing.json) refer to the same
launch. The protected package includes the signed installation, claim,
readiness, stop and retirement inputs. Both development signing keys were
generated for the trial by the same harness. A deployment release still
needs independent trust in those roles and the original occurrence weights.

With the retained capture and a fresh owner-only output destination, replay
the offer, validate the full route with the release witness packager, then
reconstruct the header timing sample.

```sh
python3 -B "$article/replay.py" "$CUSTODY_CAPTURE" "$X86_CLIENT" "$REBUILT_VERIFIER" \
  --custody-timing-output "$PRIVATE_OUTPUT" > "$WORK/custody-timing.json"
cmp "$WORK/custody-timing.json" "$article/custody-timing.json"
route=$(jq -r .route_witness_sha256 "$WORK/custody-timing.json")
python3 -B proof/padded-v2-serial-release-bound/signed_witness.py \
  "$PRIVATE_OUTPUT" < "$PRIVATE_OUTPUT/$route"
python3 -B proof/padded-v2-serial-release-bound/native_return_timing.py "$PRIVATE_OUTPUT" \
  "$(jq -r .descriptor_sha256 "$WORK/custody-timing.json")"
```
