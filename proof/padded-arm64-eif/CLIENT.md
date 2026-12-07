# Unsigned padded development client policy

The original release packager generated this 675-byte policy from the deployment manifest embedded in the unsigned padded ARM64 EIF and its PCR0, PCR1 and PCR2. The exact policy SHA-256 is `f4f155ced2f716b6e152ac9f78eea543d79c813768d1609a190c10d0b600e2b7`. The replay hashes the whole EIF and checks the recorded manifest identity and the PCRs from both Nitro CLI and the independent byte measurement. It translates the CLI's recorded SHA-384 debug label into the spelling the original packager accepts. The canonical byte matcher rejects a changed expected PCR and extra trailing whitespace. [Policy](client-policy.json) · [EIF measurements](evidence.json)

The selected ARM64 client loaded those bytes under QEMU 10.0.13. Across two loopback sessions it sent the 32-byte challenge and closed after receiving a complete offer, with the relay write side and prompt input held open. One offer carried the candidate’s correct public deployment fields and the archived AWS sample document, which does not attest this candidate or the new challenge. The other substituted the stock domain with that same sample. Both returned exit status 1 with zero subsequent client bytes and zero standard output. The generic refusal diagnostic does not identify which predicate rejected either offer. [Client evidence](client-evidence.json)

A separate check reconstructed both workers’ original loopback streams from the saved locally signed fixture and matched all four directional SHA-256 hashes. The public framing helper checked each challenge, offer, two 48-byte handshake messages, 16,421-byte encrypted request, 61,470-byte encrypted response and its 32-byte receipt. Those streams exercise local framing. Hardware acceptance for this EIF remains open. [Original TCP captures](../padded-joint-schedule/REPLAY.md)

From the repository root, use the local toolchain image with network access disabled. The emulated client contacts only the loopback relay created by the checker. The default command regenerates the policy in a temporary directory and compares it byte for byte with the checked-in policy.

```sh
docker run --rm --network none --user "$(id -u):$(id -g)" \
  -v "$PWD:/work:ro" -w /work sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98 \
  python3 -B proof/padded-arm64-eif/client-check.py
```
