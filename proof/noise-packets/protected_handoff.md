# Exact handshake partners at the protected handoff

A protected handoff now requires the selected client and service receivers to retain the same two 48-byte Noise flights. On the production `Channel<P>`, the accessor reads the two fixed arrays already stored in the channel. Its contract equates those bytes with the transport’s transcript. The constructor reads both endpoints itself and compares all 32 key bytes and all 16 tag bytes in each flight. [Channel accessor](protected_handoff_channel.rs) · [Endpoint check](protected_handoff.rs)

Admission also requires three facts about the scheduler’s own game history.

| Recorded event | Required match |
| --- | --- |
| Successful initiator publication | The original attempt, its enrolled context and the entire first flight match. Every publication of those same bytes in that context belongs to the selected attempt. |
| Responder exchange | The responder in that context took the exact first flight as input and returned the exact second packet. |
| Successful initiator finish | The selected attempt in the same context submitted that exact second flight and received `FinishOk`. |

The executable history records the actual oracle arguments and return values at those three call sites. It retains the public packet projection of each responder reply. It stores only successful finishes from the application event stream. Verus proves that these records represent the scheduler’s game logs and that the extra history uses at most twice the attempt limit plus the context limit in rows. The partner check accepts exactly when the endpoint transcripts agree and the three history conditions hold. The original enrollment, lane-state and application-limit checks still apply to the constructor. [History theorem](protected_handoff_history.rs) · [Protected conversation](protected_conversation.md)

Two attempts can use the same responder context. If they publish different first flights, the check identifies which one corresponds to the responder’s bytes. If both publish identical first flights in that context, the constructor refuses the ambiguous handoff. An oracle may accept a fabricated second flight during finish. The constructor still checks that the responder actually returned that packet. This establishes byte-level agreement with the recorded exchange. The caller supplies correctly typed endpoint roles, a ready handler and equal private session descriptors. Correlating private keys, counters, physical connections and the deployed binaries with those states remains part of the deployment proof.

The erased fixture enrolls three attempts across two contexts and deliberately allows the game to accept arbitrary second flights. Two schedules admit the rightful attempt. Twelve schedules reject wrong origins, ambiguous publications, substitutions of either handshake packet and mismatches in either private endpoint. Eight semantic controls alter event recording or partner checking and must fail verification. [Erased schedules](protected_handoff_vectors.rs) · [Checker](check_protected_handoff.py) · [Evidence](protected_handoff_evidence.json)

From the repository root, reproduce the evidence with the pinned toolchain.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_protected_handoff.py > /tmp/protected_handoff_evidence.json
diff -u proof/noise-packets/protected_handoff_evidence.json /tmp/protected_handoff_evidence.json
```
