# Uniform conditional system bound for an adaptive host

Fix one allowed host program and its tape in both experiments. At each reached cut it chooses an action or stops using the previous actions, the public replies it received and any signals the environment actually sent to it. The host rule has no input for environment-only data. The joint comparison can retain that data for an authorized terminal test, including private delivery to the environment. Equal permitted host views on the same tape give equal actions and stop decisions. A stop freezes the vote and makes no further call. [Host view and stopped semantics](envelope.rs)

The certificate describes the system's conditional response to every allowed action at each supported pair of states and matched history. Both transition tables use the same positive ticket mass \(N\); a row with integer weight represents that many tickets. Each paired table preserves the separate successor-and-reply marginal of each arm. At a cut with \(k\) steps remaining, at least \(K_k\) of its tickets must give equal complete replies. Every equal pair must lead to another supported pair of states. The host's action selects a table. The certificate supplies no probability distribution for that selection. [Action-indexed conditional certificate](envelope.rs) · [Original stopped horizon theorem](../response-token-budget/horizon.rs)

For any allowed adaptive policy and any authorized stopped test, the probability gap at a horizon of \(d\) steps is at most

\[
1-\frac{\prod_{k=1}^{d} K_k}{N^d}.
\]

The proof first bounds the gap by the mass of the first differing reply. After that difference, the same policy continues separately in each arm using its own reached history, and each vote comes from that arm's actual marginal. The proof then bounds the charged mass by the product formula. Early stops retain the weight of every unused suffix without adding a charge. The same bound applies when averaging over a common finite weighted distribution of supported initial states and host tapes. It needs no calibration of host action frequencies. [Vote and shared-tape bounds](envelope.rs) · [Separate marginal tapes](../response-token-budget/tape_law.rs)

The checked example compares a pending probe, a returned byte and an absent result. Each is an explicit observation. Equal pending replies allow the same next decision. A policy can stop on pending and continue on a byte once those histories diverge. Deployment use requires the actual conditional system marginals and justified agreement counts for the observable times, byte prefixes, pending replies, authorized signals and deliveries. The theorem supplies no numerical values for those counts. [Probe example and conditional premises](envelope.rs)

Replay with the pinned Verus environment.

~~~sh
python3 -B proof/padded-common-host-envelope/check.py
~~~

[Verifier and mutation controls](check.py) · [Strict receipt](evidence.json)
