# Adaptive reads across retained application sessions

The router owns a slice of established application lanes. Its input is the addressed read chosen by the reader. A call at socket ordinal `i` borrows lane `i` and calls its request or response read method. A missing ordinal returns the tagged pending reply. Every other lane keeps its exact pre-call state, including its saved offset and any pending receipt. [Router and proof](routing.rs)

For each enrolled lane, the hypotheses identify its transport with the worker at the same ordinal and the preceding views in the sampled roster. The proof follows the roster's recursive definition to identify the view at that index. Every decoded fragment satisfies the application port's `supplied_part` predicate on that view. A read at the current live cursor must produce a decoded answer. A reply without a decoded answer must be the pending reply tagged with the original command. The checker strengthens the contracts of the existing endpoint methods and rechecks their bodies together. [Endpoint implementation](../padded-session-port/lane.rs) · [Application port](../padded-simulator-port/port.rs)

The reader may use its initial state and the entire public log of earlier commands and replies to select its next read or stop. For any finite round limit, the log records exactly the commands selected from those prefixes. Every lane that receives no command equals its initial state at return. The sampled rows and their key correspondence are ghost inputs. The executable reader sees the public log.

For two such executions on the same sampled roster, compare the command, returned bytes and end flag, or pending status at each round. The reader's decision depends only on that public projection. Equal prefixes therefore select the same command or stop. If both endpoints return a fragment, the roster determines the same bytes and end flag. If both are pending, the public replies also agree. Thus the first differing observation must be a read that is pending on exactly one side. This includes early stops and a zero round limit.

For any Boolean test of these read logs, the absolute difference of accepting weights is at most the weight of pairs with that first mismatch. A pair can have its own reader policy, roster and round limit, shared between its two executions. Dividing by the positive total weight gives the probability bound. Matching pending reads incur no charge, and each mismatching pair contributes its weight once. Applying the result to a measured release requires a pairing with its actual marginal distributions. [Stopped comparison and weighted bound](comparison.rs)

This proof starts with an enrolled roster whose sockets and key selections already correspond. Relating the release's physical readiness, timing, socket assignment, and private delivery to that initial state and its subsequent reads remains necessary. A pending reply still needs its own comparison with the deployed observation.

Run the checker using the [qualified exports](../padded-session-port/README.md).

```sh
source scripts/env.sh
python3 -B proof/padded-session-routing/check.py "$boundary" /tmp/v2-replay/roster
```

The strict replay compiles the router and the endpoint bodies. Its controls substitute socket zero for the selected socket, remove prior replies from the reader's input, discard the weight of readiness differences, omit a private delivery, and reverse which execution was pending. [Verification receipt](evidence.json)

## Reads interleaved with other V2 operations

The joint proof uses V2's original environment, host, coin tapes, private replies and stopping rule. A public round contains the schedule event and an additional observation field that the caller can instantiate with its timing and access observations. At a delegated read, the ideal world dispatches one fragment command on its current protected port. It retains that command's successor, preserves the private queue, and emits the decoded answer. Pending maps to the public absent answer. In particular, a pending reply and a decoded absent reply can agree at the public cut. [Restricted port transition and joint proof](joint.rs)

The comparison follows both worlds from the same history until the first observable difference. A difference in the additional public observations is charged first. If the schedule events differ at a read attributed to the same worker, exactly one side was pending and the other published an answer distinguishable from absent. Other differing public events are charged at their actual cut, including a read with insufficient attribution. When all public fields agree, different addressed private replies still incur a charge. The classifier uses its evidence only to name the cause. Supplying no evidence leaves the total charge equal to the original joint-game loss.

For the two packet comparisons, the application theorem bounds the absolute difference of accepting weights by the sum of the two first-difference weights and the packet acceptance bound. It requires full trial marginals on each arm and a common trial law for the packet comparison. The release must instantiate the two worlds, their complete observable fields, the permitted ideal simulator, the trial laws and the three numerical terms.
