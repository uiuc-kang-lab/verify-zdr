# Testing whether a padded request was sent

Two private inputs have the same eight-byte length. Both carry the stock request magic. One requests one token and the other requests zero. The actual request preparer accepts the first. The second cannot produce a legal packet operand. The relevant observation occurs when the host reads one byte from the beginning of that socket's request phase. [Inputs and request preparer](presence.rs) · [Stock input validation](../../tee/boundary/src/records.rs)

At an enrolled request-ready seat, the first machine step handles the submitted body and the second performs the public read. The route must select that request at the first step and enable the read at the next. The pending backend must admit the read, receive a read permit and use the matching application cursor. The accepted branch returns one byte of the actual frame. The rejected branch returns the addressed absent result. Both branches preserve the same preceding public history through the internal send decision. These are conditional executions of the interleaved packet application. Establishing that a release reaches both cuts, and what the host has learned beforehand, requires its own evidence. [Machine steps and returned events](presence.rs) · [Frame-backed read](../padded-interleaved-application/frame_backend.rs)

For any two weighted execution populations paired on the same total weight, apply the same simulator program to its pre-read information and coins in both. Let L and R be the actual accepting weights for the one-byte test. Let D be the weight of pairs whose earlier authorized information or supplied coins differ. Then at least one environment has an absolute simulator acceptance error of at least (L − R − D)/2 in weight units. Divide by the full population weight for the probability statement. The bound includes censored and failed trials through their actual votes. If both reads always complete as above and the simulator sees identical prior information, one environment has error at least one half. An earlier attributed scheduling, access or transfer event can change D. [Marginal acceptance bound](presence.rs) · [V2 observation boundary](../../assurance/security-experiment-v2.md#shared-setup-and-allowed-operations)

V2 now permits an addressed prompt acceptance bit at trusted client completion. When that event arrives before the decision in these two branches, their earlier authorized views differ and the equal-view premise does not hold. The request controller can use the bit at the qualified stock request cut. [Prompt notice adapter](../padded-prompt-acceptance/README.md)

Set the pinned verifier environment and run the checker from the repository root.

```sh
python3 -B proof/padded-request-presence-test/check.py > /tmp/padded-request-presence-test.json
```

The mutations change the rejected token count and the selected phase, truncate the run before the public read, or give no allowance for earlier information that differs. [Checker](check.py) · [Strict receipt](evidence.json)
