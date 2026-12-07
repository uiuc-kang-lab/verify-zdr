# Timing brackets in the stopped V2 reply certificate

At a matched reachable history, the common host selects one allowed poll. Each arm retains its own local sample and completion bracket for that observation. The event is ready at the sample when its actual return time is at or before that sample. An open upper endpoint permits an unresolved or permanently pending return. The proof checks the possible pending and ready cases for each valid bracket. It keeps the original observation at the cut, including its timing if exposed. [Readiness proof](agreement.rs)

For each paired ticket the certificate can constrain the four combinations of readiness with evidence about their joint support. It must cover the ticket's actual combination. Using all four before applying the individual brackets is sufficient when stronger correlation evidence is unavailable. For example, if only joint pending and joint ready are possible, two uncertain brackets can still certify agreement. Different samples across identical windows can force a disagreement. The proof preserves each arm's original timing law, and the host uses its existing permitted history. Time samples, bytes, resource observations and private deliveries already in the model still have to agree as parts of the complete reply. A row whose remaining observations are unknown can be left unsupported.

A paired row earns credit only if all covered feasible cases agree on the complete reply and the actual successor pair is supported. The sum of the credits is a lower bound on the existing retained count at that action and history. The bound uses the two original normalized reply and successor columns and applies to every lawful common adaptive host and every finite stop. Reached unsuccessful tickets enter the established first-difference allowance through its survival product. The existing weighted-tape and outer packet composition results consume the same certificate. [Table bound and stopped comparison](agreement.rs) · [Weighted host tapes](../padded-supported-reply-envelope/README.md) · [Application composition](../padded-host-envelope-composition/README.md)

Run the strict checker in the qualified Verus environment.

```sh
python3.11 -B proof/padded-reply-bracket-agreement/check.py
```

The controls reject substitution of the left clock for the right and omission of a feasible pending-left, returned-right disagreement. Deploying the bound requires justified brackets and joint coverage for actual reached paired rows, the original conditional marginals, and timing evidence for the live collector. The archived client windows supply examples under their recorded conditions. [Native clock windows](../padded-native-v2-event-brackets/README.md) · [Strict evidence](evidence.json)
