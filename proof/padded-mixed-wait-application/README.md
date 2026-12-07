# A bounded-retry application with waits and corrupt recipients

The real and ideal experiments use one observer for the entire stopped history. It can vote on a wait or returned read, a corrupt endpoint’s output, an environment-private reply and the retained states of its registered corrupt endpoints. The host still receives only public observations and the environment’s explicit signal. The source runs the confirmed application’s original ordinary operations. Its timed interface leaves the occurrence of physical waits and returns to the registered backend. [Shared timed protocol](../padded-wait-experiment/README.md) · [Corrupt endpoint adapter](actors.rs)

Fix the registrations before enrollment. An ordinary corrupt callback receives its own input and retained state, an encoding of the public observations reached so far, and its command. A private reply addressed to a corrupt recipient enters that recipient’s FIFO mailbox. The next activation consumes one queued notification. A record supplies its actual bytes. When the mailbox is empty, the callback may obtain a result from its own registered authorization operation. A silent activation can update local state. The theorem requires the corrupt recipient table to be disjoint from the honest private addresses used in the experiment. The original confirmed world checks its honest address index before releasing an ordinary record. Such a record consequently stays outside the corrupt inbox. The routing theorem also applies to a reached exterior transition that genuinely returns a distinct registered corrupt recipient’s record. The corrupt party’s own lawful authorization operation supplies its separate ordinary result when its inbox is empty.

On each reached ordinary, delegated or corrupt transition, the proof reconstructs exactly the live actor states and mailboxes from the preceding full history and the new row. The environment retains each original private row. The registered backend’s read operation sees its own state, the public read coordinates and permitted coins. The shared host and ordinary simulator never receive the actors’ mailboxes. These properties allow the final vote to use live corrupt state and the actual stopped history. [Transition and mailbox proofs](actors.rs) · [Full-run observer and induced tests](observer.rs)

## Application inequality

Let U be the number of uniform complete retry tapes, M the weighted honest roster mass and C the number of copies of each successful rank. Let R and I be the two within-arm first-discrepancy counts from the timed experiment. They distinguish timing, returned reads, other public changes and private replies at the first disagreement. Let F count failed tapes on which the two stopped experiments return different final votes. If the original one-worker price on each induced rich tester is at most εᵢ after normalization, the bound for positive U and M is

```text
|Pr[real accepts] − Pr[ideal accepts]|
    ≤ (C M / U) × Σᵢ εᵢ + [C (R + I) + F] / U.
```

The εᵢ range over the honest registrations. The proof uses the original rank product for successful tapes and evaluates the same rich test on the reached failed-run histories. It also proves U = C M + number of failed tapes and F ≤ number of failed tapes. An observed private record, corrupt message or wait may change the application vote directly. No separate error for substituting an honest-only vote appears. [Application theorem](application.rs) · [Original retry counts](../padded-retry-application/retry.rs)

The tester’s corrupt work includes its live execution, reconstruction of retained state for the final vote and the vote’s own trace. The proof identifies this exact trace with the actual timed source tester. Fixing later honest tickets induces the original honest challenge observer and counts any recomputation needed to prepare those later policies. Numerical primitive ceilings still require measured bounds for the whole tester, including the ordinary host, protected operation, encoding and other simulation costs. [Challenge and trace accounting](observer.rs)

## Correspondence and reproduction

The fixed recipient ownership and ordinary authorization functions must agree with the deployment. The two exterior state/coin laws, the retry-tape law, the real and ideal failure starts, and the physical timing backends need deployment evidence. The ideal exterior starts with the common initial corrupt state on successful ranks. Failed-tape starts supply their own states and coins. Their disagreement is measured from the resulting stopped votes, while any claim about correct initialization or release within a failed run needs separate evidence. The comparison provides a finite application bound conditional on those choices.

The checker extends the timed experiment’s staging graph with the original rank laws, mixed registry and normalization arithmetic. It uses the same nominal source and target types for the physical timing proof and the mixed application. [Checker](check.py) · [Receipt](evidence.json) · [Toolchain setup](../padded-rank-joint-law/README.md#reproduce)

```sh
source scripts/env.sh
python3 -B proof/padded-mixed-wait-application/check.py > /tmp/mixed-wait-application.json
```
