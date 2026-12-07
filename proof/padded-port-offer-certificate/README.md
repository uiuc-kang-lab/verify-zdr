# Full row coverage through two launches and two offer reads

The four-round schedule launches worker 0, reads its offer with the chosen public budget, launches worker 1 and reads its offer with that same budget. Both launches and both reads execute on every row of a roster with at least two workers. If the budget is positive and smaller than an available offer prefix, the visible event returns exactly those bytes with the short-read flag clear. Refused offers and shorter visible prefixes remain in the population. The test can make any decision on the complete returned history.

For each worker and row, the certificate derives the source offer policy from the actual worker choice on the preceding workers' views and derives the responder key from the selected numerical ticket. The issuer premise is on raw restricted-port commands and replies. Starting at the row's selected protected state, each issue command must carry the selected nonce and socket. The result must echo the socket, issuer context and nonce. A ready reply must contain a valid offer bearing the numerical responder key and the source policy's exact raw offer bytes. A refusal must correspond to an absent source offer. The public stopping rule must match the selected worker's policy. The theorem does not assume equality of the two histories, matching final votes, or per-row port supply. [Source, setup relation and certificate](certificate.rs)

The checked `provision` entry executes the existing protected issuer and retains the original responder alongside its public reply. Its postcondition establishes the raw reply relation when the reached responder key and returned body align with the numerical row. This is a per-row source/issuer setup condition. A deployment still needs a coupling establishing it for the prescribed issuer and worker laws. In particular a verifier cannot choose new protected starting states after seeing a challenge to justify that marginal. [Restricted issuer](../padded-simulator-port/port.rs)

Two general results describe the schedule boundary. Until the first launch, the proof needs no issuer premise or guess at a future reply. After launch, any bounded adaptive schedule may interleave reads of the currently selected offer phases across workers, missing-worker reads, zero-budget reads and ordinary delivery actions. Its reached launches must use the specified next nonce. The protected issuer state advances only on launches in this region. A positive read of an existing worker after its offer phase is outside this certificate.

For the four-round schedule, every positive-weight row is certified and the weighted simulator first-read loss is zero. The application corollary consequently retains only the original worker cryptographic charge and deployed-to-source discrepancy. It preserves the original independent marginal requirements, with no estimate asserted for either remaining term. [Weighted theorem](../padded-simulator-port-bound/README.md)

Run the checker with the same pinned boundary and roster exports as the weighted bound.

```sh
python3 -B proof/padded-port-offer-certificate/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The controls accept a different echoed nonce or redirect worker 1's read to worker 0. [Verification evidence](evidence.json)
