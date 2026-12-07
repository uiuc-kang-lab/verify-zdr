# How many credited trials reached the retained responder?

An honest client can approve an attested offer before the handshake completes. The public approval rate therefore requires a minimum weight of ideal trials with an authenticated online return. To count the weight with a retained current responder witness, the proof uses the same weighted ideal trials, with one proposed correspondence to a protected run for each row. It checks the original draw and test cuts, that each earlier return precedes this run, and that the trial’s return log ends with exactly the suffix recorded by this run. Repeated rows can have distinct correspondences, and a row of weight zero contributes nothing. [Original threshold](../fresh-issuer-coverage/README.md) · [Same-run responder](../fresh-issuer-responder/README.md)

For a credited trial, the proof counts a retained current witness whenever the proposed run supplies one. An earlier issuance can have the same public key and signing input. That overlap does not force the trial into the earlier-return count. A matched stopped-current witness receives the next priority. Every other matched and credited row has a certified earlier post-draw return. A missing candidate, an unordered earlier return or a different log or cutoff contributes its full weight to the unmatched count. [Classification and weighted sums](tickets.rs)

Let `K` be the earlier client theorem’s minimum credited weight after archive and exception allowances. If unmatched weight is at most `U`, earlier-only weight at most `B`, and stopped-current weight at most `S`, the retained weight is at least **max(0, K − U − B − S)**. The verifier derives this for the actual historical approval weight and for its conditional archive upper bound. The two arms can have different total weights. The original threshold uses ε as the allowed difference between the real and ideal public approval probabilities. The three subtracted allowances are ideal trial weights.

For the preceding hypothetical 17-ticket ideal population, `K = 9`. Allowances of two unmatched, one earlier and two stopped tickets require at least four retained tickets. Applying this conclusion to a deployment requires the real approval law, justified bounds on those three ideal weights and a faithful correspondence to the actual client and peer. Multiple trials may identify the same run or signed statement. The retained handle is a proof witness. The public observer continues to see the original approval bit. V1 still requires a justification for the proposed shared issuer. [Worked threshold and verification](check.py) · [Release and experiment](../../assurance/security-experiment.md)

From the repository root, run the joined verifier and compare its receipt with the archived result.

```sh
source scripts/env.sh
python3 -B proof/fresh-responder-tickets/check.py --check
```
