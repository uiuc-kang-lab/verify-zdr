# Attributing the returned response to an earlier service call

For a successful client and an ordinary returning service on the selected Noise pair, `attribute` proves that one of the following holds.

- The service opened the client’s previously sealed request, the client opened the service’s previously sealed response, and the handler ran on the original request body. The application output is exactly the completed prefix of that handler’s output buffer.
- An accepted client response or service request has an earlier seal outside its intended peer operation. The theorem identifies that operation’s global position, numerical key, nonce, associated data, ciphertext and plaintext. It can be an external call, a differently labeled session, or the opposite direction on the same numerical key.
- The accepted ciphertext has no matching prior seal on that key, nonce and associated data. Per-key replay of all queries through this open reproduces its exact answer. The record identifies either prior exposure, prior repeated encryption nonce, or a winning fresh acceptance on the unexposed, nonce-respecting prefix.

A service that stops before its third emission still leaves two concrete client operations to account for. No service response seal is attributed to that run. If the service reached its response attempt, both of its operations are available even when the response write or receipt read returned an error. [Attribution theorem](integrity.rs) · [Endpoint capabilities](../active-record-exchange/README.md)

## Which calls the theorem uses

The client’s request seal and response open obtain their keys, plaintexts and ciphertexts from the monitored client’s success capability. The service’s request open and response seal obtain the same fields from the service return’s third-emission witness. The schedule supplies occurrence positions and the other environment operations. A watched schedule slot carries no cryptographic operands. Each materialized watched call uses the first-record nonce zero and empty associated data, and the actual endpoint direction. The proof enforces each watched call exactly once, client seal before client open and service open before service seal. Across endpoints it allows any interleaving. Equal rows at different positions remain distinct operations. [Schedule and materialization](ledger.rs)

The ledger prefixes stop immediately before the selected open. Earlier operations on equal numerical keys count even if directions, owning sessions or logical labels differ. A matching ciphertext first sealed after the open does not enter its earlier return table. Two symbolic examples check both cases. In the fresh case the bounded game receives the selected key’s ordered input requests without their recorded answers. It recomputes the answer and retains the exact preceding encryption returns. Rejected opens, seals and explicit exposures all count. `fixed_budget` applies any supplied caps that cover that measured prefix. [Causal per-key game](../causal-record-authentication/README.md)

The conclusion is conditional on the two genuine endpoint capabilities, their match to the chosen Noise pair, and provider agreement on the reached local operations. The selected pair’s handshake authentication, secret-key distribution and computational integrity advantage require separate evidence. The theorem accepts global interleavings explicitly. Applying it to a physical deployment requires faithful chronological coverage of other calls and exposures on the selected key. This includes a possible successful service request open before an early return that never reached a response attempt. Its own source witness is narrower in that case. Session labels serve as bookkeeping; numerically equal keys share the game regardless of their labels. No probability estimate follows solely from these deterministic implications.

## Replay

From the repository root with the pinned Verus toolchain, run

```sh
source scripts/env.sh
python3 -B proof/source-record-integrity/check.py --check
```

The checker reconstructs both parent stages, compares all endpoint modules and both game articles, then verifies their complete combined crate with `--no-cheating` on one worker. Seven targeted mutations exercise the watched input, other-call copying, equal-key cross-direction origins, exclusion of later seals, exposed-key eligibility, earlier oracle results and absent service responses. Each must fail on a semantic verification condition. [Checker](check.py)
