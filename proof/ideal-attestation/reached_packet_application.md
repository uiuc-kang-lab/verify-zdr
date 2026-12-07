# Application bound from a reached packet context

The public context bootstrap and the application continuation now use the same driver, queue and sealed packet port. The bootstrap starts from an empty scheduler, enrolls one context and requests the responder key through its public typed interface. A ready result carries a canonical bound offer and the matching framed ready reply. The proof replays the submitted commands and verifies the ordered sequence of forwarded calls, the port's state evolution and how many hidden challenger words remain. The continuation takes ownership of these live objects. It can address the context that produced the offer on its first suffix round. [Typed acquisition and execution](reached_packet_driver.rs) · [Public bootstrap](public_context_bootstrap.rs) · [Retained continuation](retained_packet_driver.rs)

The public history projection can read the challenge, the ordinary public bootstrap actions and replies, and the bootstrap outcome. The builder receives only the public history. A projection must prove that every history permitting continuation arose from a ready outcome. Refusal, silence, malformed evidence and a deliberately closed ready handoff terminate at the public prefix. The common observer evaluates its terminal test on the public history and an empty suffix. Either orientation of the test can accept there. Closed runs retain all prior packet calls and emit no suffix calls. Mapping the qualification interface to exactly what an application observer may see is a deployment obligation.

Each challenger arm has its own measured endpoint law and extraction of the reached scheduler, packet state and remaining words. The two ports can even have different state types. The theorem uses the same public observer, packet plan and publication rules in both arms. On each arm, the unconditioned law of the executable's public history **together with** its snapshot and remaining challenger state must agree with that arm's full measured prefix law. This includes closed and divergent prefixes before conditioning on the surviving handoffs. A deployment must establish this distributional agreement, provide the actual terminating provisioning implementation, and justify the positive-weight suffix couplings. [Full theorem and separate arm couplings](reached_packet_application.rs)

Let `q` be the number of equally weighted suffix bit tapes, `N` the total prefix mass, `m` the surviving handoff mass and `d` the divergent prefix mass. Let `E` be the packet allowance obtained from the two signed CryptoVerif inequalities on the full law, and let `L` and `R` be the proved application-arm allowances on surviving handoffs. Both acceptance differences and both guessing orientations use a cost of at most

```text
min(N*q, d*q + L + min(m*q, E + d*q) + R)     for m > 0
min(N*q, d*q)                                 for m = 0
```

The transfer restricts the full packet bound to surviving handoffs and compares the two measured application experiments. It uses the existing prefix mass decomposition and per-round arm loss proof. For `m = 0` the packet allowance and arm readiness certificates are unnecessary. Across a living prefix and suffix the per-channel query caps apply to their combined log. The resource assignments must cover the full scheduler channel caps even for a short suffix, together with the replication limits and the evaluated packet expression. Omit `--commands` in the packet calculator to use those full caps. A command ceiling is compatible only when every resulting channel count still covers its required cap. Proving that the executable qualification program realizes the exact signed CryptoVerif program with its assigned costs, and that its authorized issuer and observed inputs correspond to a real Nitro deployment, remain separate obligations. [Original full-prefix transfer](unconditioned_packet_application.md) · [Measured experiment](measured_application.md)

The executable test runs two public toy ports through the actual bootstrap and both orientations of the same observer. The first positive suffix request addresses the original responder context and consumes the next retained word. It also exercises an authorized but closed handoff, an issuer refusal, and a silent prologue. This batch covers a fresh initial context. [Typed test](reached_packet_vectors.rs) · [Verification receipt](reached_packet_application_evidence.json)

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_reached_packet_application.py > /tmp/reached-application.json
cmp /tmp/reached-application.json proof/ideal-attestation/reached_packet_application_evidence.json
```
