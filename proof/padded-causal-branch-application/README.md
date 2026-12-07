# Causal packet rows in the branch-certified V2 application

Each outer setup supplies a deployment start and a host tape. The model derives its start from the original weighted packet roster row and that arm's orientation. It retains the row's channel sequence and the original machine cursor. Two rows can start at the same cursor and produce different replies, so the retained channels stay with the model through every cut. The host receives the causal guide's projected reply. [Model construction](join.rs) · [Original raw packet guide](../padded-causal-packet-guide/README.md)

The modeled conditional table repeats the original causal transition across its uniform ticket width. Given the legal reached schedule and original stop, the proof derives the packet segment certificate and exact stopped transcript. It then uses the existing roster bridge to prove the exact normalized vote rate for each arm. The initial observation projections must agree, and the selected action and signal must match the original packet execution at each reached cut. [Causal marginal proof](join.rs) · [Roster vote theorem](../padded-packet-roster-bridge/README.md)

The application theorem uses those two modeled marginals, the original packet fee, and separate branch certificates for the two exterior comparisons. The branch reserves are weighted at the original setup weights. If the two exterior masses are \(A,B\), the branch-retained masses are \(S,T\), and the packet fee is \(Q\) on denominator \(dM\), the acceptance gap is at most \(Q/(dM) + (A-S)/A + (B-T)/B\). The proof checks both signed inequalities with the original packet counts. [Joined application theorem](join.rs) · [Branch certificate](../padded-branch-reply-envelope/README.md)

This proof still requires the deployment conditional tables and branch reserves, coverage of the actual reached actions and their authorized signals, agreement of the terminal test and stop boundary, and qualification of the packet fee. The replay supplies no deployment probabilities.

Run with the pinned proof environment and the original roster fixture dependencies.

~~~sh
python3.11 -B proof/padded-causal-branch-application/check.py
~~~

The checker can reuse the exact qualified boundary and roster exports from the prompt-request receipt using the **--exports BOUNDARY ROSTER** arguments. It verifies their hashes before and after the strict joined run. The recorded replay used **--threads 3** for the joined article. The controls reject changing the arm's packet orientation or the original packet fuel. [Checker](check.py) · [Qualified exports](../padded-causal-prompt-request/evidence.json) · [Verification receipt](evidence.json)
