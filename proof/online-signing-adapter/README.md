# Online signature calls from the approved client

The verifier sends the current normalized public key, raw signed message and 96-byte signature to a public channel, waits for its Boolean reply, then uses that reply in the original branch. The channel’s send operation takes only those three byte slices. A send makes the request pending. A receive takes no new inputs, clears the pending entry and appends the answer. Each later verification therefore follows the earlier answers, including a false reply that ends the certificate path.

The source binding covers the typed public-offer caller, its Nitro adapter, certificate path, COSE verifier and scalar filter. For certificates the same borrowed TBSCertificate slice reaches the source hash and the channel. For COSE the existing signed-structure vector moves out of the hash helper and remains alive through the callback. The adapter retains the source hash and scalar checks. Neither a rejected scalar nor a failed pre-dispatch check opens a channel. The checker compares 14 executable bodies, including the send, receive and raw-message handoffs.

`dispatch_online` establishes the channel transition for any returned Boolean. `reached_decision` states the exact condition under which this call returns the original scalar-filtered native verdict. A filtered signature always agrees. Otherwise agreement is precisely equality between the returned Boolean on that normalized key, message and signature and the native predicate on the original point and SHA-384 digest. The higher-level approval and receipt theorems use the sufficient `aligned` condition over source-admitted point encodings, scalar-valid signatures and the oracle’s allowed replies. A concrete mapping must preserve the native verdict, including on source-admitted inputs that fail native curve validation. Cryptographic key normalization and the deployed oracle implementation are separate premises.

The adapter checks its budget **before** sending. A pending certificate request brings the number charged to at most 16 and carries at most 1,024 message bytes. The final COSE request brings the total to at most 17 and carries at most 16,297 message bytes. Completed false replies and a request waiting for its reply consume a slot. The per-invocation baseline may include earlier calls. `prefix` relates each ordered prefix of a returning invocation’s source log to the corresponding public-channel entries. These bounds measure query count and signed-message bytes. They leave machine running time and the law of a cryptographic game for separate analysis.

The host replay uses the historical AWS sample and the original NativeVerifier hash and signature method bodies. The live callback verifies all four certificate links and the 4,309-byte COSE signing structure. Its checking key is the compressed P-384 public point for the corresponding certificate. The host fixture uses an empty sentinel for a key that OpenSSL cannot validate. Production key identity remains a separate instantiation. The original preimages and signatures agree with the separately pinned ARM64 archive records. Tests also exercise a refused second certificate call, a changed COSE signature, a scalar rejection and a pending request. The original document rejects at the service-specific document gate before any signature call.

Run the one-thread strict Verus proof, semantic mutations, raw-handoff substitution controls and host replay from the repository root.

```sh
source scripts/env.sh
python3 proof/online-signing-adapter/check.py > /tmp/online-signing-adapter.json
diff -u proof/online-signing-adapter/evidence.json /tmp/online-signing-adapter.json
```
