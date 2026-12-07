# Collect a successor session on the observer’s Linux host

Run the retained ARM64 client on a trusted observer machine. The selected TCP endpoint must lead to an already running relay and enclave. The observer sees the TCP endpoint and the enclave’s authenticated offer. Identifying the relay binary executing on a remote host requires separate evidence.

For the measured x86 service, add `--service-arch x86_64` to the collector and to each `successor_witness.py` command. Both service profiles use the same ARM64 client. The service profile selects the release signature, enclave image, relay and client policy. The archival `prepare` and `verify` commands for x86 replay the retained parent capture, including its launch and shutdown records, offer approval and all 22 returned TCP calls. The signed archival review identifies the emulated client and the parent-side observer. [Release selection](README.md#selecting-the-witnessed-x86-service) · [Original capture](../padded-x86-nitro/session-evidence.json)

Supply the exact successor client and policy and a new local output directory. The only prompt accepted by this procedure is the repository’s public arithmetic reference case. The client generates its challenge and applies its own Nitro attestation and Noise checks.

```sh
python3.11 -B proof/padded-signed-package/collect_successor_session.py \
  --client /path/to/nitro-client --policy /path/to/client-policy.json \
  --relay "$relay_host:$relay_port" --output /path/to/new-capture
```

The collector runs private copies of the selected client and policy. It checks that the local TCP peer belongs to that child process before connecting to the remote relay. It forwards all seven padded frames, checks the SHA-256 receipt against the observed encrypted response, and requires the reference answer, zero client exit status and final client EOF. The clock bracket starts after receiving the complete offer and before forwarding it to the client. It ends after receiving the client’s complete first Noise flight and before forwarding that flight.

The completed directory contains the canonical policy, ordered public frames, local TCP call returns, phase summary, UTC observation window and `collection.json`. The collection record identifies both sockets through their roles, the selected relay endpoint, and digests of the artifacts and collector sources. Forwarded receipt bytes and completed local TCP sends show what reached the observer’s socket API. Guest-side receipt consumption requires separate evidence.

The standalone command collects unsigned observations. The procedure relies on the observer’s host integrity and clock. The separately authorized witness procedure can bind a fresh collection to the selected release and a distinct observer identity. Historical signature verification checks the recorded exchange at its recorded time. [Collector](collect_successor_session.py) · [Returned-call encoding](../../tee/release/observer_tcp_returns.py)

## Sign and replay a fresh observation

On the authorized independent observer’s ARM64 Linux host, select the release and observer public keys, their DER SPKI SHA-256 fingerprints, the release receipt digest, the verifier executable and its digest through the approved channels. The two signing identities must be distinct. Use new session and witness paths. The capture command validates the release, runs the selected client, checks every possible whole second in the observed client verification interval, and signs the checked observation with the observer key.

```bash
release=(--eif "$EIF" --client "$CLIENT" --relay "$RELAY" --policy "$POLICY"
         --receipt "$RECEIPT" --signature "$SIGNATURE" --verification-key "$OPERATOR_PUBLIC_KEY"
         --expected-signer-spki "$APPROVED_SIGNER_SPKI_SHA256"
         --expected-receipt-sha256 "$APPROVED_RECEIPT_SHA256")
observation=(--observer-key "$OBSERVER_PUBLIC_KEY" --expected-observer-spki "$OBSERVER_SPKI_SHA256"
             --verifier "$VERIFIER" --expected-verifier-sha256 "$VERIFIER_SHA256"
             --relay-endpoint "$RELAY_HOST_PORT" --session "$SESSION_DIRECTORY" --witness "$WITNESS")
python3.11 -B proof/padded-signed-package/successor_witness.py capture "${release[@]}" "${observation[@]}" \
  --observer-signing-key "$OBSERVER_SIGNING_KEY"
python3.11 -B proof/padded-signed-package/successor_witness.py verify-capture "${release[@]}" "${observation[@]}" \
  --expected-witness-sha256 "$INDEPENDENTLY_RETAINED_WITNESS_SHA256"
```

Keep the session directory together with the witness envelope. The witness commits to the archived files, returned TCP calls, endpoint, release selection and verifier result. Replay verifies the package and the observer signature, reconstructs the public frames and repeats the offer checks. The client checks the enclave identity through attestation. The observer can identify its upstream TCP endpoint; establishing which native relay executable ran there requires the operator's evidence.

To review an existing parent TCP/VSOCK archive, use the separate `prepare` and `verify` commands. They bind the reviewer’s signature to the archived observation under the archival-review purpose. The signature on a newly collected trusted-host session uses a distinct purpose and signs only after the checker verifies its private copy of the fresh collection. [Witness verifier](successor_witness.py) · [Witness tests](test_successor_witness.py)
