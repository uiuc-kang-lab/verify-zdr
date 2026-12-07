# Observe graceful response interruptions on the successor

On an ARM64 Linux Nitro parent, supply two existing non-debug enclaves running the retained successor image. The collector starts one retained client per enclave, connects each through its own loopback TCP socket and VSOCK stream, and sends the public arithmetic reference request. It checks the local peer socket belongs to the corresponding child and verifies the local EIF and client against their selected full SHA-256 digests. Each client applies its normal attestation policy. The two guests handle separate requests.

```sh
python3.11 -B proof/padded-successor-nitro/interrupt_session.py \
  --cid "$worker0_cid" --peer-cid "$worker1_cid" --interrupted-role 0 \
  --cut 3 --client /path/to/nitro-client --eif /path/to/service.eif \
  --output /path/to/new-pair
```

Allowed cuts are 3, 4 and 61,473 bytes, counted from the beginning of the 61,474-byte framed response. Each guest is allowed to send the entire response to the relay. Once both responses are available, the relay sends exactly the selected prefix toward the interrupted client and calls `shutdown(SHUT_WR)` on that TCP connection. It checks client EOF with no receipt bytes, exit status 1, empty stdout and the ordinary request-failed diagnostic. Only then does the other relay send the full response to its client. The healthy client must emit the reference answer and exit zero. Its forwarded receipt must equal the SHA-256 of its own response ciphertext. Use fresh enclave CIDs for each pair because the service handles one request per launch. For a single interrupted worker, omit `--peer-cid` and select role zero.

The private output directory retains `pair.json` and a subdirectory per worker. Each worker includes the ordered complete public frames seen by its relay, the response bytes accepted by its client-facing TCP sends, the actual child stdout and stderr, policy, returned socket calls and summary. Local TCP sends measure acceptance by the socket API. Client outcome and guest receipt processing are separate observations. [Collector](interrupt_session.py) · [Original VM2 cutoff fixture](../padded-vm2-interruptions/README.md)

## Paired hardware results

On December 1, 2026, three fresh pairs ran the public arithmetic request. In each pair, both full responses reached the parent before it delivered a prefix to one client. The collector observed the interrupted client's EOF, exit and empty output before releasing the healthy client's complete response. The role interrupted was 0, 1 and 0 for the three respective cuts.

| Response bytes accepted by the relay's client-facing send | Interrupted client exit | Interrupted answer / receipt bytes | Healthy answer / framed receipt bytes |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 0 / 0 | 10 / 36 |
| 4 | 1 | 0 / 0 | 10 / 36 |
| 61,473 | 1 | 0 / 0 | 10 / 36 |

The full response wire length was 61,474 bytes. Each healthy client exited zero and returned the digest of its own response ciphertext. The auditor verified all six challenge-bound offers at the clock seconds bracketing client verification and rejected seven altered observations. These counts describe relay socket calls and client process outcomes from three deliberately interrupted pairs. Deployment frequencies and the exact prefix consumed internally by an interrupted client require separate evidence. [Audit receipt](interruption-audit.json) · [Offline checker](audit_interruptions.py)

```sh
python3.11 -B proof/padded-successor-nitro/audit_interruptions.py "$VERIFIER" "$EXPECTED_VERIFIER_SHA256" > /tmp/paired-interruption-audit.json
cmp /tmp/paired-interruption-audit.json proof/padded-successor-nitro/interruption-audit.json
```

The recorded result used the same native packaged-offer verifier as the successful successor session, with SHA-256 `fcf7f54e8d095c26fc060393f8eff400fa16da10bd32bc46e27d46b6b46cf817`.

The existing verified V2 frame projector also ran on each of the 117 nonempty relay returns in the six worker logs. Six final EOFs contributed zero bytes. On the client-facing response sends the three interrupted prefixes consisted of three header bytes, four header bytes, and four header plus 61,469 payload bytes. Every healthy response contained four header plus 61,470 payload bytes. The replay tracked receipt ingress and egress separately on each worker. With the pinned proof toolchain configured as in the completed-session bridge, run the following command. [Interrupted projection receipt](interrupted-prefix-evidence.json) · [Original bridge and toolchain](RETURNED-PREFIX.md)

```sh
python3.11 -B proof/padded-successor-nitro/check_interrupted_prefix.py "$VERIFIER" "$EXPECTED_VERIFIER_SHA256"
```
