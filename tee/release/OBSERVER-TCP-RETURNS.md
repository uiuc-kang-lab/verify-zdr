# Capturing the trusted observer’s TCP return boundaries

The optional collector records the TCP calls made by the forwarding process on the trusted client host during one completed public reference request. Its two sockets face the validated client on loopback and the selected upstream relay. On each leg it records the socket, operation, positive demand, returned count and monotonic nanosecond readings taken immediately before and after the Python socket call. Each positive `recv` contributes the exact public bytes it returned. Each positive `send` contributes only the prefix that the observer's local socket accepted. Their lengths can differ on the two legs. [Collector and cut checker](observer_tcp_returns.py)

| Source of evidence | What it identifies |
| --- | --- |
| Signed release with EIF bootstrap verification | The selected client, service, model, policy, PCRs and guest boot components. The guest's vsock dequeue proof covers bytes already in an ordinary receiver-side queue under its stated contracts. [Guest queue proof](../../proof/guest-vsock-dequeue/README.md) |
| Existing completed v2 session | Seven directed frames, their bytes and the whole clock second after each complete forwarding call. V1 omits three frame bodies. Individual socket calls cannot be recovered from those lengths and times. [Original archive](qualify_client_session.py) |
| New observer TCP archive | The original v2 record plus the observer's returned calls, including its own final `recv(1) == b''` on the client-facing socket after the selected client exits successfully. The forwarder reads header and body separately, then sends until the entire frame has been accepted locally. |
| Selected native client or guest kernel | The client's own second-flight read boundaries, peer acceptance, guest receive backlog and kernel blocking state need evidence at those endpoints. The separate native loopback study observed the selected client under controlled inputs and shutdown schedules. [Native TCP fixture](../../proof/committed-tcp-reader/README.md) |

The archive’s rows have the form `[socket, operation, demand, returned, before_ns, after_ns]`. Times are relative to one monotonic origin in the observer process. They bracket the API call and include host scheduling. A returned row supports a prefix ending just before or just after that call. An attempted call that stays pending or raises, a failed session or a connection that was never accepted produces no published archive. A zero on the observer’s client-facing socket describes that read only. Peer half-close, empty queues elsewhere, platform disposal and elapsed time in a kernel syscall require separate evidence. The published output identifies one checked public request and its answer. It supplies no frequencies or real/ideal joint law.

## Acquire and verify

Supply an operator-authorized signed release directory, an independently pinned release key, its trusted ARM64 client, the reviewed offer-verifier executable and its independently obtained SHA-256, the approved service profile, and a permitted relay serving that release. Use a trusted Linux observing host with a trustworthy clock and entropy. Capture consumes the one-request session. The collector locates the loopback socket on the snapshotted client process using the ordinary ownership check. It publishes to a new file only after client success, offer verification, receipt validation and exact return-trace replay. It handles the fixed public reference request only. [Acquisition CLI](qualify_observer_tcp_returns.py) · [Release requirements](../../assurance/RELEASE-EVIDENCE.md)

```sh
args=(--directory "$APPROVED_RELEASE" --verification-key "$PINNED_RELEASE_KEY"
      --trusted-client "$TRUSTED_CLIENT" --service-profile "$APPROVED_PROFILE"
      --offer-verifier "$OFFER_VERIFIER" --expected-verifier-sha256 "$VERIFIER_SHA256"
      --archive "$OBSERVER_ARCHIVE")
python3 -B tee/release/qualify_observer_tcp_returns.py capture "${args[@]}" --relay "$AUTHORIZED_RELAY"
python3 -B tee/release/qualify_observer_tcp_returns.py replay "${args[@]}" \
  --expected-sha256 "$INDEPENDENT_SOCKET_ARCHIVE_SHA256" --verify-client-clock-window
```

Retain and independently authenticate the capture’s **`socket_archive_sha256`**, observer identity, source revision and verifier provenance. The separate `archive_sha256` identifies only the nested v2 session. Both modes verify the actual signed EIF and bootstrap. Replay also requires the recorded collector source hashes and pinned offer helper to match the reviewed versions. The record of where the observer ran depends on that trusted host. Hashes alone attest to bytes, not who recorded them.

Replay checks the socket, method and requested remainder on every call, including short sends and short reads, and verifies the exact ordering of the monotonic brackets. It recomputes a domain-separated SHA-256 commitment over those fields and the original wire slices, including the final empty return. Its `observer_returns.phases` lists each recorded receiving and sending cut beside the protocol direction. The `observer_monotonic_brackets_ns` list is ordered by those header reads, body reads and frame sends, then the final zero. The v2 wire frames retain their original forwarding times.

The regression suite uses public local TCP fixtures and a stub offer verdict for the capture-orchestration test. It exercises the real frame copier, client ownership check and digest replay. No checked-in fixture is a live Nitro session.

```sh
(cd tee/release && python3 -B -m unittest test_observer_tcp_returns)
```

An optional signed envelope identifies the observer public key, the release-verification key and the exact measured release for a completed capture. [Witnessed capture and historical replay](WITNESSED-SESSION.md)
