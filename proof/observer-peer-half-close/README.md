# What caused the observer’s final EOF in this fixture?

In two new Linux loopback exchanges the framing client successfully called `shutdown(SHUT_WR)` on the TCP socket that sent the final receipt. Before the child exited, the observer’s receiving socket was in `CLOSE_WAIT`, reported `POLLRDHUP` and had zero readable bytes. A second reference to the sending socket remained open when the ordinary observer subsequently returned zero from `recv(1)`. This establishes a peer write-half-close on these specific connections.

Each exchange uses one of the exact [public signed offers](../observer-reference-offers/public-fixture.json). The two measured profile identities and the local test signer’s historical approvals come from the [reference-offer exercise](../observer-reference-offers/README.md). The TCP connections, kernel samples and return logs in this article were acquired afresh. The framing peers use the public test challenge, synthetic flights, request, response and receipt. [Retained public sample](public-fixture.json)

## Which observations establish the result?

1. The ordinary observer launches the framing client and verifies the accepted TCP inode against the child’s descriptors. The child also transfers its connected socket over a private Unix stream using `SCM_RIGHTS`. A keeper checks Linux `SO_PEERCRED`, that child’s named descriptor, both endpoint addresses, the inode and `SO_COOKIE`. The child waits for confirmation that the keeper holds a reference.
2. On each of the seven frames, the sending peer records its positive sends and the opposite peer independently records its positive receives. Counts and SHA-256 digests for each returned slice match the independent public frame. The unmodified observer on the two intervening TCP legs separately records and replays its own sends and receives. The receiving peer’s own call records supply the delivery evidence. The combined frames total 1,615 bytes, with 175 sent by the client and 1,440 sent by the upstream peer.
3. After sending the 32-byte receipt, the client records the successful Linux shutdown return and waits on the private control channel. The upstream peer checks its complete receipt and acknowledges the sampling barrier. The keeper locates the inverse TCP connection and its descriptor in the observer process, samples `POLLRDHUP`, `TCP_INFO` and `FIONREAD`, then lets the child finish. The observer waits for that child’s stdout and exit before its final receive. The keeper checks its original socket cookie and inode again after the observer returns. Thus closing the child’s last descriptor cannot explain the recorded EOF.
4. The archive replay reconstructs the observer’s committed bytes, all peer return slices and the final receive. It also reruns the [strict fixed-reader proof](../bounded-committed-reader/README.md) and executes that reader against the new receive counts. At the terminal cut, the peer shutdown and the drained receiver are observed. Earlier per-frame FIFO commit instants in the reader remain supplied by the [finite replay schedule](../retained-observer-reader/README.md). The checks use explicit synchronization for cross-process order. The observer’s relative timestamps do not establish a common absolute timestamp for all four endpoints.

The normal operator-facing [capture and replay](../../tee/release/qualify_observer_tcp_returns.py) checks the signed release selection and independently pinned verifier. Replay additionally requires an independently supplied archive digest. The archive contains the observer’s calls and public bytes. A normal archive alone cannot establish which peer syscall produced EOF or authenticate an extra peer journal. This test relies on the trusted local collectors, checked code, same-run socket identity and an independently retained archive digest. There was no live Nitro issuance, approval of an operator release, sampling of production traffic or measurement of queue arrival times for preceding frames.

## Repeat

From the repository root, on Linux with the pinned Verus toolchain:

```sh
source scripts/env.sh
python3 -B proof/observer-peer-half-close/check.py --check
```

The default checks the retained pair and performs a fresh two-profile capture. It requires loopback TCP, a private Unix socket passing descriptors, and access to the fixture’s own procfs entries. `--replay-only --check` rechecks the archived data and compiled reader without opening sockets. `--record NEW.json` saves a fresh pair to a new file. No release signer or AWS account is needed. Eight negative controls per profile exercise the write-shutdown result, endpoint and descriptor continuity, terminal queue and readiness, observation order, and the peers’ own return data. [Reproducible receipt](evidence.json)
