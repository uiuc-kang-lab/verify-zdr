# Client completion and interrupted receipt delivery

A client can return the correct authenticated answer and flush its entire receipt while the service is still waiting to receive that receipt. This development fixture runs the production client and service functions on opposite sides of a Unix socket proxy. The proxy reads the complete 36-byte receipt into a local buffer, checks its 32-byte payload against SHA-256 of the actual response ciphertext, and waits for the client thread to return. Only then does it forward the selected receipt prefix and shut down its write half toward the service. [Socket fixture](relay.rs) · [Results](evidence.json)

The real model runs load the pinned 1,192,099,840-byte Qwen checkpoint and use the published eight-token request “What is 2 + 2?”. The client uses `protocol::connect` and `protocol::request`. The worker uses `Workspace::producer` and `protocol::serve_model`, including its normal checked producer and receipt reader. Three sessions exercise forwarding zero bytes, 17 bytes, and the complete 36 bytes. A second series exercises every cut from 0 through 36 using the same production client and the service's public callback adapter with a fixed answer. That series uses its own application handler. [Reference model run](../../assurance/evidence/encrypted-model-linux-2026-11-28.json) · [Production protocol](../../tee/nitro/src/protocol.rs)

All seven frames, including the original challenge and test offer from each session, cross real socket pairs. The relay handles their ordinary four-byte lengths, passes the handshake and encrypted request and response unchanged, then applies the receipt cut. It sees the response ciphertext and checks the final digest without obtaining a transport key. Each endpoint's meter delegates each read, write and flush to the real socket and retains only byte counts, the position of a zero-progress read on a nonempty buffer, and the position of its last successful flush. On a partial receipt the service reads exactly the forwarded bytes and then receives EOF. Its public API returns a generic session error. Forwarding all 36 bytes gives service success without an EOF read. The client returns the same Complete answer for all cuts. [Production model service](../../tee/producer/src/service.rs)

Fresh challenges and Noise keys vary across runs. The reproducible receipt contains structural counts, comparison outcomes and the public answer. The issuer and verifier are the original in-process Authority implementation from the integration test. The execution uses the local x86_64 Linux build of the selected source and the real Snow resolver. Deployment identity, a live Nitro issuer, ARM64 code correspondence, the frequency of particular cuts, and the behavior of a different relay remain separate conditions. [Development authority](../../tee/nitro/tests/session.rs) · [Archived ARM64 exchange](../duplex-application-response/README.md)

## Replay

From the repository root, select the pinned Rust toolchain and a scratch directory with space for the Cargo release graph. The supplied weight file must match SHA-256 `a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9`. The three model runs share one read-only weight vector and execute sequentially.

```sh
source scripts/env.sh
mkdir -p /dev/shm/receipt-interruption/tmp
TMPDIR=/dev/shm/receipt-interruption/tmp python3 -B proof/receipt-interruption-replay/check.py "$WEIGHTS" \
    --target-dir /dev/shm/receipt-interruption/target > /tmp/receipt-interruption.json
cmp /tmp/receipt-interruption.json proof/receipt-interruption-replay/evidence.json
```

The checker builds the original libraries offline with the repository's lockfile, prepends the exact development Authority to the standalone fixture and links it against those libraries. Four controls check that the report rejects a fabricated service success, a delayed client return, credit for receipt bytes present only in the proxy buffer, and an omitted EOF. [Checker](check.py)
