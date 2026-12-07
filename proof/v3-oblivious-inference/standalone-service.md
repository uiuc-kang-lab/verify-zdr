# Launching the service for an independent observer

On the x86-64 Nitro service machine, supply the enrolled EIF, the pinned one-connection relay executable, a fresh output directory and the private address of a local interface. The service requires the same Nitro CLI, CPU allocation and noninteractive sudo access to Nitro CLI and the node 0 hugepage pool as the existing session launcher. Start with an empty enclave inventory. The public 300-second service lifetime starts at enclave launch, so prepare the observer before launching the service.

```sh
p=proof/v3-oblivious-inference
python3 -B "$p/standalone_service.py" "$service_eif" "$nitro_relay" "$service_run" \
    --profile framed-recipient-v4 --bind "$service_private_ip" --port 24597
```

Use an RFC 1918 IPv4 address or an IPv6 unique-local address reachable from the intended observer. Loopback is available for a same-machine integration test. The endpoint admits one TCP connection. Restrict access to the intended observer and wait for the service to print `Relay listening`. This message uses the relay process's own listening socket and leaves its single accept available. Start the trusted observer against that address and port. [Trusted client instructions](trusted-client-observer.md)

The launcher checks the EIF and relay digests, reserves the canonical session name, adds 262 two-MiB hugepages, and requests two vCPUs and 4,620 MiB. Before starting the relay it checks the running non-debug inventory, allocation and PCR0–PCR2. The relay exits after the one TCP/VSOCK session. The default 360-second timeout covers both waiting for a connection and completing the transfer. Use `--timeout SECONDS` to change the relay wait. The enclave enforces its own enrolled lifetime.

A completed run produces `launch.json` and `result.json`. The latter records the initial, running and final enclave inventories, the relay status, and hugepage reservation and restoration. Timeout or interruption triggers relay retirement, enclave cleanup and page restoration after an empty inventory is confirmed. On failure inspect `error`, `cleanup_error` and the reported inventory in `result.json`. A missing or unsuccessful report cannot complete the host join.

Copy the service records to the replay environment. Join them to the approved offer in the trusted observer's capture using the matching role, profile and enrolled verifier.

```sh
source scripts/env.sh
python3 -B "$p/check_service_host_join.py" "$session" "$service_run" "$offer_verifier" \
    --profile framed-recipient-v4 --role genuine --trace-dir "$client_traces"
```

The matching signed enclave identifier binds the offer to the reported epoch. Resource allocation, inventory and cleanup are service-host observations. The join records observer placement as unverified and makes no cross-machine clock comparison.

### Replay the archived loopback epoch

A genuine v4 capture ran the non-debug service and the observer in separate processes on one physical machine. The observer connected to the host relay at `127.0.0.1:24597`, received `2 +` and observed EOF. Its 17-byte frame reached the private pipe in one write. The signed enclave ID matched the service launch, the relay returned zero and the host restored its hugepage pool. [Raw capture and service records](framed-recipient-fixture/standalone-loopback-v4/evidence.tar.gz) · [Joined result](framed-recipient-fixture/standalone-loopback-v4/join.json)

From the repository root, `python3 -B proof/v3-oblivious-inference/test_standalone_loopback_fixture.py` checks archive integrity, consistency of the recorded identity and the one-machine scope. In the pinned proof environment, set `V3_OFFER_VERIFIER` to the enrolled offer verifier before running the same test. This also repeats the signed offer verification and raw-trace host join from the archived files.

The separately enrolled `framed-recipient-v5` profile uses the direct v4 client with the count-balanced `v3-addressed-balanced-gate` recipient. A genuine one-machine v5 run delivered `2 +` and reached EOF. The client wrote the 17-byte frame in one syscall. The gate's complete output path accounted for 46,107,135 user instructions from gate entry through exit. The signed offer matched the non-debug service epoch, and the host restored its hugepage pool. Both archives replay under the test above. [v5 raw capture](framed-recipient-fixture/standalone-loopback-v5/evidence.tar.gz) · [v5 joined result](framed-recipient-fixture/standalone-loopback-v5/join.json)
