# Host work on the private completion submission

The instruction game exposes the cumulative count, the two optional application bits and the qualified receipt stamp. The launcher separately observes socket returns, frame widths, offer bytes, clock readings, process identifiers and exits. A simulator using those fields needs a source for their joint distribution at every stop. The signed service offer authenticates its bytes. It does not specify stream fragmentation, the scheduler history or user-mode instructions consumed by the host. [Instruction-game observation](instruction_count_game.rs) · [Receipt view](receipt_time_profile.rs)

## Outer submission

The host forwards seven length-prefixed frames. Six body sizes in order are fixed at 32, 48, 48, 154, 16,445 and 32 bytes. The remaining body is the origin offer, between 177 and 12,438 bytes. With four bytes per prefix the exchange moves **16,787 plus the offer length** in wire bytes. Its successful path also checks EOF on both streams. The ordinary host reader loops on positive socket returns until it recovers each prefix and body. A single 16,445-byte response can consume two or 16,449 successful Python receive calls with precisely the same wire bytes. A bulk Python sendall can perform several underlying writes. [Ordinary collector](private_ingress_hardware.py) · [Executable grant comparison](private_completion_host_shape.py)

The opt-in `private_completion_hardware.py collect ... --fixed-relay` profile records `single-byte-ingress-v1` in host.json and uses one-byte Python socket operations for each header and body byte. It rejects EOF before the end, a zero-byte forward or an invalid advertised width. On successful completion each of its two forwarding directions consumes exactly one positive Python receive and one positive Python send per byte forwarded. A complete response contributes 16,449 of each. The validation checks each header before exposing its body to the forwarder. The host retains the existing frame artifacts and performs two final EOF reads. The size of a signed offer remains a public parameter of this host-transport count. [Fixed-byte implementation](private_fixed_relay.py) · [Collector and loopback tests](test_private_fixed_relay.py)

Python timeout handling may poll for readiness before attempting a socket operation. Signals, retries, OS scheduling, GIL contention, allocator state, filesystem writes and ordinary timeout/error exits can still change the host's native user instruction count. A local TCP regression with the maximum response, seven-byte peer submissions, five-second socket timeouts and a one-byte return path ran in about 0.09 seconds. Both public fixtures subsequently completed on Nitro with matching outer frame widths and 42,916 successful outer socket operations each. The matched exchange retired 209,540,312 host-user instructions for the admitted input and 226,756,300 for the refused input. [Signed Nitro pair and host counters](fixed-relay-fixture/README.md)

## Host counters and nested caller

The observer enables one pinned retired-instructions event per traced task and excludes kernel, hypervisor and guest execution. Its root starts the Docker CLI using `Popen`. The reported `caller_cli_pid` refers to that direct child. A successful CLI exit, receipt and signed challenge identify the caller action at the protocol level. Docker's daemon starts the nested caller process outside the launcher's descendant tree. Its application binary, Noise operations and independent clock checks therefore need their own coverage if in scope. Ptrace exec events in these lifecycle records carry task and birth IDs without executable names, arguments, file descriptors or container identifiers. [Counter configuration and event schema](host_task_lifecycle.py) · [CLI and manager lifetime checks](private_completion_counts.py)

The service-facing proxy separately handles a public service challenge and signed offer. Its post-offer copy workers already relay one byte per successful Python receive and sendall call. The outer host also reads the 65-byte public fixture, writes to the Docker input pipe, opens an ephemeral TCP listener, opens and writes evidence files, samples the clocks and waits for the Docker CLI. Service and recipient managers can run during the measured interval. Scheduling, GIL ownership, socket grants, clock returns and teardown outcomes influence those tasks between birth sweeps. The sweep data brackets their total retirement and identifies observed births. It cannot reconstruct the grant sequence or the point at which a particular byte entered a socket queue. [Host service proxy](recipient_pair_host.py) · [Birth sweeps](host-birth-sweeps.md)

For a retained action, run `private_completion_host_shape.py RUN OFFER_VERIFIER SERVICE_VERIFIER COMPLETION_VERIFIER --arm admitted` (or `refused`) in the pinned proof environment. It verifies the guest signatures before replaying the host's frame reader. The host-supplied relay label selects the source-level call-count calculation. The guest signatures bind the action and upstream offer, and the host remains responsible for the accuracy of its execution and PMU reports.

For fixed-width grants, the formal model proves that every positive read or write carries exactly one byte. For any prefix of an individual frame, it proves the read/write order and equality of each forwarded byte with its preceding read. Two equal-width frames cut after the same number of successful operations have the same projected endpoint, operation and width. Complete preceding frames compose in wire order. Including both EOF reads, the successful seven-flight exchange has 33,576 plus twice the offer length in Python socket operations. A physical PMU stop also needs a witness for its position relative to these operations. [Unit-grant proof](private_fixed_relay.rs)


## Sources of the ordinary launch-tree difference

Each lifetime inherits the role of its nearest identified ancestor. The launcher, service proxy, caller Docker CLI and two guest managers are role roots. Between proxy birth and teardown, the summed PMU bounds for every role collapse to a single value in both public fixtures. [Counter attribution](private_completion_counts.py) · [Signed hardware pair](private-completion-fixture/README.md)

| Host subtree | Admitted | Refused | Refused minus admitted |
| --- | ---: | ---: | ---: |
| Caller Docker CLI | 53,368,885 | 59,514,420 | 6,145,535 |
| Service proxy | 6,587,185 | 6,595,588 | 8,403 |
| Launcher and other descendants | 1,498,777 | 1,502,550 | 3,773 |
| Recipient manager | 44,084 | 51,441 | 7,357 |
| Service manager | 0 | 0 | 0 |
| Total | 61,498,931 | 67,663,999 | 6,165,068 |

The caller CLI handles container lifecycle and attached I/O. Its thread creation trees differed between the two runs. The counters locate the extra user instructions in the CLI subtree but cannot distinguish scheduling, transport, runtime and fixture effects within it. The caller container is created by the Docker daemon outside this subtree.

### Identical public startup control

Three consecutive invocations of the same Docker 25.0.14 CLI (build `0bab007`, binary SHA-256 `24f88d17d7a33c113660d7ce35f6bde5b347da9052e29d1e4f71fd4333e538a8`) started the pinned image with an empty stdin and ran `/bin/true`. All recorded tasks exited successfully. The CLI trees retired 46,332,918 instructions across 22 lifetimes, 39,255,402 across 20, and 48,076,245 across 20. These complete CLI lifetimes include public container creation, attachment and removal. The result establishes variation in a control with no application request. It does not estimate how often any particular instruction difference occurs in the application. [First trace](public-docker-startup-fixture/1.json) · [Second trace](public-docker-startup-fixture/2.json) · [Third trace](public-docker-startup-fixture/3.json)

Run the following from this directory with a fresh output path per trial on the authorized PMU host. The fixed public challenge keeps the tracer's supplied environment value identical in this control. The execution has no attestation or private caller.

```bash
sudo python3 -B host_task_lifecycle.py capture --count-user \
  --challenge 2222222222222222222222222222222222222222222222222222222222222222 \
  /tmp/docker-control-1.json -- docker run --rm -i --network host --read-only \
  --cap-drop ALL --security-opt no-new-privileges \
  sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98 \
  /bin/true </dev/null
```

## Host retirement around the signed receipt

With `--receipt-cuts`, the collector uses the delayed-input profile and creates two short-lived marker threads. The first marker joins before the launcher forwards any byte of the encrypted outer request. The second starts after the launcher has read the entire outer response. A caller that accepts the expected completion signature establishes the causal order from that request through credential-qualified notification and addressed child exit to the returned evidence. The trace verifier checks each marker's Linux TID against its direct creator and birth order. The original proxy-birth sweep remains the opening. [Collector](private_ingress_hardware.py) · [PMU replay](private_completion_counts.py) · [Signed event order](signed-receipt-order.md)

The lower host bound is the sum of lower per-lifetime increments from opening to the first marker. The upper host bound uses the second marker's upper increments. The window includes any marker work that retired before the actual receipt. Other tasks may keep running during each sweep. The host operator supplies the PMU and TID records. The completion signature authenticates the guest action. Combined retirement at the receipt still requires guest retirement bounds on the same coordinates. A host-only regression uses real pinned PMUs and rejects a substituted marker TID. Run `V3_TEST_RECEIPT_PMU=1 python3 -B -m unittest test_host_receipt_sweeps` on a qualifying Linux host.

## Serial forwarding to the inner Qwen service

The opt-in `--serial-service` launcher runs the service relay on one proxy thread. It follows the enrolled seven-frame exchange in order. After the challenge and offer, the five wire lengths are 52, 52, 1,085, 50 and 36 bytes. Each frame is read completely, validated against its public width and then forwarded. This removes the two copy workers and their scheduling order from the private interval. The host retains the same challenge and offer artifacts and forwards the encrypted contents verbatim. The proxy rejects truncated or incorrectly sized frames. It closes both outgoing directions and checks both peers for EOF after the final receipt. [Relay implementation](serial_service_proxy.py) · [Enrolled service wire replay](service-response-wire.md)

For a completed exchange, the total number of inner socket reads and sends is 2,632 plus twice the service offer body length. Two reads return EOF and every other operation transfers one byte. The outer relay has a separate count based on the origin offer length. Socket operation counts alone do not determine retired instructions; the launcher and service proxy can still execute concurrently, and timeout or interrupted operations require their own coverage. The PMU verifier checks that a declared serial proxy created zero children. [Loopback and framing checks](test_serial_service_proxy.py) · [Lifetime verifier](private_completion_counts.py)
