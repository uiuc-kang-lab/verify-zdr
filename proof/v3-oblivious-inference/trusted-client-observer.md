# Running the observer on a trusted client machine

`session.py observe --upstream-relay-host HOST` connects the observer's upstream TCP socket to the configured host at the existing positional port. The enrolled client still connects to a listener on its own machine's `127.0.0.1`. The observer keeps that client's process and socket checks. The enrolled client authenticates the Nitro offer against its locally supplied policy and uses the existing encrypted session. The genuine fixed-frame producer, private decoder, notification receiver, staging writer, guard and addressed reader run on the observer machine. Cover preparation and admission also run there. [Collector](session.py) · [Relay routing](trusted_client_relay.py)

Use a client machine whose kernel, operator, tracer, runtime and local artifacts are independently trusted for this epoch. Supply the reviewed repository, enrolled client/helper binaries and pinned client policy on that machine. Keep the input and local capture output there. A configured TCP address establishes a route. Independent operational evidence establishes which machine ran the observer and who controlled its kernel. Local processes with sufficient authority on that machine remain in the ownership argument.

The service operator must already have a compatible non-debug service epoch and a one-connection TCP relay reachable from the client machine. The relay operator supplies its address and port. The code under `tee/nitro/src/bin/relay.rs` accepts the listen address as an argument. The development `session.py launch` harness chooses loopback and runs its own observer. The standalone launcher runs the enrolled service and relay for one connection. Start a fresh epoch for each observer run. [Service launch and evidence](standalone-service.md)

## Framed genuine fixture

Run the following in Bash from the repository root on the observer machine. Set `bin` to the directory containing the enrolled `nitro-framed-client`, `mailbox-encode` and `v3-addressed-gate`. Set `policy` to the pinned client policy, `relay_host` and `relay_port` to the operator-configured TCP destination, and `run` to a new local capture directory. This example selects the postfork v3 supervisor and the 64-byte arithmetic fixture. It requires x86-64 Linux with the candidate's pidfs, pidfd, timerfd and CPU-affinity facilities, the repository's observer Python dependencies, and a compatible local `strace` that can follow the observer's children. The trace prefix must be in the parent of the session directory because the observer uses those files while the client runs.

```sh
p=proof/v3-oblivious-inference
mkdir -m 700 "$run"
calls=exit,exit_group,sendmsg,sendmmsg,writev,write,recvmsg,poll,ppoll,select,pselect6,clock_nanosleep,timerfd_create,timerfd_settime,pipe2,fcntl,fork,vfork,clone,clone3,read,close,sendto
raw=sendmsg,sendmmsg,writev,write,read,sendto
strace -ff -qq -o "$run/checkpoint.timer" -e "trace=$calls" -e "raw=$raw" \
  python3 -B "$p/session.py" observe --upstream-relay-host "$relay_host" \
    --candidate-profile framed-recipient-v3 --canonical-candidate-role genuine \
    --fixture-case boundary64 --checkpoint-seconds 210 --forwarding-clock \
    --gate-publication --receipt-gated-output --addressed-exit-helper "$bin/v3-addressed-gate" \
    "$bin/nitro-framed-client" "$policy" "$relay_port" "$run/session"
```

For the matched cover use another epoch and a fresh `run` directory. Use `--canonical-candidate-role cover` and `--fixture-case hello`. Add `recvfrom` to both `calls` and `raw`. Supply `--addressed-reference "$bin/v3-verified-recipient" --owner-admission-helper "$bin/v3-owner-admission" --private-record "$record"`, where `record` is the cover's local 65-byte fixed private input. Cover preparation needs the enrolled checkpoint weights on the observer machine. Use `--reference-checkpoint "$weights"` for an immutable file accepted by the existing checkpoint verifier, or provision the pinned weights in the repository's fixed-round model location so the supervisor can copy and seal them.

## Reading the evidence

The successful `session/summary.json` contains `upstream_observer` with the configured host and port, the actual upstream socket's local and peer endpoints, the observer's monotonic clock domain and the operator-configured placement designation. IPv6 endpoints include flow and scope. Socket peer addresses identify network endpoints. The Nitro protocol authenticates the service independently.

Checkpoint, notification, pipe, local process and socket-return timestamps in this capture belong to the observer host. Offer observation wall-clock samples also originate there. Service-side launch, scheduling, lifecycle and cleanup records belong to the machine that collected them. Combining their raw monotonic numbers requires an independent clock relation. Same-machine EOF brackets and private descriptor ownership establish conclusions only within their own kernel. Paired application evidence still requires authenticated epoch correlation, host observations and a joint timing argument.

### Replay the trusted client's own observations

Run the following on trusted capture artifacts. Supply the pinned offer verifier independently. The optional trace directory contains the per-task `checkpoint.timer.PID` files from this observer. It enables checks for sender exit, frame completion, both pre-pipe forks and the bounds on final close.

```sh
python3 -B proof/v3-oblivious-inference/check_client_observation.py \
    "$session" "$offer_verifier" --profile framed-recipient-v3 --role genuine \
    --trace-dir "$client_traces"
```

The replay verifies the Nitro offer against the enrolled client policy, the 32-byte challenge and the observer's recorded offer time. It replays TCP returns and the recipient's output in the observer's local clock domain. The result records physical placement as unverified. It needs no service-host launch timestamps, and measures neither service-host events nor elapsed time between the two machines.

### Join the approved offer to the service launch

Collect the service operator's independent `launch.json` and `result.json` in a common directory. The existing launch format records the Nitro CLI enclave ID, allocation and running inventory with flags and measurements. The result also records the relay exit, initial and remaining enclave inventories, and hugepage allocation and restoration. The service operator must supply a completed report in this format when running the relay separately. Use an offline replay environment with the repository's pinned Verus toolchain, offer verifier and measured image enrollment.

```sh
source scripts/env.sh
python3 -B proof/v3-oblivious-inference/check_service_host_join.py \
    "$session" "$service_run" "$offer_verifier" --profile framed-recipient-v3 --role genuine \
    --trace-dir "$client_traces"
```

The checker extracts the signed module ID from the exact offer approved for the client's challenge. It compares the instance and full enclave identifier to the reported launch, and compares the inventory's PCR0–PCR2 to the approved client policy and enrolled image measurements. The host reports the launch allocation, flags and cleanup. Its logs can be copied. This identity match authenticates the enclave in the offer and establishes consistency with those logs. Physical observer placement, the origin and completeness of host logs, and timing across machines require independent evidence. The join reads no service-clock timestamp.

For count-balanced direct framing, select `--candidate-profile framed-recipient-v5` and pass `--addressed-exit-helper "$bin/v3-addressed-balanced-gate"` in either role. Build the recipient with `build_addressed_exit.sh "$stage" "$build" --balanced-receipt-gate`. The profile shares the v4 direct client, service and encoder. Its separate gate digest is enforced by launch and replay. The genuine observer checks the running gate executable against the sealed descriptor and saves its digest for replay. [Signed v5 loopback capture](framed-recipient-fixture/standalone-loopback-v5/join.json)

Select `--candidate-profile framed-recipient-v6` with the same balanced gate to run the sealed native stage. The observer loads the enrolled adapter from this repository before the staging thread starts. The replay checks its digest, its two fixed source reads and its native instruction counts. [Native stage and signed capture](native-closed-stage.md)

For a fixed completion marker in the live stage record, select `--candidate-profile framed-recipient-v7` with the same enrolled client and balanced gate. Retain the raw supervisor traces and pass `--trace-dir` to replay. V7 derives the recipient byte count in replay from the protected read history and the actual publisher and reader endpoints. [Completion-only profile](native-closed-stage.md)

Select `--candidate-profile framed-recipient-v8` to run the four-probe native reader with the same client, gate and service image. For standalone observer captures include `clock_gettime,ioctl,rt_sigprocmask,restart_syscall` in the strace syscall selection, with decoded arguments, in addition to the v7 selection. The integrated launcher includes these syscalls automatically. Keep `read` in the raw argument set for the slot-address join. Supply the observer trace directory to replay. [Fixed reader, instruction counts and residual work](fixed-pipe-reads.md)
