# Inline response ciphertext in the two-guest client

The standard V3 service negotiates a 16-byte response limit. Its encrypted response, including the length header, occupies 50 bytes. The client now holds those 50 bytes in its worker stack frame. Thus their contents never reach glibc as the start of a freed allocation. In the earlier client, a match between ciphertext bytes 8–15 and the allocator cookie added 14 instructions in the checked allocator class. The candidate keeps the dynamic buffer for other negotiated limits and also includes the initialized cover readiness byte. [Staging change](stage_stack_response_wire.py) · [Previous allocator evidence](worker-response-return.md) · [Cover readiness](cover-readiness-candidate.md)

The compiled genuine worker calls the original framed send and authenticated delivery routines. With ordinary successful calls, an empty unpoisoned publication slot and an uncontended lock, it preserves all authenticated response bytes, the logical length and the validated status through publication. The readiness result matches the answer predicate, the admission bit and the strict clock cutoff. The replay allows arbitrary body bytes, all valid status/length combinations, either admission bit and either public clock class. The three private scratch buffers are cleared at free, and the published response retains its allocation. [Native replay](check_stack_response_wire.py)

| Negotiated response limit | Modeled caller and response-constructor instructions inside the exchange function | Selected worker instructions from genuine worker body entry through publication and return | Caller frees |
| --- | ---: | ---: | ---: |
| 15 | 6,274 | 6,487 | 5 |
| 16 | 6,271 | 6,484 | 4 |
| 17 | 6,290 | 6,503 | 5 |

The selected instructions include the qualification and publication functions. The native replay supplies successful ABI returns for framed send and receive, memory allocation and release, copies, descriptor close and the publication clock. It checks exact buffer ownership and the underlying call arguments relevant to the storage change. The physical proof accounts separately for instructions inside those callees, earlier work and other task lifetimes. For the standard profile the send call is selected instruction 66, the authenticated read call is 131 and its return continuation begins at 132. The first qualifier call is 6,299, the publisher call is 6,413 and the worker body returns at 6,484. A mutation selecting heap storage at width 16 fails the replay. [Physical prefix theorem](stack_response_window.rs)

## Reproduction

Build from the staged direct-frame baseline in the pinned offline environment. Two fresh builds produced client SHA-256 `e52a72f9f0a572912ed277af77e65d483f1c9a28e3665eeba88612e05c75cf43` and passed the 21 framed-client tests. The proof environment supplies Triton for the native replay.

```bash
p=proof/v3-oblivious-inference
"$p/build_cover_readiness.sh" "$direct_frame_build" "$candidate_build" --stack-response-wire
client="$candidate_build/output/target/x86_64-unknown-linux-gnu/release/nitro-framed-client"
python3 -B "$p/check_stack_response_wire.py" "$client"
python3 -B "$p/build_recipient_origin_eif.py" "$service_eif" "$service_bound_origin" \
  "$client" "$balanced_gate" "$service_policy" "$candidate_build/common.eif" \
  --stack-response-wire > "$candidate_build/guest-image.json"
cmp "$candidate_build/guest-image.json" "$p/recipient-pair-stack-wire/guest-image.json"
```

The resulting EIF is pinned separately. The runtime collector, signed receipt verifier and birth-sweep verifier select it with `--stack-response-wire`. The old and new enrollments reject each other's guest identity under the selected profile. Both profiles use the same service-bound completion format and the same Qwen service. [Guest identity](recipient-pair-stack-wire/guest-image.json)

## Two signed Nitro runs

The enrolled stack-buffer client completed both public fixtures. The recipient completion and service offer verified for each challenge, across four distinct enclave lifetimes. Between the two exchange cuts, the host task tree retired 6,943,797 instructions for the admitted fixture and 7,020,072 for the refused fixture, a difference of 76,275. Each number is the exact host count between the sampled cuts for that run. Guest execution is outside those host counters. The public fixture selector and the independent schedules prevent this pair from establishing a bound for private inputs under a common public action. [Admitted capture](recipient-pair-stack-wire/counted-admitted/) · [Refused capture](recipient-pair-stack-wire/counted-refused/) · [Signature and host-count verifier](host_birth_sweeps.py)

The enrolled recipient callback and the parent wipe contribute a further 34,999 instructions for admission and 35,002 for refusal on their checked ABI paths. Adding them to the corresponding host counts gives conditional lower bounds of 6,978,796 and 7,055,074. The sum omits the service and all other guest work. Replay with `guest_exchange_floor.py` and the same archive, guest identity, recipient and service verifiers, enrolled origin ELF, and `--stack-response-wire`. [Native floor checker](guest_exchange_floor.py)

The compiled candidate's request preparer, record sealer, record opener and receipt hash also ran on the two public fixtures. The caller supplies its actual prepared payload, request ID and directional keys to the codec check. The enrolled service opens the resulting 1,085-byte request and returns a genuine 50-byte response. The candidate authenticates it and passes its plaintext to the publication replay. Both arms traverse the same 6,484 selected caller instructions and effective addresses. The check uses public handshake coins and models successful framed I/O. [Candidate codec replay](check_stack_client_transport.py)

With `check_stack_client_transport.py CLIENT SERVICE --model WEIGHTS`, the enrolled decoder and encoder consume the decrypted request, then the service slot supplies either the computed body or the deadline-miss body. The admitted and refused cases ran with both service outcomes. The candidate's opener rejected a modified authentication tag on an independent copy of each receive state. Readiness was set only for the admitted result completed before cutoff.

The framed-call replay executes the linked `send_framed_request` and `read_and_deliver` on a local stream socket pair. The native sender returns the pending channel consumed by the native receiver. The peer checks every request byte and the 36-byte receipt, including the SHA-256 digest of the 46 ciphertext bytes. The worker consumes the returned plaintext. A changed tag results in a cleared output buffer and an empty receipt stream. All four model and deadline cases passed. This replay checks the three Rust deallocation calls at the ABI using harness-owned buffers. Kernel execution, guest allocator instructions, and wall time are outside the replay. [Framed session harness](stack_framed_session.py)
