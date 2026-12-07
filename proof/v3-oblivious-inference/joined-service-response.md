# Join the evaluator before sealing its response

The enrolled service can authenticate a scheduled miss while its evaluator still runs. Sampling consumes the public timer and freezes the slot. Transport completion and peer EOF can both precede the evaluator join. The old socket regression deliberately holds a worker until EOF. Consequently the outer completion receipt alone cannot charge that worker’s entire generation to the interval ending at signing. [Historical worker](supervised_model.rs) · [historical regression](test_service_supervisor.rs) · [joined-worker counting premise](service_model_floor.rs)

A separately staged candidate retains the sample taken at the same public deadline. Its single-use handler drops the job sender and joins the exact scoped evaluator before returning that sample to the issued response codec. A late worker can still yield the reserved zero tag. It now delays transmission even of that tag. A missing invocation drops the sender during cleanup. A panicking evaluator clears the sample and fails the supervisor. On a fresh successful invocation the join handle is present by construction. [Stager](stage_joined_service.py) · [handler](joined_service_handler.rs)

## What a completion can establish

For a policy that approves this candidate and a fresh matching genuine session, the following dependencies would hold on the successful delivery route.

1. The outer origin receives the authenticated private request. The genuine client prepares and encrypts the inner request from that input. The service opens the inner request and hands the job to this session's worker. The worker can already be blocked in its receive before the external opening.
2. Any generation entered from that job returns before the worker terminates. The handler finishes joining the worker before control returns to the service codec. The codec then constructs and seals the inner response.
3. The genuine client requires an authenticated delivered response, joins its receiving worker and exits successfully. The origin checks that exit, the private gate and recipient-child completion before requesting its outer attestation. The origin's signed binding includes the current challenge, epoch and service offer. This chain relies on the checked role, matching service policy and authenticated session. A host-relay EOF conveys none of those facts. [Client and service receipt route](service-exchange-floor.md) · [outer completion](private_ingress_completion.rs)

On the projected single-action retirement stream, the Verus induction places every charged generating instruction between opening and signing. It permits unrelated physical instructions at every phase, including after signing, and allows the evaluator to skip generation. A body miss alone gives no generation price. The projection still requires a matched release and a guest retirement model. A numeric credit needs evidence of the generator path and its native price on the new build. Startup before the job and service transport cleanup after sealing receive no credit from this order. [Physical credit lemma](joined_service_cut.rs) · [physical grant obligations](joint-isa-grants.md)

## Local checks

Run the socket controls against a fresh specialized service stage. The test-only observation immediately after sampling lets a peer hold the evaluator there, verify that its socket has no response byte, then release the worker and read the previously frozen zero body. Additional cases cover a timely body, failed initializer, bad width, authentication-side rejection, worker panic and repeated invocation.

```sh
python3 check_service_supervisor_runtime.py ORIGINAL_STAGE/tee --specialize-worker-initializer --joined-response
python3 stage_joined_service.py FRESH_STAGE/tee
cargo build --locked --offline --release --manifest-path FRESH_STAGE/tee/nitro/Cargo.toml --no-default-features --features machine-assurance --bin nitro-service
python3 check_joined_service_elf.py PATH_TO_SYMBOLIZED_NITRO_SERVICE
verus --crate-type lib --no-cheating joined_service_cut.rs
```

Six candidate socket tests passed. On the local optimized symbolized ELF with SHA-256 `cd13e65b62192c59af82e7e18e84555638069c9d61bf7ee9cc7c332821969f91`, the checked issued handler call at `0x52bc30` dominates response submission at `0x52bd09`. Normal returns after sampling pass through the finish call at `0x537af8`. On its handle-present branch the native join at `0x53770b` dominates return. The ELF checker resolves direct and relocated calls. The Verus run verified the induction with zero errors. [Socket tests](test_joined_service.rs) · [ELF checker](check_joined_service_elf.py)

Historical receipts bind the previous service. The matched enrollment below identifies the service and recipient used for fresh qualification. Transmission can be delayed by the evaluator or the scheduler and can exceed the outer timeout. Equivalence of private timing and a common physical upper bound remain open.

## Matched offline enrollment

The static-musl release service is `616222bbfee578595026e70ece9a5c618a9ac12c762ac85309f0dcbbbf66000d`. Two independently staged stack-wire source trees produced those exact bytes. The same build without the join reproduced the historical service. On the new ELF, the handler at call `0x20e50` dominates response submission at `0x20f29`. The handle-present join occurs at `0x2bacb`. The authenticated response constructor at call `0x18da9` dominates the frame writer at `0x18dd4`. The earlier GNU-linked local ELF serves only as a development control. [Native order and image measurements](joined-service-enrollment.json)

Rebuild the stack-wire source and framed client using the stack-wire recipe, then run the two commands below. Both image builds produced identical SHA-256 and PCRs. The recipient executable, framed client, private gate, native helpers and runtime libraries match the prior release byte for byte. Its sole changed customer file is the inner-client service policy. Diagnostic and launch tools use the existing signature verifiers with explicit `--joined-service` selection. Service and recipient measure the same bootstrap and retain independent PCR2 values. Qualification for a fresh signed run is recorded separately. [Stack-wire build](stack-response-wire.md) · [image builder](build_joined_images.py) · [prospective trial registration](joined-service-random-fixture/campaign.json)

```sh
./build_joined_service.sh STACK_WIRE_SOURCE NEW_BUILD
python3 build_joined_images.py HISTORICAL_SERVICE.eif NEW_BUILD/joined/nitro-service WEIGHTS.bf16 COMPLETION_ORIGIN STACK_WIRE_CLIENT BALANCED_GATE NEW_IMAGES
cmp NEW_IMAGES/enrollment.json joined-service-enrollment.json
```

## Generator work at the joined receipt

The release worker calls the generator at `0x1d9d4` (generator entry `0x513a0`). Across the original and joined service ELFs the replay compares ten reachable inference routines instruction by instruction, including their relative branches, linked targets, constant data, rotary table and reference aliasing. It checks the complete linked musl memcpy and memset leaves and reruns the original step, caller and reset proofs. Redirecting a reset to a same-width call of memcpy fails the comparison. A complete ordinary call in the certified shape and layout class therefore contributes **2,015,148,178,841** user instructions in this joined release. The inputs to this calculation include a valid decoder and cache, the original fixed dimensions, ordinary nonfaulting returns, the generator scratch at 8 modulo 16, the corresponding aligned cache/logit resets, and the original instruction model for completed REP instructions. The integrated checker derives all three alignment residues from the joined constructor, working allocations and worker capture. The native FP initializer sets MXCSR and x87 control and tests their readback. On ordinary uninterrupted success, its return branch leads to request decoding and generation without testing request validity. The worker uses validity after generation. [Placement replay](joined-placement.md) [Machine replay](check_joined_generation.py) · [Release results](joined-generation.json)

The receipt theorem follows the tagged generation cursor through the interleaved physical run. Each generation run advances by the caller, decoder and reset instructions between its two native cursor positions. Unrelated retirements leave the cursor fixed. The observed generator return fixes it at the end of the complete call. Joining that evaluator before sealing then places the full counted call between opening and the signed receipt, even when the earlier deadline sample returned a sentinel. For a faithful projection of the enrolled one-slot queue, closing the sender preserves an already queued job. The ordinary control-word readback rules out the other worker skip. The signed terminal state therefore implies an earlier completed call in this model. Verus checked 49 obligations, including bounds for a partial call and the count before job authentication and after signing. Three controls separately remove the observed return constraint, allow a queued value to be discarded on close, and allow an authenticated job before the early marker. All three fail verification. [Joined credit proof](joined_generation_credit.rs)

Replay the checked artifacts in the repository's proof container with `python3 -B proof/v3-oblivious-inference/check_joined_generation.py ORIGINAL_SERVICE JOINED_SERVICE` and `verus --crate-type lib --no-cheating proof/v3-oblivious-inference/joined_generation_credit.rs`.
