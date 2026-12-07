# Joined-service qualification on Nitro

The two registered attempts drew a public synthetic request after caller readiness. Both produced a signed completion using the joined service and its matched recipient. Both independent resource snapshots show an empty enclave inventory, CPU pool `1,33`, online CPUs `0,2-32,34-63` and zero reserved small hugepages. The archive retains each registered draw. [Registration](campaign.json) · [Signed replay results](verified.json) · [Digests of original traces](capture-integrity.json)

| Attempt | Public draw | Launcher user instructions | Detached wrapper and caller | Combined covered host user instructions |
| --- | --- | ---: | ---: | ---: |
| 01 | Refused | 568,421–1,976,582 | 9,347 | 577,768–1,985,929 |
| 02 | Admitted | 570,757–2,099,367 | 9,347 | 580,104–2,108,714 |

These intervals bracket host retirement from input opening to the signed receipt. The launcher forwards the last encrypted request byte before receipt and receives the first encrypted response byte afterward. Those observable cuts bound where to read the counters. Interval widths reflect uncertainty in the measurement. Two observations establish the exact detached count in this pair. The launcher intervals overlap and leave the difference between the two actual launcher counts unresolved.

Under the enrolled libc layout classes and an ordinary successful four-byte TCP header write, at most 89 detached instructions in each run remain outside the native sender accounting. For the joined service, the compiled-code replay and queue theorem separately price the ordinary completed 262-round generator at 2,015,148,178,841 instructions before the receipt. Adding the lower covered-host measurements gives conditional opening-to-receipt physical floors of 2,015,148,756,609 for refused and 2,015,148,758,945 for admitted. Other guest work can increase either total. The generator figure is a derived guest count. The host counter intervals measure the launcher and detached caller. [Sender accounting](sender-residual.json) · [Generator and receipt](../joined-service-response.md)

Replay in the pinned proof image with the reserved caller ELF and the enrolled verifiers.

```sh
python3 -B proof/v3-oblivious-inference/blind_opening_trials.py \
  --joined-service --reserved-caller --caller-ready --preloaded-selector --prepared-records \
  --caller-elf RESERVED_ELF proof/v3-oblivious-inference/joined-service-random-fixture \
  ORIGIN_OFFER_VERIFIER SERVICE_OFFER_VERIFIER COMPLETION_VERIFIER
```

## Exact host counts at earlier and later stops

The archived host sweeps give exact cumulative counts at three observed markers. Each count starts at the private input opening and includes the launcher tree and detached caller. [Replayed marker counts](marker-counts.json) · [Reducer](../joined_marker_counts.py)

| Marker | Refused | Admitted | Admitted minus refused |
| --- | ---: | ---: | ---: |
| Before request forwarding | 354,908 | 356,269 | 1,361 |
| Before last request byte | 577,768 | 580,104 | 2,336 |
| After first response byte | 1,985,929 | 2,108,714 | 122,785 |

For the matching ordinary joined invocation, a prefix before job authentication has zero generator instructions. A prefix after signing includes the entire generator. Applying those event orderings to the request and response markers gives equal generator contributions across the two arms at each marker. Exact equality of opening-relative physical counts in these particular runs would therefore require the refused run to have 1,361, 2,336 and 122,785 more **other guest instructions**, respectively, under complete host coverage. Guest retirement at these markers was not measured. The two independent runs also used different setup and scheduling draws. The differences alone cannot establish dependence on the input class. [Frontier theorem](../joined_generation_credit.rs) · [Physical cut and difference](../joined_stopped_retirement.rs)

Across opening to the first response-byte marker, the 122,785 extra host instructions in the admitted run divide exactly into 120,452 in the service-proxy thread, 1,618 in the launcher's main thread and 715 in the threads created to mark the counter cuts. The detached caller, enclave managers and remaining covered tasks each contributed zero to the difference. Before the last request byte the service proxy had retired zero since opening in both runs. At that earlier marker the difference was 1,879 in the main thread and 457 in the marker threads. The attribution uses lifetime-specific counters and the ordered marker births. It identifies which thread retired instructions and leaves the reason for its scheduling and internal control flow open. [Successive windows by task](marker-roles.json)
