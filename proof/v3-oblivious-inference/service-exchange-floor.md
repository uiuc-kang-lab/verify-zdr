# Service work between the two observed host cuts

A successful genuine exchange requires **at least 45,026 service-domain user instructions** for opening the authenticated request, returning through its caller and sealing the authenticated response. This floor applies to both signed fixture arms under the enrolled ABI and peer correspondence. It uses neither the model's decode path nor the tokenizer's completion or runtime class.

| Disjoint service interval | Lower bound |
|---|---:|
| Caller instruction entering request open | 1 |
| Authenticated request open through RET | 38,781 |
| Caller continuation from open RET target through response seal CALL | 80 |
| Authenticated response seal through RET | 6,164 |
| **Service total** | **45,026** |

The pinned service ELF has the request open CALL at `0x201cc` and the response seal CALL at `0x20e93`. Accepted open returns RAX equal to one. The checker confirms that the failure successor cannot reach the seal and that the success check, handler call and response encoder call dominate the seal. It computes shortest remaining instruction distances in the caller CFG, counting each caller instruction once, including CALLs, and assigning zero to the intervening callee bodies. The shortest distance from `0x201d1` through the seal CALL is 80. Every path to that CALL can reduce the remaining distance by at most one per instruction. [Native checker](service_exchange_floor.py)

The service authenticates the 1,085-byte framed request and seals a 50-byte framed response. Sealing can carry any valid 10–26-byte inner response record in the generic ABI. The replay takes the minimum of the existing machine-code codec, provider and musl ledgers over all 17 lengths and all scratch and output alignment classes. This includes the 10-byte status-only record. The proof charges the wrapper, provider, key updates and each memory routine once inside its operation. The counted caller instructions lie outside those operations. [Native transport composition](noise-transport-count.md) · [Service and client ABI receipts](noise-transport-codec-evidence.json)

The host opening cut holds the adapter before it writes the fixture selector. In both cases the enrolled origin launches its framed client in the genuine role. That client's checkpoint joins the request worker, propagates an unsuccessful receive and requires the joined response even when the private readiness bit is false. An authenticated response from the attested Noise responder on this session therefore places a service open and seal before the recipient callback and the closing cut. This inference uses the checked genuine role, trusted client and service control flow, honest execution of the enrolled ABIs and the authentication and peer-key correspondence assumptions. The signed reports identify the epochs and the bound offer; they contain no service PCs, alignment records or guest counters. [Genuine client binding](check_recipient_client_role.py) · [Noise peer correspondence](peer_response_keys.rs)

For the archived swept pair the measured host floor plus the native recipient and service floors gives **7,028,336 admitted** and **7,027,370 refused**. The lower bounds say nothing about the sign of the difference between the completed physical workloads. Other guest tasks, intervening callees, repeated execution and service inference can contribute additional instructions. [Recipient floor](guest-exchange-floor.md) · [Physical composition](service_exchange_floor.rs)

Reproduce in the native-proof environment with the enrolled binaries and signed verifiers.

```sh
python3 service_exchange_floor.py recipient-pair-v2-byte-relay/swept recipient-pair-v2-fixture/guest-image.json \
  "$V3_BOUND_RECIPIENT_VERIFIER" "$V3_OFFER_VERIFIER" "$V3_ACK_ORIGIN" "$V3_BOOTSTRAP_CLIENT" "$V3_SERVICE_ELF"
```

When the authenticated service body contains a nonzero byte, the slot selector requires a published body from the model worker. This includes a timely tagged count-zero refusal. From the original generator RET target through the last slot-byte store there are 47 caller instructions, 22 in the ID wipe and 80 in the reply codec. The native checker establishes that the generator return dominates the last store and that the last store dominates eligibility publication. Cancellation has its own cost. [Native installation cut](check_service_installation.py)

For a raw capture starting before the matched generator call and extending past the complete slot installation on that worker, the physical theorem adds the 2,015,148,178,841 generator instructions and at least 149 subsequent worker instructions to the 45,026 service transport floor. The combined service floor is **2,015,148,224,016**. Separate task identities prevent double counting transport and model work. A zero-tag deadline miss retains the original 45,026 floor. A signed transport receipt on its own establishes neither the selected body nor those worker capture boundaries. [Physical model and transport floor](service_model_floor.rs)

A later cut that covers the entire matched model worker through its joined return admits a stronger accounting rule for deadline misses. The service subtotal includes the 45,026 transport instructions, the full projected worker control-path count, and 2,015,148,178,841 generation instructions whenever the worker reached generation. A disconnected worker or failed floating-point initialization contributes its own control-path count and zero generation work. The proof uses separate worker and transport task identities and the enrolled native windows. A host that only sees the earlier response or socket EOF still needs evidence of where the worker was then. The staged TCP control actually holds the worker until after the peer sees EOF, then allows the join to finish. [After-join theorem](service_model_floor.rs) · [Held-worker regression](test_service_supervisor.rs)

## Concurrent client, recipient and service counts

The physical join adds the enrolled client's genuine execution through worker publication, the origin and recipient handler windows, and service transport work in the same host interval. It uses the distinct lifetime identities of the origin, recipient handler, client coordinator and client worker. The service socket task and generator worker also have distinct identities. Scheduling overlap does not reduce the sum of these retired user instructions.

When the host interval encloses the whole registered client's prefix, the client adds **12,430,566,157** instructions through publication. If the host interval starts with the qualified client blocked on its first private read, at most 3,487 earlier instructions must be deducted, even when the syscall instruction has already retired. The corresponding client contribution is at least **12,430,562,670**. For the admitted fixture with a nonzero model body, adding the 34,999 recipient-handler and origin instructions and the service floor gives at least **2,027,578,821,685 guest instructions**, before adding the measured host lower bound. The theorem also supports other opening cuts by subtracting the client instructions actually preceding that cut. Additional host work comes from the measured sweep. A positive model floor still requires the selected nonzero body and a qualified worker capture. These are conditional bounds on one physical exchange, and the archived host signature alone does not supply the client PC trace. [Physical concurrent proof](client_service_floor.rs)
