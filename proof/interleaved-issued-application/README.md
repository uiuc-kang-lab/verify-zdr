# Interleaved issued applications

For a fixed bank of established connections, one adaptive host can checkpoint a request on A, checkpoint B, finish B, and then stop or finish A. The finite theorem bounds the difference in acceptance of a joint test by the supplied ticket mass that reaches a first uncovered activation. The host chooses an address and an operation from the public history and an explicit environment signal. The environment can use its earlier private deliveries when deciding whether to stop the whole experiment or what signal to send. [Joint environment](../ideal-attestation/joint_environment.rs) · [Model comparison](../issued-model-handler/README.md)

## The retained connection

An executable entry owns the actual header, honest peer, submitted packet, service, and output channel. Its first addressed activation calls `issued_experiment::checkpoint` and retains the returned `Dated` on that same entry. Its second calls `issued_experiment::resume`. A success witness contains that call’s original audited publication, returned private record, peer, and final client output. The caller cannot supply a replacement peer or packet on resume. A stop consumes the entry. An out-of-range slot, stale generation, wrong phase, or repeated completion leaves it unchanged. Siblings retain their complete previous values. The initial registrations and generations are fixed for one experiment. [Executable bank](endpoint.rs) · [Single-session participant](../causal-issued-application/README.md)

`recorded_turn` proves that projecting the updated executable bank agrees with the specification's board transition at the selected address. On a failure the observer must supply the actual residual public and private effects of that call. On a qualified completion the theorem derives the addressed record from the actual worker publication and the original private client. An injective directory associates the logical (slot, incarnation) with the physical owner retained in those objects. It also proves the record identifies a unique registered address. [Board transition](dispatch.rs) · [Address and pipe proofs](physical.rs)

## Observation and loss

Each public round retains the selected address and the two directed byte increments. The address is the host's already selected control. A quiet activation adds zero bytes. A second round starts at its retained cut, so it never publishes those header bytes twice. A private delivery contains the recipient address and the complete authenticated record. The protection premise for a completion is exactly the reached `issued_worlds::Run` on each arm, the earlier retained cut, and `issued_model::same_model_case`. The last condition checks actual clear requests, relevant traffic keys, model weights/shape, output capacity, and the reached status. The existing model theorem supplies equality of the selected records. [Original model theorem](../issued-model-handler/model.rs)

`history::interleaved_model` runs the same host, environment and test on the two projections of each weighted ticket. The two protected states and per-round evidence can be correlated. No future suffix, private tape or opposite-arm state is given to the host. Matching covered rounds extend the same public and private history. An environment stop or exhausted tape ends the induction before any later evidence is consulted. A checkpoint miss, partial failure, wrong selected outcome or unqualified response on a reached call is charged once for the ticket. Downstream differences have no additional charge. For total positive mass W and lost mass U the bound is U/W. At zero total mass the count inequalities remain defined. [Adaptive history and population proof](history.rs)

The experiment gives a conditional joint law. To apply the numerator to separately obtained real and ideal laws, each projection must have the respective genuine marginal, including the same distribution of environment, host, test, retained endpoints and future feedback. It is insufficient to fit the sessions one at a time. As a two-ticket check, the pairs (0,0),(1,1) and (0,1),(1,0) each give both owners a uniform bit, while testing equality of the two delivered bits accepts 2/2 versus 0/2. [Independent count](check.py)

## Byte and execution scope

The FIFO lemma admits different groupings of actual `Relay::send` and `Relay::receive` transfers in each arm, including intervening sibling transfers. It proves the owner-specific directional write increments agree when each arm’s own selected application output is realized by its corresponding batches. Existing backlog is retained. This comparison covers the per-activation endpoint projection. It supplies no equality of raw syscall demands, grouping, delivery times, or interruptions inside the synchronous resume. Registration attribution, the earlier header deadline, protected sender and issuer access, model status coupling, native socket realization and the deployment law remain premises. The bank accepts already established private requests and supports one exchange per entry. [Multiplexed FIFO](../multiplexed-session-relay/README.md)

Two ordinary non-Nitro Snow sessions share one addressed journal in the executable fixture. B finishes with A’s two header bytes still pending. Its private result drives an explicitly signalled choice to stop or finish A. The fixture checks FIFO bytes in both directions, counted receipt bytes, handler invocations and unchanged sibling output after stale, duplicate and out-of-range calls. A third schedule lets B complete and then records A’s transmitted digest followed by a failed flush with no private result. It repeats all three schedules. [Fixture](vectors.rs)

## Replay

Set up the repository's pinned Rust and Verus environment and the offline Cargo registry used by the parent article. Run the following in the repository.

```sh
python -B proof/interleaved-issued-application/check.py --verus "$ZDR_VERUS"
```

The default command rebuilds and verifies the original model, producer and boundary stages, checks their source trees against the frozen model receipt, then verifies the whole new crate, runs ordinary Snow and rejects semantic mutations. `--verified-imports DIRECTORY` accepts only the byte-pinned exports from that model qualification. `--work EMPTY_DIRECTORY` retains the stage, executable and intermediate products.
