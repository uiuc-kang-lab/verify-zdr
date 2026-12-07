# Physical receive rows in the stopped application history

An observer can now stop or choose its next poll after a short socket receive. Each physical row carries the original addressed ticket, the current frame cut, the demand of that particular native call and its return. Positive returns carry their exact bytes. The executable adapter calls the existing addressed dispatcher and constructs the public payload from the returned value. A physical row carries zero private replies and leaves the application core, saved party state and recipient inboxes unchanged. [Executable producer](source.rs) · [Original demand and stream contract](../padded-original-demand/README.md)

The environment sees the full reached history. The host sees public rows and environment signals. The vote also receives the saved state and inboxes from the original actor replay. The observer chooses before the experiment consumes a tick. A finite-run theorem instantiates an observer that stops when the first byte of the latest positive short return equals a public marker. Its next choice on a different byte is another receive on the same original ticket. The stopped run leaves the remaining ticks unread. [Observer, projection and decisions](history.rs) · [Finite run](experiment.rs)

An original application action uses the historical timed transition. Physical receive and finish actions require the current application cursor to agree with the ticket and a source edge on that lane. A completed finish calls the historical completion handler and uses every private reply its core produced. Original read calls targeting a reserved lane are excluded for the lifetime of the roster, which prevents a second path from consuming the same ticket. Dropping physical rows recovers the old observer’s environment, host and vote pointwise. With an empty physical roster the lifted run also projects to the original joint run for the entire finite tape, including early stops. The quota and halt wrapper is available through `gated`. [Transitions and old-run theorem](experiment.rs) · [Original rich observer](../padded-mixed-wait-application/actors.rs)

The work trace retains the original live and replayed actor work and vote work. It adds the reported work of each reached environment and host decision, any final environment consultation, and one local accounting operation per physical row and per returned byte. Fuel exhaustion incurs no subsequent consultation. The time/query theorem uses the existing operation trace model. Establishing an implementation ceiling for copying, parsing, projection, policy evaluation and replay requires their execution costs. [Work theorem](history.rs) · [Original charge model](../padded-mixed-roster/work.rs)

The roster consists of previously issued, bound tickets. The caller establishes descriptor ownership, correspondence between each lane’s frame and its reached protocol phase, and the provenance of the ordered source edges. A refused, idle or incompatible witness produces no accepted run; any population result must account for its original mass. Deployment correspondence still requires a model of kernel returns and timing, registration across socket reuse, and a quantitative application bound for the richer observation type.

With the repository’s pinned Verus launcher and toolchain configured, run:

```sh
python3 -B proof/padded-raw-history/check.py
```

[Checker](check.py) · [Verification receipt](evidence.json)
