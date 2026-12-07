# Causal host rounds from the original raw packet driver

The guide takes the original packet state and remaining packet fuel. It reads the actual raw driver choice, including the forwarded signal, and advances only by that driver's commands. The first appended row supplies the reply from its original signal, typed public event and addressed private deliveries. Every prior step in the segment preserves the original history and the selected decision. The proof preserves the precise packet cursor and fuel across internal mark or send steps, including a stop before any visible row. If a selected round produces no qualified append, the guide leaves its reply unavailable. [Guide and first-append proof](causal.rs) · [Original raw driver](../padded-raw-ordinary/ordinary.rs)

For a scheduled session, a public round must match the original selected addressed action and produce that single original history append. The composed transcript then equals the projection of the original packet history at its stopped cursor. The guide satisfies the original packet segment theorem and retains its original terminal test at the same stop or fuel boundary. It is a proof certificate over the packet model, with the host receiving only the projected public row and the environment retaining its addressed deliveries. [Transcript and packet-segment refinement](causal.rs) · [Original segment theorem](../padded-packet-roster-bridge/packet_chunks.rs)

The environment's authorized signal must reach the host before that host chooses its action. The proof checks that the action's signal and choice match the actual raw observer with a coherent held state. A separate generic theorem provides the environment-first signal cut. Instantiating it with the raw and native callbacks and conditional tables remains necessary. The scheduled theorem also requires the actual terminal test and budget to agree with the packet boundary. An external-only action such as a new trusted notice or a wait with no original history row needs its own typed comparison. Deployment must establish attribution, timely observation and the conditional laws for the native actions. [Environment-first signal cut](../padded-environment-signal-cut/README.md) · [V2 authorized observation rules](../../assurance/security-experiment-v2.md#common-adaptive-host-strategy)

Replay with the pinned proof environment and the original roster fixture dependencies.

~~~sh
python3.11 -B proof/padded-causal-packet-guide/check.py
~~~

The replay checks the original raw proof graph and the causal guide together and tests omitted decision, signal and private-reply checks. [Checker](check.py) · [Strict receipt](evidence.json)
