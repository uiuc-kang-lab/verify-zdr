# Evaluating a sequential application's packet bound

The application has separate limits for scheduler epochs, client attempts, setup attempts and suffix rounds. The calculator records all four. It exposes the full-program command and submission ceilings separately from the seven traffic counts used in the signed probability expression and its runtime aliases. The [application proof](../ideal-attestation/sequential_query_budget.md) checks these ceilings on the original sequential execution, including stopped and silent calls.

For 80 epoch slots, 30 client attempts, one setup and two suffix rounds, the checked budget permits at most nine scheduler commands, five packet submissions in total, and two traffic submissions. Each of the seven signed traffic coordinates is at most two. The positive replication parameters remain 80, 1 and 30 in the signed field order. A zero suffix still allows setup. A zero setup horizon closes the handoff before any call.

Generate the probability input and run the evaluator after supplying justified estimates for the five open primitive families. It prepopulates the two exponent terms for independent uniform clamped sampling and the denominator for the full 32-byte hash carrier. The chosen release must support those assumptions. Probability estimates must cover every listed primitive call under both vote orientations and all of the driver's runtime and input sizes.

```sh
python3 proof/noise-packets/sequential_packet_calculator.py template --kind risk \
    --epochs 80 --attempts 30 --setup-limit 1 --suffix-rounds 2 > /tmp/sequence-risk.json
python3 proof/noise-packets/sequential_packet_calculator.py evaluate /tmp/sequence-risk.json --weight 8192
```

For timing, generate a separate input with the same four parameters and `--kind runtime`. Supply intervals for the full driver time and the game-indexed operations. Evaluate that document without `--weight`. The runtime calculation covers all 35 aliases, including negative coefficients and alternative computations. The two inputs share the same signed query counts and whole-program caps. [Operation costs](packet_runtime_envelope.md) · [Calculator checker](check_sequential_packet_calculator.py) · [Receipt](sequential_packet_calculator_evidence.json)

The evaluator regenerates the domain before calculating. A modified horizon, detached setup charge, changed signed-field cap or missing time alias invalidates that input. Fixtures with invented costs and probabilities exercise the arithmetic, including a horizon near the 64-bit limit. To replay them, run `python3 proof/noise-packets/check_sequential_packet_calculator.py` from the repository root.
