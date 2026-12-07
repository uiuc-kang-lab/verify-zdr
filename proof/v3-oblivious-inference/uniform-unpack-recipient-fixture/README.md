# Uniform-unpack non-debug Nitro pair

Each archive contains one complete launch, including raw syscall traces, signed offer, challenge, response receipt and addressed read-return brackets. The two launches used the same policy, client, EIF and 210-second readiness cutoff. Both returned readiness 1, then the bytes `2 +` and EOF.

At 399.5 ms after each launch's observed receipt, the genuine reader had returned all three bytes and the cover reader had returned zero. At 400.5 ms the genuine reader still had three, while the cover reader's first read bracket permitted zero or one byte. The byte counts necessarily differed from 399,249,937 ns through the instant before 400,565,048 ns. This interval describes the two recorded executions. One observation per role cannot establish the distribution of a fresh launch. [Paired replay](pair.json)

Rebuild the client with `build.sh "$build" --uniform-unpack-recipient`, unpack both role archives into one directory, and supply its role directories to `canonical_candidate_replay.py`. Select `--candidate-profile uniform-unpack-recipient-v1 --fixture-case boundary64 --require-private-notification --reference-binary "$bin/v3-verified-recipient"`. The enrollment records the exact service, EIF, PCRs and supervisor executable pins. [Enrollment](../uniform-unpack-recipient-image.json)
