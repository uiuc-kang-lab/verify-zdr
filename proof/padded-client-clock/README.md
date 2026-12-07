# Clock sampling and attestation freshness in the measured padded client

The retained ARM64 client requests Linux realtime. Given a successful provider that returns a normalized, nonnegative Unix time, the caller saves the exact whole second in X27. A normalized pre-epoch date takes the rejection branch. The replay starts at the measured caller's authority setup and follows the actual instructions through the C library and Rust time conversion. It covers a direct syscall, a successful runtime dispatch, and the fallback routes through clock_gettime and gettimeofday. The libc fallback ignores the status of gettimeofday, so interpreting its output as a sample requires that call to succeed. The libc-error and invalid-fraction checks stop at entry to the respective Rust error handlers. [Clock transfer](clock.py)

On ordinary parser returns, the caller rejects a missing envelope, missing claims, a zero timestamp, or seconds too large to convert to unsigned 64-bit milliseconds. For the remaining inputs let `n` be 1,000 times the sampled second and `t` the claims timestamp in milliseconds. The exact time window is `n − 300,000 ≤ t ≤ n + 30,000`, including both endpoints. The independent specification widens the additions before comparing. On this edge X6 carries the original second into the certificate routine. Every instruction reachable in its initial root-comparison loop preserves X6 until exit or the checked save block. This connects the clock operand to the inclusive date checks for the first CA, each reached intermediate and the leaf. [Measured caller and root comparison](freshness.py) · [Certificate date checks](../padded-client-certificate-time/README.md)

The proof assumes ordinary ABI returns, live disjoint storage, the parser result layouts, and the documented kernel and runtime clock interfaces. It establishes how the client uses a sample. Clock accuracy, parser correspondence with the signed wire bytes, and the joint distribution of samples and V2 operations remain deployment obligations.

The checker uses the ARM64 ELF restored by the successor recipe, Python 3.13, Capstone 5.0.7 and the Linux x86-64 triton-library 1.0.0rc4 wheel. Z3 and Bitwuzla discharge the symbolic assertions. Four instruction substitutions exercise the clock ID, retained register, inclusive future threshold and certificate time operand. Run from the repository root. [Verification receipt](evidence.json)

```sh
python3 -B proof/padded-client-clock/check.py "$PADDED_CLIENT" > /tmp/padded-clock.json
cmp /tmp/padded-clock.json proof/padded-client-clock/evidence.json
```
