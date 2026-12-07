# Distribution of the P-384 coordinate-blinding scalar

For the selected ARM64 client, **every nonzero P-384 field element has exactly the same chance of being retained by any fixed finite draw horizon**, provided each still-live request returns a complete, conditionally uniform 48-byte import. The verifier can also stop with an unscaled point. The conditional probability claim refers to the retained scalar before subsequent field operations or signature decisions. [Finite law](law.rs) · [Original retry machine](../client-p384-native-blinding/history.rs)

Let `D = 2^384`, let `p` be the P-384 field prime and let `m = D − p`. There is exactly one 48-byte encoding of each integer in `[0,D)`. A comparison-eligible draw retains one of `1,…,p−1`, restarts a fresh range call on zero, or increments the current range counter for one of the `m` over-range words. After 99 consecutive over-range comparisons, **the 100th import exhausts the range before comparison, whatever its value**. The byte encoding, counter, original source transition and first return are joined in the same strict Verus crate. [Native byte and counter proof](../client-p384-native-blinding/README.md) · [Evidence](evidence.json)

| Event under complete, conditionally uniform replies | Probability or bound |
| --- | --- |
| Retain a particular scalar, conditional on retention by draw `n` | `1/(p−1)` whenever retention has positive probability |
| Still waiting after `n` draws | At most `((m+1)/D)^n`, strictly below `2^(−255n)` for `n>0` |
| First possible exhaustion, at draw 100 | Exactly `(m/D)^99`; exhaustion at an earlier draw has probability zero |
| Exhaust by any given finite horizon, including all zero-triggered restarts | At most `((m+1)/D)^99 < 2^(−25343)` |

The proof counts the actual source transition over every possible next word with integer arithmetic. A stopped branch retains the full multiplicity of its unconsumed suffix. Waiting, exhaustion and all retained values partition the full mass `D^n`. The bound for arbitrary restarts follows by induction from the 100 counter states. The exact integer comparisons for the two bit exponents are checked in the replay. Individual paths of arbitrarily many zeros remain possible, so these probability bounds do not impose a deterministic limit on draws. [Counting and induction](law.rs) · [Numerical checks](check.py)

## Weaker input laws

Two separate theorems work on any finite weighted population of original histories. For two specified valid scalars, equal incoming mass for their exact byte strings at each comparison-eligible ordinal suffices for equal retained mass. Replies at other ordinals and the other byte strings may be correlated or biased. For the waiting bound alone, suppose the incoming mass of zero or over-range imports from still-live calls is at most a fraction `a/b` of their live mass at every ordinal. Then the fraction still waiting after `n` returned calls is at most `(a/b)^n`. The proofs allow failed provider replies and terminal outcomes. A positive-weight history must supply the specified horizon of returned events, with ignored padding allowed only after a terminal return. These are bounds on returned calls. A provider can block before a new event occurs. [Conditional source-history proof](conditional.rs)

## Which implementation supplies the bytes

On the ordinary private route, `EVP_RAND_generate` builds the original `max_request` parameter and invokes the selected CTR method. For a reported maximum of at least 48 it takes one block. Z3 and Bitwuzla check the live method pointers against the linked CTR registration, the built-in lock and unlock, the exact 48-byte output buffer, the zero strength and prediction-resistance arguments, and the empty additional input. A nonzero generator reply normalizes to one and passes all 48 original output bytes through unchanged. Zero generator status, zero maximum and failed parameter lookup return zero through the linked error path. The generator's internal seeding, refresh, encryption, output contract and termination remain provider interfaces. The one-block proof assumes the specified live method layout and memory framing. Smaller positive reported maxima can use a different EVP chunking route. [Native provider replay](provider.py)

All six archived signature invocations on each of QEMU Cortex-A53 and Max reached those four CTR method slots, advertised a maximum request of 65,536 bytes, and forwarded their original private output buffer in one 48-byte generation. The observer links the generator to the output call’s own continuation. Internal parent-seed requests use a different continuation. These observations identify the reached route. They give no estimate of entropy. Post-draw point preservation still uses the established field and storage conditions. [Archived observations](archive.py) · [Reached workspace](../client-p384-blinding-reserve/README.md)

## Replay

Supply the pinned trusted client and toolchain. The optional `--source` identifies a full source checkout when the article is in a sparse worktree.

```sh
python -B proof/client-p384-retained-draw/check.py --check \
    --elf "$TRUSTED_CLIENT" --verus "$VERUS" --z3 "$Z3" --clang "$CLANG" \
    --lld "$LLD" --qemu "$QEMU_AARCH64" --work "$PROOF_SCRATCH"
```

The positive run checks both complete articles and the original retry source together. Each Verus mutation checks the changed statement and its original dependencies up to that statement.
