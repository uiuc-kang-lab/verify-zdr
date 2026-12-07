# The first private draws after a native AES-256 CTR reseed

A returning 32-byte parent seed does not by itself establish a fresh independent child key. The selected client derives a key and a chaining value using the same AES permutation. This proof gives the exact conditional probability that the installed child key belongs to a reserved set. It carries that probability into the source-level scalar, waiting and exhaustion events of the following private draws.

## Measured execution

The measured ARM64 client has SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. Both service profiles select this client. The symbolic execution starts at the successful AES-256 `drbg_ctr_reseed` with derivation enabled, a 32-byte parent result and no external input. Its nonoverlapping live objects, owned stack, working ECB, CTR and derivation contexts are preconditions. The proof follows the caller and its internal helpers to the original return, abstracts the returning EVP cipher/update and key-install contracts, and checks the stored key and counter. In particular, the old ECB context must implement its stored key, the derivation context must keep its effective key, and unaffected live state must survive the EVP operations. Parent readiness, cleanup and the subsequent handoff are covered by the parent article. [Native reseed and handoff](../client-ctr-reseed-transition/README.md)

Write `A0,A1,A2` for the old key's consecutive encryptions of V+1, V+2 and V+3 modulo 2^128. Under its effective derivation key, the client encrypts three initial lane indices and then runs three further chaining rounds on the original parent bytes, byte lengths 32 and 48, and the 0x80 padding. The final three compression outputs supply a key L and a block X. The executable asks for Y=P_L(X), Z=P_L(Y), W=P_L(Z). It installs K′=(A0 xor Y)||(A1 xor Z) in both contexts and stores V′=A2 xor W. The four three-block calls, three one-block calls, two final key installations and following 48-byte child generation were observed for all six public archived verifier inputs on each of `cortex-a53` and `max`. The receipt stores input identities and branch metadata. Arbitrary byte arguments and cipher results are treated symbolically in the machine proof.

## Conditioning on the actual prior queries

The finite ideal-cipher experiment has an independent uniform permutation per AES key. Fix the coins/side information independent of unseen cells and the realized finite causal forward-encryption query transcript through the three old encryptions and twelve derivation-compression encryptions. Include earlier parent seed generation, initialization, other key queries and any additional observations in this conditioning whenever relevant. The input seed, L, X, masks and reserved labels can depend on this transcript. The conclusion needs a complete transcript and a causal choice of these parameters. Future replies and hidden permutation data cannot guide the choice. A prior query under L is explicitly allowed. The measured route lists the physical queries in order, including aliases among the old key, derivation key and L. The proof reconstructs exactly the queried cells under L and shows that every compatible completion preserves the same adaptive prefix when the other tables and causal program are held fixed.

Let B=2^128, h be the number of distinct previously queried inputs at L, D=B−h and N=D(D−1). The theorem uses D≥3. For D<3 the unconditional unit upper bound on event distance still applies. Enumerate two uniform tickets from decks of D and D−1 unused outputs, consuming a ticket only on a new input. Repeated inputs use their previous answer. A third uniform ticket from D−2 supplies W when needed. The checker pads the physical chain with unused domain inputs once all three answers are known. It maps every full compatible permutation bijectively to three tickets and a residual permutation on exactly D−3 slots, and proves that padding preserves all physical answers. Conditioning on any independent third ticket and averaging over permitted residual completions preserves the two-ticket bound.

For each reserved 256-bit label, undo the two old-key XOR masks and take the preimage of the resulting ordered pair under (Y,Z). The preimage is empty, all N pairs, one row of D−1 pairs, or one pair. The exact count C sums the disjoint interval widths over the distinct reserved labels. The conditional probability of a reserved K′ is **c=C/N**. This remains valid even when an earlier query determined both Y and Z. The following bounds use F distinct reserved labels, including L and every other previously touched label.

- With a new X and no reserved label reached by a self-loop or a previously recorded second input, C≤F.
- With a previously unused L, C≤F+(D−2)I, where I is one exactly when the self-loop key (A0 xor X)||(A1 xor X) is reserved.
- With X and P_L(X) already queried, the resulting key is fixed and c can equal one.

For example, with an untouched L, exactly three reserved labels and the 100-draw horizon, exact rational arithmetic gives source-event error below 2^−254 when the self-loop label is absent and below 2^−127 when it is present. These examples impose specific prior-history conditions.

A public eight-block exhaustive check compares the mathematical weights to every full compatible permutation for six prior-table configurations. It tests all 64 result labels and includes the certain-collision case.

## Transfer to the returning scalar consumer

Take a fixed returning horizon 1≤n≤100 with no further reseeds, extra cipher queries or external inputs, satisfying the parent's native gate and state/frame premises. Put O=2^96−2^32−1, T=B(B−1)(B−2), H=(B−3)(B−4). For each supported scalar-rank interval, waiting event or exhaustion event, the two-sided difference from the distinct-triple reference probability is at most

```
c + (1−c) (O/T) [n(F+1) + n(n−1)/2] / H .
```

The keyed source interpreter starts at the native K′ and V′. It keeps the same physical expansion table on subsequent reuse, including collisions during the following draws. The proof uses the preceding first-return result on each fresh row and the unit bound on each colliding row. A deployment-level numerical estimate additionally needs the distribution of its complete pre-expansion histories or a uniform bound on C for those histories, control of other observations/queries, and a justified replacement of real AES and the operating environment. The proof assumes neither independent parent entropy nor a particular production entropy distribution. It gives no operator release, wall-clock termination or unconditional uniform scalar law. [First-return source law](../client-ctr-first-return-law/README.md)

## Replay

Use the pinned Capstone, Triton, QEMU, Clang, LLD and Verus toolchain from the native reseed article, with the matching Rust compiler on PATH. From the repository root run

```sh
python3 -B proof/client-ctr-post-reseed-law/check.py \
  --elf "$CLIENT_ELF" --verus "$VERUS" --qemu "$QEMU" --clang "$CLANG" --lld "$LLD" \
  --check proof/client-ctr-post-reseed-law/evidence.json
```

The checker pins both parent receipts, repeats both CPUs, verifies the fifteen staged modules in one strict crate, and requires specific failures for changed instruction bytes and false mathematical conclusions. The executable pins the complete ancestor law and stages its exact source prefix through the power function, including all ancestor definitions and proof bodies referenced by the distinct-triple measures. It appends only the closing Verus delimiter. The 2,910-byte prefix ends after `power`. The original parent covers the separate full-alphabet retained-interval, waiting-tail and first-exhaustion calculations, `potential_step`, `potential_lower`, `exhaustion_bound` and the full-alphabet partition. None is referenced by the distinct-triple measure. The other fourteen modules are staged in full. The receipt identifies every staged module by digest. The residue of the ideal-cipher reduction is the real AES replacement and the charged prior-key mass, in addition to the native helper, lifetime and suffix conditions above.
