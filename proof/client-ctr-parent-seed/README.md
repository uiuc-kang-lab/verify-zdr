# Where the selected client's initial 48-byte seed comes from

The private child's first seed is the 48-byte output of a different, ready AES-256 CTR generator. In all twelve historical signature calls, the parent receives its own address as eight bytes of additional input and completes generation without an intervening reseed. On that path the original code uses 21 AES block encryptions. The 48 bytes entering the child comprise three distinct 16-byte blocks. This conclusion holds for arbitrary previous parent keys and counters satisfying the ready-context contracts. [Native parent generation](parent_draw.py) · [Child instantiation](../client-ctr-instantiate/README.md) · [Physical AES and counter handling](../client-drbg-ctr-stream/README.md)

## Original generator and derivation

Let E(K,m) encrypt one 16-byte AES-256 block. Counter additions use big-endian arithmetic modulo 2^128. The parent initially holds a 32-byte key K and a 16-byte counter V. Its derivation function (DF) uses the fixed public AES key with bytes 00 through 1f. For its eight-byte additional input it processes two 16-byte chunks.

```
uint32be(8) || uint32be(48) || uint64le(parent address)
80 || zero[15]
```

For each lane j in 0, 1 and 2, begin with E(fixed, uint32be(j) || zero[12]). For each chunk encrypt the XOR of the lane's previous result and that chunk under the fixed key. Concatenate the first two terminal lanes to get a 32-byte temporary key. Under it encrypt the third lane, then encrypt that answer twice more. In time order these three answers are the 48 DF bytes D. The original algorithm computes

```
(Kwork, Vwork) = (E(K,V+1) || E(K,V+2) || E(K,V+3)) xor D
child seed     = E(Kwork,Vwork+1) || E(Kwork,Vwork+2) || E(Kwork,Vwork+3)
(Knext, Vnext) = (E(Kwork,Vwork+4) || E(Kwork,Vwork+5) || E(Kwork,Vwork+6)) xor D
```

The last native update receives a null pointer with length one. This sentinel causes it to reuse all 48 stored DF bytes. The output has already gone to the child's provisional allocation. A successful parent return requires both successor key installations. The checker starts at the original `drbg_ctr_generate` entry and reaches its actual return. It checks arbitrary prior raw K/V, the real parent pointer bytes, all 128-bit wrap cases, the four low-word stream layouts and each failed returning EVP call on the two-segment route. A failed update may write partial data before the parent rejects it. [Original instruction checks](parent_draw.py)

The selected `ossl_drbg_get_seed` requests 48 bytes from the secure allocator and calls the common parent generator at strength 256. The eight additional bytes are taken from its own stack, where it wrote the parent pointer. The result slot receives the new allocation only after algorithm success. On the modeled allocation, lock, reseed and generation failures the result slot retains its old value. An allocated provisional seed is wiped in full before ordinary free, including on a failed generation with arbitrary partially written bytes. If a ready parent’s upstream epoch changed, the common path instead passes the same eight bytes into the due reseed. A returning successful reseed clears the additional-input pointer and length before generation, selecting the existing empty-input article. The contents of that intervening reseed depend on upstream state. [Parent get-seed through publication](issuance.py) · [Earlier empty-input generator](../client-ctr-block-state/README.md)

## What the block restriction establishes

Every such returned seed was produced by one fixed physical CTR round-key table applied to three distinct counter blocks. The frozen symbolic inverse of the original AES function establishes that these outputs are pairwise distinct. This argument needs neither a uniform AES key nor independence between calls. With B = 2^128, at most B(B−1)(B−2) of the B³ full three-block byte strings can occur under this contract. Distinct strings may have any relative weights. [Physical inverse](../client-reseed-scalar-continuity/README.md)

The strict theorem permits any finite mixture of qualified calls, with arbitrary nonnegative weights, old keys and counters. Among issued child inputs with positive total weight, the event “at least two blocks repeat” has probability zero. On independent uniform 48-byte inputs the event has probability (3B−2)/B². This is a lower bound on the statistical distance of the internal seed from uniform over all 384 bits. Applying the child’s deterministic derivation can change the distance. No external observer of its seed, publicly distinguishing test, estimate of production entropy, or distribution over distinct triples follows. [Weighted theorem](population.rs)

## Checks and assumptions

The checker re-executes the selected client’s original instructions with Triton and discharges the symbolic claims with Z3 and Bitwuzla. Separate live objects, ordinary returning allocation/free and locks, the selected ready AES/DF contexts and correctly returned process ID, clock and upstream epoch are premises. The principal symbolic issuance route covers the no-reseed guard with matching process ID and epoch, count below its positive limit and clock within the enabled interval. The alternative reseed examples use an epoch change. The original guard article covers additional ways of reaching that decision. Successful handling of that reseed remains a conditional operation. Parent bootstrapping, operating-system seed acquisition, runtime availability and operator authorization remain open. Both application profiles share the measured client. [Reseed guard](../client-ctr-reseed-transition/README.md)

For each of four public counter-boundary states on each CPU, an original-segment runner executes the parent get-seed provider and the original child initializer using the returned buffer. An independent AES implementation calculates all 144 compared bytes comprising the parent output, parent successor and initial child state. These deterministic fixtures use a public fixed address and known parent states to cover the rare wrap branches. Separately, six actual archived signature inputs per CPU follow the original child through its real returning parent, the physical CTR schedule, both final key installations and its consumption of that allocation. The receipt retains public fixtures and control outcomes. Per-run intermediate production-path AES values are omitted. [Public fixture](public_parent.py) · [Historical dataflow](archived_parent.py)

```sh
python3 -B proof/client-ctr-parent-seed/check.py --elf "$CLIENT_ELF" \
  --qemu "$QEMU_AARCH64" --clang "$CLANG" --lld "$LLD" --verus "$VERUS" \
  --check proof/client-ctr-parent-seed/evidence.json
```

Use the toolchain pinned by the parent proofs, and optionally `--work` for scratch storage. The strict stage includes the full original predecessor Verus modules and the input/source identities in the receipt.
