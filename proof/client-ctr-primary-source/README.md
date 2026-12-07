# Which bytes initialize the primary CTR generator?

On the direct Linux path, the stock ARM64 client asks for 48 bytes with `getrandom` syscall 278 and flags zero. OpenSSL XORs the little-endian address of its **primary CTR context** into bytes 0 through 7. Bytes 8 through 47 are unchanged. The original primary initializer receives that same allocation, no separate nonce and the 29-byte personalization `OpenSSL NIST SP 800-90A DRBG\0`. Each of twelve historical certificate or report signature verifications followed this path. Both service profiles use this client. [Native bootstrap](bootstrap.py) · [Historical caller identification](archived_boot.py)

## From the source provider to the first child seed

The selected root seed provider requires an absent parent, allocates a 16-byte object and sets its state to ready. Its strength query returns the hard-coded value **1,024**. The primary’s requested strength is **256**. With no separate nonce method, the primary requests **384 bits** of combined input, with a minimum size of 48 bytes. The fresh pool credits **eight bits per returned byte**. These numbers are provider metadata, requests and bookkeeping. Establishing entropy for the returned bytes requires evidence from the kernel and its inputs. [Checked original instructions](bootstrap.py)

The checker executes the original parameter lookup, comparison against the configured strength, seed acquisition, pool sizing, syscall wrapper, mixing loop and seed publication. At the algorithm entry it proves the byte equation above for every 48-byte OS return and every admitted context address. It binds that entry and its argument widths to the frozen initializer proof for arbitrary 48-byte input and the same personalization. That initializer overwrites the old key/counter, runs the 77-byte input through the AES-256 derivation function, and installs the initial key and counter. A successful common return records generation count one and the returned time. On an incoming epoch of one it records epoch two. Descriptor or buffer allocation failure and algorithm refusal return an error. An allocated seed consumed by the algorithm is cleared before free, including on algorithm refusal. [Initial key schedule](../client-ctr-instantiate/README.md) · [Receipt](evidence.json)

Six historical signature inputs ran separately on each of two QEMU CPUs. All twelve had one exact 48-byte kernel return, the eight consecutive XOR stores on its allocation, the primary algorithm and the first parent generation that filled the distinct child’s seed. The recorded relations compare context and buffer identities inside each run. The receipt records public input digests and counts. It contains no generated seed bytes or addresses. The existing parent theorem then gives three pairwise distinct 16-byte blocks for the issued child seed on the ready, no-intervening-reseed path. [Parent stream and child support](../client-ctr-parent-seed/README.md)

## Partial reads, retries and stopping

An original-instruction transfer covers an arbitrary accepted prefix of 0–47 bytes. A valid positive kernel result appends its reported prefix at the first unwritten byte, credits its exact length times eight and resets the retry budget to three. A zero return or `EINTR` consumes one attempt. A third consecutive such reply, or another Linux error, transfers control to the separate fallback with the existing pool prefix. A full buffer returns 384 credited bits. The Linux syscall contract supplies the reported bytes and preserves earlier bytes. [Direct loop](collection.py)

For any finite prefix of admissible direct-mode replies, the accepted buffer is the concatenation of its positive replies in order. At most **144 returning syscalls** can occur in this mode before filling or entering fallback. With b bytes already received and r attempts left, the checked integer potential is 3(48 − b) + r − 3 while active. Every returning transition decreases it. A blocked call, device fallback, elapsed time and kernel scheduling require separate treatment. The earlier Linux RNG proof concerns the Rust Snow challenge and Noise scalar. This proof follows OpenSSL’s seed pool used for signature blinding. [Prefix proof](law.rs) · [Noise randomness path](../client-entropy/README.md)

## What a deployment must supply

At any fixed primary address the eight-byte XOR is a bijection on 48-byte strings. For every finite weighted population of qualifying returns and every 48-byte value y, the weight of mixed seeds equal to y at that address equals the weight of raw OS returns equal to y XOR the address mask at that address. This identity holds even if the address, raw bytes, earlier history or success are correlated. It supplies an exact change of variables for a separately justified conditional law. The raw source can have arbitrary bias, and further deterministic AES derivation can change that law. The child seed’s three-block support restriction continues to apply. [Finite mass identity](law.rs) · [Seed-support bound](../client-ctr-parent-seed/README.md)

The native cuts require the selected cipher/DF configuration, original callback tables, a fresh zeroed pool descriptor, ordinary live disjoint storage, faithful Linux syscall prefix writes, and the selected static image’s zero weak `getentropy` slot. Source-provider and primary-clock calls must return as specified. Relating the direct route to a particular release needs the actual provider selection and lifecycle, any intervening reseed, sharing, stopping or fallback. Operating-system entropy, AES security, authenticated release approval and live availability remain open.

## Replay

Use the toolchain and selected ARM64 client from the parent article. The two native solvers execute the original instruction cuts. Verus checks the weighted law and prefix bound with cheating disabled. Nine native mutations and two mathematical mutations must fail the stated checks.

```sh
python3 -B proof/client-ctr-primary-source/check.py --elf "$NITRO_CLIENT" \
  --qemu "$QEMU_AARCH64" --clang "$CLANG" --lld "$LLD" --verus "$VERUS" \
  --check proof/client-ctr-primary-source/evidence.json
```
