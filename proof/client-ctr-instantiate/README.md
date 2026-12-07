# Initial state of the ARM64 client's private CTR generator

The selected OpenSSL child starts with a 48-byte input from its parent, a null nonce argument, and the 29-byte built-in personalization string `OpenSSL NIST SP 800-90A DRBG\0`. The later pre-draw reseed uses 32 bytes. For arbitrary values of the 48 original bytes, the checked ARM64 code determines every input to the native AES-256 operations that produce the initial 32-byte key and 16-byte counter. The proof also covers any supplied 29-byte personalization.

## Initial seed and object setup

The real common constructor registers the instantiate, reseed and generate callbacks at child offsets 16, 32 and 40. The algorithm constructor attaches its 176-byte state at child offset 240 and enables the derivation function. After the default AES-256 cipher fetch, the original configuration code selects the three EVP contexts, obtains their key width from the CTR method, and passes the linked 32-byte ascending key to the derivation context. All eight combinations of already allocated and newly allocated context slots are checked through the handoff to the common parameter setter.

Under the default OpenSSL allocation hooks and a returning 16-byte-aligned ordinary malloc, native clearing sets every byte of the 288-byte child, 176-byte algorithm and 192-byte new EVP context. The EVP constructor then sets its four-byte IV-width cache to minus one. The checker covers the four residues modulo 64, both values of the customization bit, and both musl arms of the DCZID_EL0 test. It models the architectural zero of exactly one checked 64-byte aligned cache line on each original DC ZVA on the enabled arm. A live, writable malloc result distinct from the stack, loaded image and other live objects is a premise.

On an uninitialized attached child with the registered parent callbacks, the common routine combines its 256-bit strength and nonce allowance into a request for 384 bits with a minimum of 48 bytes. The selected parent's get-seed routine allocates 48 bytes and passes the same span to its own generate call at strength 256. That call receives the parent's address as eight bytes of additional input. Its returned bytes reach the child intact. Original cleanup clears and frees all 48 bytes on both modeled algorithm outcomes. A successful common return records ready state 1, request count 1, the returned timestamp, and the staged generation value including wrap and zero.

## Exact deterministic transformation

Write E(K, m) for the standard 16-byte AES-256 encryption. The original code first zeroes its raw K and V, installs the zero key, and encrypts the three consecutive big-endian counters 1, 2 and 3. Its derivation function uses the public key 00 through 1f. It constructs the following 96-byte string, with both integer fields counting bytes.

```
uint32be(77) || uint32be(48) || seed[48] || personalization[29] || 80 || zero[10]
```

For each lane j from zero through two it starts at E(fixed, uint32be(j) || zero[12]). For each of the six 16-byte chunks it XORs the chunk with that lane's previous output and encrypts under the fixed key. The last three lane outputs are A, B and C. Using A || B as the new temporary AES key, it encrypts C and encrypts that result a second and a third time, producing Y1, Y2 and Y3. The final initial state is

```
K = (E(0,1) xor Y1) || (E(0,2) xor Y2)
V =  E(0,3) xor Y3
```

The original routine supplies K to both final EVP key installations. At the first cold ECB and CTR rekeys, the selected EVP context's key-width cache is zero. Native execution proves that any nonpositive cached width on these initialized contexts queries the algorithm's 32-byte width and reaches the actual hardware installer with that length and the original key pointer. The frozen predecessor covers the cached 32-byte path, the AES-256 key schedule, original 16/48-byte ECB updates, and ready first generation. The new runner stops at the true return for a null seed and at every one of the fifteen individually failing EVP calls. These are immediate return and call-prefix results. A failed EVP update may write arbitrary bytes to its owned output and length before reporting failure. Some failed calls can leave an object partially updated. [Physical AES-256](../client-reseed-aes-physical/README.md) · [Ready generator](../client-drbg-ctr-stream/README.md) · [Subsequent reseed and scalar reader](../client-reseed-scalar-continuity/README.md)

## Replay and scope

The checker executes original instruction bytes with Triton and checks symbolic claims with Z3 and Bitwuzla. EVP calls at the algorithm boundary supply arbitrary intermediate blocks. The checked recurrence holds for every such intermediate response and specializes to AES under the predecessor's ready, fetched hardware-method and storage contracts. Four independent public inputs on each QEMU CPU compare all 144 returned bytes against a host AES reference, covering the initial K and V, a direct first 48-byte generate and its successor. The original production-linked signature fixture processes six archived certificate/COSE inputs per CPU. It follows the actual successful child from the three configuration calls to all 27 AES block encryptions, release of the original parent seed, and the same ECB schedule storage at its subsequent 32-byte reseed. These historical signature calls exercise the pre-draw reseed. The direct first-generate values come from the separate public-input fixture.

Full provider fetch and generic method construction, correct algorithm-context storage, parent strength-query and generation success, returning clock and lifetime of disjoint allocations remain premises. The parent's generated 48 bytes are symbolic. The request for 384 bits and the AES formula supply no entropy estimate or ideal-permutation probability. The selected client is shared by the original and framed service profiles. Operator authorization and runtime measurements remain external.

```sh
python3 -B proof/client-ctr-instantiate/check.py \
  --elf /path/to/client-points.elf --qemu /path/to/qemu-aarch64 \
  --clang /path/to/clang --lld /path/to/rust-lld \
  --check proof/client-ctr-instantiate/evidence.json
```

The checker uses the same pinned native proof tools and original ELF as its parents. A compatible Python cryptography binding supplies the independent public-input reference and is also hashed. Use `--work` to put the temporary original-segment runners on a RAM filesystem. The receipt contains input identities and public test data. Archived parent-generated randomness is never serialized into it.
