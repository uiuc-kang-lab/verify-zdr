# Genuine client request caller

The enrolled direct-frame client executes **4,694 user instructions** in the body of `nitro_framed_client::genuine_request` on ordinary completion. This counts the function entry through its successful return, including all 16 call instructions. Each callee's entry through its own return belongs to a separate window. The client SHA-256 is `f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be`. [Native replay](check_genuine_request_count.py)

The proof follows the linked x86 instructions with arbitrary private input bytes, arbitrary preparation outputs, independent admission and readiness values, and arbitrary response bytes. It checks control targets and computed addresses. The arguments to preparation contain the original 65 bytes. Admission reaches the mask and checkpoint. The checkpoint's complete returned response and readiness reach the writer for the original pipe descriptor. The result assumes successful pipe creation, descriptor duplication, record acquisition, release wait, checkpoint and frame write, and returning cleanup calls. Short reads, retries and blocking inside a returning callee contribute to that callee's own work. Error and interrupted invocations that exit on another caller path require their own counts.

The signed service offers for the admitted and refused v2 fixtures both approve a 16-byte response limit. In the enrolled worker, an arbitrary captured 32-bit limit `r` determines the wire slice length `r + 34` and the initialized plaintext allocation `r + 10`. The linked receiver rejects a wire length unequal to the authenticated session limit plus 34. Successful delivery therefore requires a 50-byte wire slice and fixes both capacity and initialized length of the plaintext allocation at **26 bytes**. The logical length returned by decryption occupies a separate field. [Signed offer replay](check_recipient_pair.py) · [Receiver contract](../padded-client-read/client_read.rs)

The native replay follows the original allocation's capacity, pointer and initialized length through the response constructor, qualifier, checkpoint slot publication, joined take and scoped return to the caller. It preserves arbitrary authenticated bytes and tracks logical length and status separately. This path uses successful disjoint allocations, valid Rust session and mutable-slice contracts, ordinary libc copying, successful thread runtime operations and an uncontended, unpoisoned slot. The signed fixtures authenticate the negotiated limit. They provide no observations of lock contention or allocation success inside the guest. Seven executable mutations invert the authenticated width guard, change the allocated extent, substitute logical length for initialized length in the worker or qualifier, or misroute the fields at publication, take or scoped return. All must fail. [Native backing replay](check_genuine_response_backing.py)

The worker's qualifier and its three nested callees execute **103 instructions** on this path. Their ordered PC digest is `1ba15c47e95da92721ff6e6293b421fa826d70466f26a6554b59e567e5e166e5`. The replay follows every instruction with symbolic admission, status, logical length and plaintext. The qualifier writes only its own stack. This is a worker-thread interval separate from the 4,982-instruction caller and private-buffer schedule below.

The caller replay checks both preparation cleanup loops (87 and 34 iterations), both 1,052-byte body wipes (263 iterations each), and both 26-byte backing wipes (two individual bytes and three eight-byte groups each). Its logical used field can take any value.

The call boundaries are two fills, pipe creation, stdin lookup, descriptor duplication, preloaded read, two closes, canonical preparation, the 65-byte record destructor, release wait, request masking, session copy, checkpoint coordination, frame writing and deallocation. These interiors, worker threads, kernel instructions and scheduling time are outside the 4,694. The existing frame checker inspects some of the same caller instructions to establish linkage. Its producer count starts inside `write_frame`. The tokenizer's non-libc subtotal starts inside canonical preparation. Adding either callee's entry-to-return count to this caller once keeps the windows disjoint. An interval already including any of these caller PCs must have that overlap removed before composition. [Frame checker](check_genuine_frame.py) · [Tokenizer ledger](instruction_count_game.rs) · [Acquisition ledger](preloaded_read_count.rs)

Run with the repository's Triton proof environment and binutils. The checker also mutates the mask admission source, frame readiness offset and final wipe bound. Each modified executable body must fail replay.

```sh
python3 -B proof/v3-oblivious-inference/check_genuine_request_count.py "$client"
```

## Ordered caller prefixes

Passing `--pc-sequence FILE` exports exactly 4,694 linked ELF virtual addresses in retirement order, including repeated loop instructions. Each address is an unsigned 64-bit little-endian word. The 37,552-byte file has no header. Its SHA-256 is `3f823887c9895fc16113867b0541c5be96e1fa86834ddd1ede93a542583db3b6`. The first word is `0xa79270` and the last word is the caller's `ret` at `0xa79830`. The symbolic replay fixes the ordered PCs for independent private flag and payload values. Four additional replays compare each Boolean admission/readiness combination with that sequence word for word. Swapping two independent instructions of different encoded sizes preserves the 4,694-instruction total and all call arguments, but changes an intermediate PC and fails the pinned certificate.

At an exclusive caller progress of `k`, for `0 ≤ k ≤ 4694`, exactly the first `8*k` bytes describe retired caller instructions. Progress pauses during callees. Matching prefixes requires matching caller progress. Equal wall times, syscall outcomes, or numbers of retired instructions across an entire process do not establish that alignment. A live process using address randomization must normalize sampled PCs by the executable's load bias before comparison.


## Private record erasure and request masking

On the ordinary returning path the two callee interiors contribute **288 instructions**. The record destructor executes 65 consecutive one-byte zero stores at offsets 0 through 64, then returns. The request mask executes 222 instructions for either admission value. It preserves all 1,052 original body bytes when admitted and zeroes all 1,052 when refused. The caller and these two callees together account for **4,982 instructions**, with both call instructions assigned to the caller and both returns assigned to their callees. [Native callee check](check_genuine_request_cleanup.py)

The mask first stores and reads one byte at entry stack pointer minus one. At body offsets 0–63 it issues four 16-byte loads followed by four stores, each in ascending order. From offsets 64–1,023 it processes thirty 32-byte groups with two 16-byte loads followed by two stores. At offsets 1,024–1,051 it alternates a four-byte load and store for each of seven words. Both returns read their return addresses at the entry stack pointer. The callee checker compares the complete ordered sequence of architectural memory operations with these public displacements. Across runs the comparison uses corresponding body, record and stack base addresses. A control swaps two independent loads while preserving their values and instruction count. Another duplicates a zero store and leaves one record byte unerased.

The ordinary caller checker runs both callee checks. For each memory operation’s instruction address, direction, relative base, offset and width, run the following command.

```bash
python3 -B proof/v3-oblivious-inference/check_genuine_request_cleanup.py "$client" --trace
```

## From authentication to the first request

On the genuine role, the enrolled client has a public instruction schedule from the first instruction after `connect_nitro` returns (`0xa79e93`) through the call to `genuine_request` (`0xa7a02d`). The interval includes the actual bodies of `after_authentication` and `check_entry_window`. The measured origin sets the role to `genuine` and supplies the canonical decimal checkpoint deadline. [Origin launcher](../../tee/nitro/src/bin/recipient_origin/pipeline.rs) · [Client enrollment](recipient-pair.md)

Let `t` be the successful monotonic clock sample in nanoseconds, `r = t + 1,000,000,000` the computed release time, and `c` the checkpoint deadline. Ordinary entry requires `0 ≤ r < c ≤ 2⁶⁴−1` and a nonnegative clock. For `d` decimal digits in `c`, the count depends on whether the release and deadline fall in the same monotonic second.

| Public deadline width | Release in an earlier second | Release in the same second |
|---|---:|---:|
| 10–16 digits | 141 + 11d | 144 + 11d |
| 17–20 digits | 139 + 14d | 142 + 14d |

The verifier symbolically checks one iteration of each compiled decimal loop for arbitrary digit, cursor and accumulated prefix. It checks the reciprocal multiplication used to divide the deadline by one billion and replays both accepted clock comparisons at every width. The replay follows branches and memory addresses with an arbitrary authenticated session, both success discriminants, an arbitrary stream descriptor and symbolic initial stack bytes. It checks that the same 304-byte session and descriptor reach the handler. Six executable mutations cover a private branch operand, a misdirected session copy, the wrong role, incorrect short and long decimal loops, and the wrong division shift. [Native entry replay](check_genuine_entry.py)

Six calls contribute their call instructions. The 283-byte and 304-byte copy interiors now have native instruction and address certificates for all 13 linked glibc implementations, under the documented frame and tuning conditions. The release clock has the separate count below. The two environment lookups and string deallocation also have native replays and a continuous composition for the machine states below. [Copy schedules and deployment premises](genuine-entry-copies.md)

The release wait on the later private path belongs to its own interval. Authentication, earlier startup, allocation, runtime scheduling and kernel time have separate costs. The public clock and deadline can differ across physical executions, so the table expresses the exact dependence on those observations. On a 12-digit cutoff in a later second the count is 273. The checker can export the ordered PCs for a chosen pair.

```sh
python3 -B proof/v3-oblivious-inference/check_genuine_entry.py "$client" \
  --clock-ns 1234567890 --cutoff-ns 211234567890 --pc-sequence entry.u64le
```

The successful release-clock call at `0xa7ecd9` has its own native certificate. The framed client's static glibc wrapper consumes 9 user instructions if its loader slot is empty and the direct syscall succeeds. With the slot pointing to the enrolled guest vDSO, the wrapper consumes 10 plus the vDSO count for the actual sample. A stable TSC sample with positive delta, no carry and no retry adds 66–68 instructions to the entry subtotal, depending on the live timestamp instruction sequence. For the 273-instruction entry example, including that clock gives 339–341. A completed writer update during clock sampling can cause a retry even with identical request bytes. The general vDSO count accounts for explicit retries, carries and syscall fallback. The slot value, timestamp alternative and sample history are deployment inputs. These subtotals exclude kernel execution and the other entry callees. [Native wrapper and guest-kernel replay](check_genuine_entry_clock.py) · [Verified count composition](authenticated_entry.rs) · [Guest vDSO costs](guest_vdso_count.rs)

## Continuous authenticated-entry replay

The enrolled client executes **1,831 user instructions** from the first instruction after successful authentication through the CALL to the genuine handler for the modeled SSE2 state. If the deadline string's second word equals the allocator key, glibc checks an empty bin and the total becomes **1,845**. These are complete local counts for that interval, including all transitive callees.

| Portion of the interval | Instructions |
| --- | ---: |
| Entry caller, release and deadline checks | 273 |
| First session copy | 85 |
| glibc and vDSO monotonic clock | 68 |
| Deadline environment lookup | 575 |
| Deadline string free | 66 or 80 |
| Role environment lookup | 679 |
| Second session copy | 85 |

The checker executes both success tags and keeps the rest of the incoming session bytes and descriptor symbolic. It checks every next instruction address and effective memory address under those symbolic inputs, along with the final session and handler arguments. Both lookups, the free, the copies, and the live clock call operate on a single machine state. The vDSO executes the measured kernel's clock code with a supplied TSC sample. Its stores feed the same caller that later parses the deadline. The two negative controls change the checked session tag byte and the vDSO seconds store. [Continuous replay](check_complete_auth_entry.py) · [Environment lookup](entry-environment.md) · [Deallocation](genuine-entry-dealloc.md)

The witness uses a fixed normalized layout, the fallback SSE2 routines, a sorted five-variable environment, an uncontended environment lock, a one-node size-32 tcache bin and a main-arena allocation. The 12-digit deadline is 210234567890 ns. The stable clock returns 1234567890 ns with four instructions at the timestamp site. A deployed client can have different placement, IFUNC dispatch, cache history, clock retries, signals or errors. The signed offers and syscall records cannot select these classes. The interval ends at handler entry and covers the executing client thread.

```sh
python3 -B check_complete_auth_entry.py "$client" "$guest_bzimage" --pcs-out "$trace"
```
