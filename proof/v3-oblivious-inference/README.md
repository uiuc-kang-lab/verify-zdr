# V3 cache update prototype

The current application-level results include a project-owned Nitro recipient, a compiled instruction-count proof for its callback, and a joined service that finishes generation before the signed receipt. Its two preregistered Nitro trials drew one refused and one admitted fixture. The detached wrapper and caller retired exactly 9,347 instructions through receipt in each. [Joined trials and launcher intervals](joined-service-random-fixture/README.md) · [Compiled generator and receipt proof](joined-service-response.md)

Public setup can vary before the private input opening. The count reduction uses a common law for what the observer saw and for the state that survives the opening. [Public setup theorem](late-input-opening.md) The full application argument still depends on accounting for the surrounding processes and their observable I/O and scheduling. [Hardware runs and replay](recipient-pair.md) · [Instruction-count experiment and remaining assumptions](../../assurance/security-experiment-v3.md#instruction-count-security-model)

One contiguous lane holds one word per public token position. An active
in-range update changes exactly the selected position. An inactive or
out-of-range update preserves all words. The loop reads and writes the
same public indices in all cases, even if it preserves the original value.
The ghost trace records one index per completed read/write pair. The loop
guard depends on the public width. This models the source algorithm. The
production decoder, memory layout and compiled binary require separate
integration and trace verification. [Implementation](cache.rs) · [V3 target](../../assurance/security-experiment-v3.md)

From the repository root in the pinned x86 proof environment:

```sh
source scripts/env.sh
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --compile \
  -o /tmp/libv3_cache.rlib proof/v3-oblivious-inference/cache.rs
```

## Trusted prompt preparation

The V3 Cargo feature exposes a fixed 261-word token array and private count
from the production formatter and tokenizer. On success the checked prefix is
exactly the pinned encoder model for the genuine formatted bytes and every
unused word is zero. On error all output words are zero. The request envelope
must carry the private count and all slots together under authentication.

For a 64-byte UTF-8 input the no-system template adds 69 ASCII bytes. An audit
of the pinned decomposition records plus the Hangul arithmetic gives maximum
decomposed widths 1, 6, 9 and 12 for input widths 1 through 4. Canonical
ordering permutes scalars. Each table or Hangul composition preserves or
decreases total encoded width. Thus the normalized stream fits 69 + 3 × 64
bytes. The scalar scratch also fits because each scalar needs at least one
byte. BPE starts with one entry per byte and each merge removes an entry.
Every added token consumes at least one byte. The 261 bound covers both
encoding scratch and token slots without a prompt distribution assumption.
The deployed preparation contract identifies successful results and clears
all error results. The [bounded admission proof](#admission-for-every-valid-bounded-prompt)
establishes success for every valid bounded prompt.

Run `proof/v3-oblivious-inference/check_prompt.sh` in the pinned toolchain
and `cargo test --locked --offline --features v3-oblivious --lib v3_prompt::tests`
for the differential regression. [Client preparation](../../src/v3_prompt.rs)

The `v3-oblivious` build enables the full-table embedding feature and its
verified bridge into `Decoder::step`. The bridge proves the selected row
has the reference float words for native, little-endian FP32 and BF16 storage.
Run `proof/v3-oblivious-inference/verify_decoder.sh` to compile and verify the
decoder, embedding, tokenizer and V3 client preparation together under the
repository's existing standard-library and native-float premises.

## Fixed-round two-token generation

The candidate uses a 263-position decoder or larger and performs exactly
262 forward passes. All genuine prompt positions run first. At the next
public round after the last genuine prompt input, it consumes the private
first prediction if reference generation would continue. Every remaining
pass consumes token zero. Each round scans all 151,936 logits and uses masks
to update two fixed result fields. A nonfinite score invalidates a genuine
prediction, while discarded dummy predictions have no effect. Both EOS IDs
are retained once. The decoder and logits are reset before returning.

The postcondition refers directly to the production decoder model's logits
for the genuine prefix and, where needed, that prefix plus its first token.
It covers nonempty admitted token prefixes and no external cancellation.
It uses the existing native floating-point premise. The 262 iterations
fix the positions used by attention and rotary indexing. Control flow,
operand timing, caches and instructions inside those calls need independent
qualification. [Token selection and driver](../../src/v3_decode.rs)

The public differential harness compares both returned IDs and the count
with ordinary greedy generation on the same checkpoint, then verifies
logit and cache cleanup. Run in the pinned host environment:

```sh
cargo run --release --locked --offline --features v3-oblivious --example v3_compare -- MODEL.bf16 hello
```

The V3 feature evaluates exponential range reduction, polynomial and scaling
on a fixed source path, and uses masked selections for square-root exceptions
and normalization, softmax maxima and output NaN canonicalization. Each
replacement proves the same mathematical postcondition as the reference
under the same float assumptions. The pinned BF16 model
(`a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9`)
produced IDs 9707 and 0 on public `hello` (13 prompt tokens). The hardened
262-round host replay matched both reference IDs, count and decoded bytes
`Hello!` and checked cache and logit cleanup in 141.820 seconds. This is one
host measurement and carries no uniform timing guarantee.

## Fixed encrypted payloads

The inner V3 query has 1,052 bytes: a four-byte tag, a big-endian private
count and 261 big-endian token IDs. The trusted encoder supplies zero tail
slots. The evaluator scans the entire array, sanitizes out-of-range IDs,
substitutes a safe count if necessary, and runs the same decoder schedule
for malformed fixed-width inputs. It samples public cancellation at the
release cut. The 16-byte reply has a tag, count and two token slots. Count
zero with both slots cleared represents private failure or cancellation.
The checked evaluator connects each response word to the reference logits
of the prompt in that request, or to the canonical failure record.
[Codec, validation and evaluator](../../src/v3_wire.rs)

## Concrete padded channel

The x86 development service installs the V3 producer in the existing checked
single-request channel. The client prepares the private token array, verifies
the attested offer for the V3 configuration, and checks the authenticated
reply and receipt before releasing decoded text. The configuration digest
binds the 1052/16 byte capacities and the hidden-v3 domain. The strict Verus
replay checks the staged physical boundary (706 verification results), inference
(442), and concrete producer (2). The producer postcondition connects the
response to the authenticated request and selected BF16 weights, allowing
cancellation at the release poll. The concrete poll and native floating-point
premises remain part of the implementation boundary.

```sh
bash proof/v3-oblivious-inference/verify_producer.sh
bash proof/v3-oblivious-inference/build.sh /tmp/new-v3-build
python3 proof/v3-oblivious-inference/check_sqrt.py /tmp/new-v3-build/output/target/x86_64-unknown-linux-musl/release/nitro-service
```

For the development service with SHA-256
`4cd79565bc4e86f762e546ff58a3d85b7c6d0e6e5e1d286637543cabc6033e3a`,
the native square-root routine executes 898 architectural instructions from
entry through return for every input bit pattern, assuming ordinary completion
and a common entry stack and return address. Its two conditional branches
execute 23 and 24 times. All data memory traffic uses fixed stack locations.
The checker follows the emitted instructions, tracks public loop countdowns,
and rejects unclassified control or address operands. This result covers the
586-byte routine. Native trace equality for the rest of the binary and
operand-independent elapsed time remain open.

## Non-debug hardware fixture

The development EIF has SHA-256
`37d1e5385f505821b43ec31455e46013ca0b7c965aefc2cb2a0f9bd0fcf4bd90`.
The image replay checks the customer files, bootstrap, CRC and PCRs. A native
client verified the signed offer before sending the public fixture `hello`.
The seven observed payload widths were 32, 4668, 48, 48, 1081, 46 and 32.
The client returned `Hello!`. The offline verifier separately accepted the
recorded nonce, policy and signed offer, and rejected a changed nonce and a
changed signature. The response ciphertext hashes to the recorded receipt.
The host restored the huge-page pool and recorded an empty enclave inventory.
This development session gives no worst-case bound on elapsed time.

```sh
python3 -B proof/v3-oblivious-inference/replay_session.py \
  /tmp/new-v3-build/output/target/x86_64-unknown-linux-gnu/release/examples/verify-public-offer \
  proof/v3-oblivious-inference/nitro-fixture
```

[Image measurements](nitro-fixture/image-replay.json) ·
[Transcript replay](nitro-fixture/replay.json) · [Launch and cleanup](nitro-fixture/result.json)

On the same measured service, the emitted exponential at `0x48390` has a
single 149-instruction path for all input bit patterns under ordinary
completion with common code and stack placement. Its 36 data memory operands
(including return) are at fixed stack or instruction-relative addresses.
The checker excludes conditional memory operands, variable addressing, and
interior transfers. The floating-point instructions still require a separate
platform timing argument. [Exponential binary checker](check_exp.py)

### BF16 embedding lookup in the measured binary

For the 151,936 by 1,024 table, the inner x86 scan executes **40 instructions
per element**, for 155,582,464 elements per call. With valid disjoint buffers,
common base addresses, ordinary architectural execution and matching public
machine setup, every token ID has the same instruction and data-address trace
in this loop, including every prefix. The two weight-byte loads at iteration
`i` use offsets `2*i` and `2*i+1`. The output load and store use byte offset
`4*(i mod 1024)`. The other memory operands access a common stack mask slot.
Only the mask value and the value written to the output depend on the selected
row. The integer divide uses the public element index and the public width.

The checker binds the measured service digest and checks the three live
instruction blocks against objdump. Z3 checks the manually lifted one-step
rule for arbitrary 64-bit index and token, two arbitrary weight bytes and an
arbitrary previous output word, including selection, bounds, the next loop
invariant and the last iteration. At entry the BF16 dispatch halves the byte
length, clears the output via memset, sets RDI to one, clears RSI, R11 and
RCX, and jumps to the loop. The return path restores the stack and registers.
On the revised service the entry replay checks the instructions from the
bounded decoder guards through the BF16 descriptor setup, resolves both
indirect calls, and checks scan initialization and return. The caller
supplies a 311,164,928-byte table and a 1,024-word output region. The proof
assumes a valid token, the public logits width, an available cache position,
valid disjoint mapped regions, immutable weights and ordinary ABI returns.

A second Z3 induction tracks an arbitrary output column after each scanned
prefix. Its value starts at zero, becomes the selected word when the scan
reaches that token and column, and persists until return. This yields the
selected row bit for bit, including BF16 NaN encodings. The instruction
semantics used in both inductions are manually lifted. Their scope is
architectural execution on the ordinary path.

```sh
python3 -B proof/v3-oblivious-inference/check_embedding.py SERVICE .tools/verus/verus-x86-linux/z3
python3 -B proof/v3-oblivious-inference/check_embedding_entry.py REVISED_SERVICE .tools/verus/verus-x86-linux/z3
```

[Machine-code check](check_embedding.py) · [Loop induction](embedding_iteration.smt2)

### Native prompt, feedback and vocabulary loops

In the measured service, the region from first round entry at `0x4a17f` to
cleanup entry at `0x4a2dd` takes the same architectural branches and accesses
the same addresses across private prompts, feedback tokens, EOS decisions and
logit values. This is a **caller-side** result. The decoder step is a normally
returning call with a private token, public decoder and logits buffers, and
public vocabulary width. Its internal trace remains a separate obligation.

The dataflow checker decodes the pinned binary and follows both successors
of every conditional branch. It joins possibly differing register families,
flags and individual stack bytes until both loop back edges stabilize. Prompt
and logit loads always yield potentially private values. All branch conditions
and data addresses must remain public. It checks the indirect step relocation
and treats all caller-clobbered registers and flags as private on return.
Analysis starts with common stack placement, round index, prompt and decoder
buffer pointers, and logit pointer and width. Ordinary ABI behavior and disjoint
valid buffers are assumed. Three controls independently classify the round
index, logit pointer or a single byte of the saved prompt pointer as private;
each must make verification fail for the expected reason.

```sh
python3 -B proof/v3-oblivious-inference/check_rounds.py SERVICE
```

The checker reached 128 instruction sites, including the prompt-to-feedback
transition, first-maximum selection, finite checks and both loop tests.
Entry initialization, final cleanup and execution inside the decoder call
lie outside that count. [Driver binary checker](check_rounds.py)

### BF16 matrix-vector multiplication

The measured service calls its matrix-vector kernel for query, key, value,
attention projection, MLP projections and vocabulary logits. For each of
the six (input width, output rows) shapes, the BF16 kernel has the same
architectural instruction and data-address schedule for every activation
array on ordinary completion. In a row of width `w`, group `g` reads 16
weight bytes at offset `2*row*w + 16*g` and two consecutive 16-byte input
blocks starting at `32*g`. After `w/8` groups the kernel stores one
four-byte output at offset `4*row`. The weight bound check passes on every
group. These operations account for 595,984,384 scalar weights across the
28 layers and final vocabulary projection of one reference decoder step.

The checker pins the service, checks dispatch, initialization and return,
and translates the scalar instructions controlling the two native loops
into 64-bit bitvector formulas. Z3 checks the access expressions, loop
guards and counter updates for arbitrary in-range group and row indices.
SIMD values may differ arbitrarily. Their operations stay in vector
registers except for the checked loads and store. The result assumes the
BF16 descriptor, public dimensions and buffer layout match across runs,
mapped disjoint buffers, ordinary floating-point completion and a common
return address. A value check binds the packed BF16 expansion and eight
separately rounded lane updates to the same loop. It symbolically executes
the horizontal reduction, including its initial positive zero and every
addition in lane order. Under binary32 round-to-nearest-even, gradual
underflow and canonical NaN equality, each stored row equals the source
matrix recurrence. The replay checks the floating-point operand-exchange
laws with Z3. Operand latency remains open. [Native proof and six shapes](check_matvec.py)

```sh
python3 -B proof/v3-oblivious-inference/check_matvec.py SERVICE .tools/verus/verus-x86-linux/z3
```

### RMS normalization in the measured service

The BF16 normalization routine at `0x48df0` executes 3,986 instructions at
head width 128 and 25,266 instructions at hidden width 1,024, including its
single call to the checked square root. These counts apply to all activation
bit patterns under ordinary floating-point completion with common layout.
The first pass reads the input in order. The second pass reads two BF16 weight
bytes and a four-byte activation, then writes one four-byte result at each
index. The checker follows every executed branch, checking the tensor access
order, direction and width. Data values can differ freely; an unknown address
or branch condition stops the check. It binds the indirect call to the
measured square-root entry and replays that routine's instruction check.
It also checks the ordered sum of squares, width conversion, both constants
in the ELF, and both output multiplies against the source normalization.
At both widths the scalar remainder has zero visits. The square-root value
checker lifts the called integer instructions to bitvectors. It checks
the 23-step normalization and 24-step root search by induction, then the
midpoint rounding, exponent encoding and exceptional cases for all binary32
input words. Together these checks discharge the square-root premise of
the native RMS normalization result under the projection's binary32
arithmetic assumptions. The reference is the project's specified
`sqrt_bits` function. [Native square-root value proof](check_sqrt_value.py)

The routine executes two scalar floating-point divides at `0x48ebd` and
`0x48ed7`. Their operands include the private sum of squares and its
transformed square root. The architectural instruction counts leave the
cycle costs of these divides open. This proof applies to the named native
routine; separately inlined code needs its own check. [Replay](check_norm.py)

```sh
python3 -B proof/v3-oblivious-inference/check_norm.py SERVICE
python3 -B proof/v3-oblivious-inference/check_sqrt_value.py SERVICE .tools/verus/verus-x86-linux/z3
```

### Native attention and softmax

The measured `decoder_attention::run` body has common branch decisions and
data addresses for private queries, keys, values and attention scores when the
two invocations start with common public arguments, cache metadata, buffer
placement and stack layout. The public round determines how many prior
positions each head visits. The checker follows the score dot products,
maximum selection, exponential and normalization passes, and weighted-value
accumulation. It covers 521 reachable instruction sites from the end of the
fixed prologue through entry to the common return sequence or a bounds panic.

The dataflow analysis treats tensor loads and SIMD values as private. It
tracks x86 register and stack bytes through joins and requires each branch
condition and effective address to be common. It checks helper references,
replays the native square-root and exponential proofs, and requires common
destination, fill byte and length at the memset call. The analysis assumes
ordinary ABI returns, valid disjoint storage, masked floating-point exceptions,
and common memset arguments and layout. The native wipe check below covers
the called memset implementation. The descriptor
pointer and output-buffer pointer sensitivity controls both reject.

This result covers execution inside the named attention function up to the
stated boundaries. Reaching a panic at the same cut gives no assertion about
the subsequent panic runtime. The scalar and packed divides during softmax
operate on private values and still need platform timing coverage. [Native attention checker](check_attention.py)

```sh
python3 -B proof/v3-oblivious-inference/check_attention.py SERVICE
python3 -B proof/v3-oblivious-inference/check_attention_bounds.py SERVICE .tools/verus/verus-x86-linux/z3
```

A second replay discharges 112 guard, counter and address obligations for the active
cache immediately after appending the current layer. For any of the 262
positions, 28 layers, 16 heads and any earlier or current score position,
both cache scans fit the written prefix and the allocation. The unsigned
multiplies and additions in the record checks neither overflow nor carry.
The query, output and score bounds pass, and the dot-product, maximum,
exponential, vector normalization, scalar tail and weighted-value counters
reach their public limits. The final head writes the success byte. Removing
the current record from the written prefix produces a Z3 counterexample.

Starting with the caller's arguments and the active cache descriptor, the
replay follows the prologue, spills, head setup and first score-loop entry.
At the square-root call it checks the target and discards caller-saved
integer registers. For head `h`, layer `l`, prior token position `t` and lane
`k`, the dot product reads query word `128*h + k` and cache word
`2048*(28*t + l) + 128*floor(h/2) + k`. Z3 proves both indices in bounds
and checks the effective addresses for arbitrary valid buffer bases. The
loop writes score `t`, advances the cache pointer by one position's stride,
and preserves the register inputs to the next score guard.

The replay then follows the maximum and exponential passes over those scores.
It discards caller-saved registers at the exponential and memset calls,
resolves both helper targets and checks that the caller reloads the score
pointer from a disjoint stack slot. The vector division loop visits groups
of four scores and its scalar tail processes the remainder. The zero-fill
covers exactly the current 512-byte output head. The value pass visits each
128-word cache value head, broadcasts its score, and loads and updates each
output lane once per visited position. The replay checks the operand order
of the packed products and sums. It checks the input state for the next
head and the success byte on the final return.

These guard and address results assume the stated valid buffers, post-append
descriptor, ordinary ABI returns with each helper's specified write extent,
and masked floating-point exceptions. The proof follows architectural
instructions. Operand-dependent cycle costs require separate evidence. The comparison of the two measured
services checks the matching attention instructions and call edges.
[Bounded attention replay](check_attention_bounds.py)

### Native softmax recurrence

For each score count from one through 262, the value replay compares every
output lane with the recurrence in `src/attention_kernels.rs`. It checks the
initial negative infinity and uses Z3 to compare the emitted UCOMISS flags,
SETA and integer mask against strict ordered selection for arbitrary binary32
words. An unordered comparison retains the previous maximum. A tie retains
its bits, including its zero sign. The numerator pass subtracts that maximum,
calls the linked exponential, stores the result and accumulates the sum in
original score order from positive zero. The packed and scalar division paths
divide every stored numerator by that same denominator.

The proof compares ordered operation trees and uses the preceding control and
address replay to justify iteration indices. It assumes ordinary helper
returns, IEEE binary32 arithmetic in the source model's rounding mode with
gradual underflow and masked exceptions. It runs the native exponential value replay below
and compares results up to the source model's canonical NaN convention.
[Softmax value replay](check_softmax_value.py)

```sh
python3 -B proof/v3-oblivious-inference/check_softmax_value.py SERVICE .tools/verus/verus-x86-linux/z3
```

### Native exponential result

The replay checks both pinned x86 services against the range reduction,
eight Horner steps and final scaling in `v3_math::exp`. For arbitrary input
bits Z3 checks the NaN, underflow and overflow selections, the signed
rounding half, and that the input to truncation lies between −151 and 129.
Within this range the x86 conversion is defined. A separate check covers
the emitted clamp to [−150, 128]. The checker reads the actual constants
from the ELF and checks every rounded multiply and add in the polynomial.
It also checks the ordinary, subnormal and overflow scale factors and the
final selection, with arbitrary intermediate product bits. The shared
binary32 lemmas justify the reordered operands and the negative reduction
coefficients under round-to-nearest, ties-to-even, with gradual underflow.

Under these floating-point assumptions, the result agrees with the source
approximation for all binary32 encodings, up to canonical NaNs. This
establishes the helper contract used by the bounded softmax replay.
Approximation error against the mathematical exponential and
operand-dependent latency are separate questions.
[Native exponential replay](check_exp_value.py) ·
[Binary32 identities](../model-decoder/exp_fp_laws.smt2)

```sh
python3 -B proof/v3-oblivious-inference/check_exp_value.py REVISED_SERVICE .tools/verus/verus-x86-linux/z3
```

### Private-token admission at the native decoder entry

The first conditional jump in the measured decoder step compares the private
token with 151,935. On the V3 path its rejection arm is unreachable. The
binary checker lifts the emitted count clamp, per-slot token sanitizer,
greedy-index update, saved-first-token update, and prompt/feedback selection
to bitvectors. Z3 checks the obligations for arbitrary request words and
logit comparison keys. A count outside 1 through 261 becomes one. Each
sanitized token fits the vocabulary. The greedy index starts at zero and
remains in range whenever the current public logit index is in range.

At each round the native step argument equals the sanitized prompt token
inside the prompt. Immediately after the prompt it equals the saved first
prediction when valid and non-EOS; in all remaining cases it equals zero.
This proves the private token passes the compiled admission test even on
malformed fixed-width requests. With the measured BF16 weights, public
vocabulary width and an available public cache slot, the step passes this
same token register directly to the full embedding scan. The checker binds
the call relocations and checks for other token uses along the successful
step-entry path. The proof uses the established public loop limits and
ordinary ABI execution. [Token dataflow and replay](check_token.py)

```sh
python3 -B proof/v3-oblivious-inference/check_token.py SERVICE .tools/verus/verus-x86-linux/z3
```

### Inner request, reply and cancellation poll

For every 1,052-byte inner request, the measured decoder executes 5,774
architectural instructions. It reads the tag and count, then reads each of
the 261 token words and writes each sanitized word in order. The measured
reply encoder executes 23 instructions, reading four fields and writing
four four-byte words at fixed offsets. Private validity, cancellation,
count, token values and EOS leave these paths and addresses common.

The native evaluator executes 65 caller instructions on ordinary return.
It clears 1,044 bytes of token scratch, decodes, calls generation, clears
the same scratch again, polls one descriptor with zero timeout, and encodes
the reply. The checker matches the complete caller disassembly and helper
targets, including the count and token-buffer handoff. The poll begins
after generation and the wipe for every fixed-width body. Its wall-clock
arrival and host-visible return still require an argument about elapsed time
and scheduling. These counts exclude execution inside the evaluator's six
calls; they assume valid disjoint buffers, common layout and ordinary returns.
[Native codec and evaluator check](check_wire.py)

```sh
python3 -B proof/v3-oblivious-inference/check_wire.py SERVICE
```

### Native memory clearing and decoder reset

The service's measured x86 memset writes exactly the requested byte interval
on ordinary return. Its branch sequence and the address and width of each
store depend only on the length and destination alignment/base. It never
loads the prior destination contents. The checker follows the compiled
stores for every length from zero through 126. For longer lengths it checks
the tail store, alignment adjustment and forward REP STOSQ instructions.
Z3 proves the union of their intervals equals the requested range for
arbitrary length and each of the 16 alignments. The architectural claim
assumes a valid nonwrapping destination, a common return address and
the ABI direction flag cleared. Physical timing, cache residue and erasure
of other copies remain outside this claim.

The checker also binds the reset call sites in native generation to that
same implementation. With the V3 allocation of 263 positions the cache
spans 60,325,888 bytes. Generation zeroes the cache and 69,632-byte decoder
scratch at entry and on normal completion. Its final logit wipe covers
607,744 bytes. The evaluator's earlier check identifies both 1,044-byte
wipes of its token array. Each wipe uses its public buffer extent even when
the private prompt is shorter. [Wipe and reset replay](check_wipe.py)

```sh
python3 -B proof/v3-oblivious-inference/check_wipe.py SERVICE .tools/verus/verus-x86-linux/z3
```

### Native key/value cache append

The measured decoder supplies two 1,024-word vectors to the cache append.
The compiled routine stages the key and value in consecutive halves of an
8,192-byte stack record. It copies 1,016 words from each input in groups of
eight and the final eight singly. It appends 2,048 words to the cache in pairs.
Private tensor words determine the data stored; the public layer and round
determine all destination offsets and the record cursor.

The checker matches the call site and native copy, guard and commit blocks.
Z3 checks the arithmetic translation of their guards for every pair in
all 28 layers of all 262 rounds. Given the established active-cache invariant
and the 263-position allocation, both destinations fit on every iteration.
The updated cursor agrees with the next layer, or with layer zero of the
next position after layer 27. The argument assumes valid disjoint buffers,
common public descriptor state, ordinary ABI execution and the measured
memset. The staging area is initialized on entry. The native return releases
that stack space without a final overwrite, so this append provides no
post-return erasure guarantee for the temporary key/value copy.
[Native append check](check_cache.py) · [Source cache invariant](../../src/layered_cache.rs)

```sh
python3 -B proof/v3-oblivious-inference/check_cache.py SERVICE .tools/verus/verus-x86-linux/z3
```

### Revised cache history and attention values

The revised append uses a different stack frame and register allocation.
Its replay checks the copy into the two scratch halves, then lifts the
native pair-append instructions for an arbitrary pair, layer and position.
Both words arrive unchanged at their consecutive cache indices. Only these
two cache words change on that iteration. The cursor advances by two and
the final pair leads to the next chronological record. The active descriptor
and disjoint, valid cache, input and stack storage are preconditions.

For attention head `h`, position `t`, layer `l` and channel `k`, the key
word comes from record `28*t+l`, lane `128*floor(h/2)+k`. The value word
is 1,024 words later. The array proof identifies the one writing pair and
proves that intervening appends preserve every earlier record. The replay
binds the attention reads to these indices in the revised binary. It checks
the ordered four-lane dot-product update, the scale input of 128.0 for
every head, the square-root result, the score division, the softmax fold
and the ordered per-channel weighted sums. Under the documented binary32
and ordinary-return assumptions this yields the source attention result
for the supplied query, keys and values at each of the 262 positions.
Instruction latency and interrupted cleanup remain open.
[Cache history and attention replay](check_cache_history.py)

```sh
python3 -B proof/v3-oblivious-inference/check_cache_history.py SERVICE REVISED_SERVICE .tools/verus/verus-x86-linux/z3
```

### Revised V3 stack cleanup

The V3 build keeps a reference to the cleared cache-append stack record
observable to the optimizer. The strict decoder replay verifies 442
obligations. In the rebuilt static service
`6bf558233a25fdb02a71c3b1fb4c06ec964be17167fc7bf7aab2e0d496b528f4`,
all ordinary returns from append go through an 8,192-byte zero-fill at
the original record address. The checker follows both outcomes of every
conditional branch, checks the sole return epilogue and resolves the call
to the same 196 memset instruction bytes previously checked for exact
coverage. The only subsequent stack store lies outside the record. A stop
during the append or wipe can precede completion of the overwrite.

The first development binary and its measurements remain available for
replay at commit `a8ce07ae`. The cross-build checker compares 11 native
functions, including the decoder step, generator and evaluator, by instruction
offset, size, opcode, operands, local branch destination and resolved code
target. It also compares the rotary table and directly loaded read-only data.
The changed append is checked separately. These comparisons cover those
functions and data; other linked components retain their own proof obligations.
[Return-path check](check_stack_wipe.py) · [Binary comparison](compare_stack_wipe.py)

```sh
python3 -B proof/v3-oblivious-inference/check_stack_wipe.py REVISED_SERVICE
python3 -B proof/v3-oblivious-inference/compare_stack_wipe.py FIRST_SERVICE REVISED_SERVICE
```

The revised EIF `47cd56a8e126ce6b18e019b910e6d13769ee9c39d225b265d97c8c93ae7b4217`
completed a non-debug Nitro session on the genuine model. The client returned
`Hello!` for `hello`, with a 1,081-byte encrypted request and 46-byte
encrypted response. The offline verifier accepted the revised policy and
fresh signed offer, rejected the changed nonce and signature, and the
receipt matched the captured ciphertext. The collector recorded an empty
enclave inventory and restored the initial huge-page allocation.
[Revised transcript](stack-wipe-fixture/replay.json) · [Launch and cleanup](stack-wipe-fixture/result.json)

### Rotary position encoding in the revised decoder

The revised service contains eleven inlined rotary blocks. The checker
executes their integer control and addressing instructions for each public
position from 0 through 261. It checks the position-dependent setup, treats
each normalized activation word as a distinct symbolic value and follows the
vector shuffles, products, sums and differences through to the stores. For
each block invocation it verifies that all 128 sine/cosine words come from
the one 512-byte row for that position, all 128 normalized words are read,
and each of the 128 output words is written exactly once. It checks the lane
pairings and operand order in both the SIMD loop and its scalar tail. The
entire 262,144-word table in the ELF also matches the source constants.

On the active BF16 path the replay also follows the complete sequence from
the first query head to cache append for each position. It derives all 16
query and eight key head addresses from the caller state and follows the
switch of the 256-byte normalization descriptor. It checks the destination
and size of each 512-byte scratch clear, the input and output of every
128-word normalization call, and the matching head for every rotated lane.
It checks the allowed scalar stack writes and the buffer registers passed
on to cache append and attention. The per-layer dispatch replay checks the
initial query, scratch and descriptor fields across all 28 layers.

The composed replay starts with the hidden state, layer weights and public
layout at the layer dispatch. It checks the native BF16 projections, both
normalization widths and the square-root bit function, then transfers those
results to the revised service by comparing its instructions, calls and
constants. It checks the scratch clear against the identical measured
memset body. Each normalized lane carries its original head and scale
slice into the rotary expression. The checker compares both halves with
the source `head_value` equations under canonical NaN equality. It uses
only the checked binary32 operand-exchange laws for sums and products,
preserving subtraction order and each rounding. The result covers all
3,072 query and key words entering the cache/attention stage, for each
public position and layer, assuming valid disjoint storage, ordinary ABI
returns and round-to-nearest-even with gradual underflow. Cycle costs and
the values computed by later attention operations remain separate obligations.
[Composed replay](check_head_value.py) · [Rotary caller](check_rotary.py)

```sh
python3 -B proof/v3-oblivious-inference/check_head_value.py SERVICE REVISED_SERVICE .tools/verus/verus-x86-linux/z3
```

### Native feed-forward and final logit processing

Both residual additions in the revised decoder read corresponding words
from the hidden state and projection, then overwrite each of the 1,024
hidden-state words once. The checker follows SIMD lanes and both public
loop counters. The gate processes 3,072 elements. For each it saves the
original gate value, flips the sign bit for the checked exponential, adds
one, divides the saved value by that denominator, and multiplies by the
matching up-projection element. The checker checks the linked constants,
helper and instructions. On ordinary completion, private floating-point
values do not select branches or addresses in these loops. The cycle cost
of division at `0x47f51` remains a platform obligation.

Final logit processing visits all 151,936 words in order. Z3 checks the
native integer mask for every possible 32-bit word: NaNs become
`0x7fc00000`; every other bit pattern, including both infinities and signed
zeros, is preserved. The load and store use the same public index. These
checks assume the public buffer bases and sizes at each block entry.
[Activation and output replay](check_activation.py)

```sh
python3 -B proof/v3-oblivious-inference/check_activation.py REVISED_SERVICE .tools/verus/verus-x86-linux/z3
```

### BF16 layer dispatch on the revised service

A replay of the measured decoder checks the public BF16 dispatch for every
layer number from 0 through 27. It checks the ordered calls for the query,
key, value, attention output, gate, up and down projections against their
expected weight offsets, byte lengths, matrix dimensions and input/output
buffers. It also checks the two hidden-state normalization calls per layer,
the query/key normalization weight descriptors, the layer counter and the
final normalization and tied vocabulary projection. Each expected slice
lies inside the 1,192,099,840-byte weights region.

The replay also checks the contiguous cache-append and attention call sites,
including the identity of the indirect attention callee. Append receives the
layer and the 1,024-word key and value buffers. At the attention call, the
caller has moved the stack pointer down eight bytes, so the load at offset
`0xa0` reads the saved position at original offset `0x98`. Attention
receives that position, the layer, and the query, score and attention
buffers, each with its public 2,048-word length. Both success returns
lead to the output projection.

The replay interprets the native descriptor-building blocks with public,
disjoint buffer bases and assumes ordinary kernel returns. The rotary replay above
checks the BF16 head sequence between projection and cache append. The replay carries the caller frame through all 28 layers. At the
head/attention return it discards the modified head slots, private scratch
and volatile registers. It retains the checked bounds byte and buffer
registers. At the activation return it discards the private 16-byte spill
and modified registers. Later descriptor construction must succeed from
this surviving state. Dispatch writes preserve the round setup slots. The per-kernel replays above cover
the indicated portions of the work inside the calls.
[Layer dispatch replay](check_weight_slices.py)

```sh
python3 -B proof/v3-oblivious-inference/check_weight_slices.py REVISED_SERVICE
```

### Relay socket lifetime and private output

The trusted client closes its TCP stream immediately after the request
routine returns. That routine performs the authenticated response and receipt
exchange. On ordinary return the compiled caller reloads the descriptor
from the slot passed to the request routine and calls libc close before its
first load of the returned result. Private reply validation, detokenization,
opening stdout and writing the answer all follow the close call. This order
applies to successful and failed request results. EOF alone therefore cannot
certify private delivery. The guarantee concerns the client's close call;
when TCP makes EOF observable also depends on kernel and network behavior.
[Compiled caller replay](check_client_close.py)

The loopback observer for this client fills the child's stdout pipe before
launch. After forwarding all seven frames it waits for client socket EOF,
checks the child is still running and the pipe remains full, then drains
the filler and collects the fixture's answer. The offline replay checks
the signed offer and receipt, the socket call sequence through EOF, and
the recorded order of EOF and draining. The pipe observations come from
the trusted fixture collector. Authentication still precedes the client's
read of stdin, so private input and tokenization time can affect submission.

```sh
python3 -B proof/v3-oblivious-inference/check_client_close.py REPLY_CLOSE_CLIENT
python3 -B proof/v3-oblivious-inference/replay_session.py VERIFY_PUBLIC_OFFER proof/v3-oblivious-inference/reply-close-fixture
```

### Native logit prediction and reply selection

For the fixed 151,936-word vocabulary, the native generator initializes its
best index at zero and updates it only when a later logit has a strictly
larger ordering key. Z3 checks initialization and one arbitrary scan
iteration over all binary32 words. For finite inputs the key comparison
agrees with IEEE numerical order, including the tie between positive and
negative zero. The accumulated validity bit clears on any NaN or infinity.

The native round update preserves the saved first and feedback predictions
across all 262 rounds for every private prompt count from 1 through 261.
The induction allows arbitrary predictions and validity on dummy rounds.
A valid first EOS yields count one and a zero second slot. Otherwise a valid
pair yields count two. An invalid required prediction clears all three
fields. The request decoder's separate 261-slot induction checks the tag,
big-endian count, vocabulary range, zero padding and safe fallback values.
At release the checked evaluator combines admission with the actual poll
result. A failed poll or any bit in the returned event mask `0x2038` suppresses
the count and token fields. The encoder writes the fixed answer tag and all
three big-endian words.

These results start from the logits returned by each native decoder step,
the fixed layout and ordinary helper returns with the expected buffer
extents. They identify the private reply given the two relevant decoder
results. The composed bounded-step replay below supplies the source logit
contract under its entry assumptions. The bounded generation replay below checks those assumptions at reset and
every round call. Host-visible poll timing remains open.
[Prediction and reply](check_prediction.py) · [Request admission](check_token.py)

```sh
python3 -B proof/v3-oblivious-inference/check_token.py SERVICE .tools/verus/verus-x86-linux/z3
python3 -B proof/v3-oblivious-inference/check_prediction.py SERVICE .tools/verus/verus-x86-linux/z3
```

### Composed bounded decoder step

For the revised BF16 service, one replay connects the selected embedding,
all 28 hidden-state and cache transitions, and the returned canonical logit
vector. It records the buffer producers and consumers at the measured kernel
calls, residual additions, and in-place SiLU gate. At each layer boundary it
compares those expressions with the source recurrence, splitting the layer's
weights independently by tensor shape. The same frame, layer counter,
buffers and cache carry through the back edge. The final normalization and
tied embedding matrix feed the logit canonicalization loop, which returns
success. The replay checks every prerequisite numerical kernel on the
pinned service binaries.

The statement covers a valid token and position 0 through 261, with the
expected BF16 model descriptor, 151,936-word logit buffer, active chronological
cache containing the preceding positions, valid disjoint storage and the
ordinary x86 ABI. It uses masked floating-point exceptions, round-to-nearest-even,
gradual underflow and canonical NaN equality. The result specifies the actual
model relative to the supplied weight bytes. Attestation and weight provisioning
must bind those bytes to the checkpoint in the application profile. Wall-clock
observations, transport, and interrupted execution remain separate obligations.
[Native step replay](check_layer_value.py) · [Source layer and logits](../../src/decoder_model.rs)

```sh
python3 -B proof/v3-oblivious-inference/check_layer_value.py SERVICE REVISED_SERVICE .tools/verus/verus-x86-linux/z3
```

### Bounded generation through the fixed reply

On the ordinary successful service path, the BF16 constructor accepts
1,192,099,840 weight bytes and exactly 263 positions of cache storage.
It installs the 28-layer, 2,048-word record layout. The native session
assembles the producer and tests the SSE and x87 control words before
serving. The replay follows the producer argument through the protocol
and request handler, including the saved stack slot across stack adjustments,
and checks the request copy and 16-byte response copy. The measured
`memcpy` is checked at both the constructor-copy and request-copy lengths.

Generation resets the cursor, pending layer and used length to zero and
sets the active tag. At round `i` the completed cache has exactly
`i * 28 * 2048` words. The step consumes the sanitized prompt ID, first
prediction, or zero according to the checked selection. It appends one
record per layer, restores pending layer zero, and leaves the cache ready
for round `i+1`. The native loop preserves the decoder and logit pointers,
prompt count and frame slots used by the next call and the cleanup.
The induction identifies the prompt-ending scores and the feedback scores
with the source replay. All 262 rounds execute even when either score vector
fails the validity check. The saved-reply proof and actual poll result then
determine the 16-byte encoder output. The exit reset clears the cache,
scratch, and logit buffers.

This establishes the ordinary inner result relative to the supplied BF16
bytes on the fixed-length route. The hypotheses include valid disjoint
allocations, unmodified weights, ordinary helper returns respecting the ABI
and output extents, indirect writes respecting frame ownership, and stable
floating-point controls after validation. It supplies no wall-clock bound.
Session authentication, client delivery and interrupted transport require
their own application evidence.
[Native generation replay](check_generation_value.py) · [Source generation contract](../../src/v3_decode.rs)

```sh
python3 -B proof/v3-oblivious-inference/check_generation_value.py SERVICE REVISED_SERVICE .tools/verus/verus-x86-linux/z3
```

### Private client reply and stdout

The pinned reply-close client checks transport success, completion status
and a 16-byte body after closing the relay stream. Its native reply parser
is checked over all 128 input bits. It accepts exactly the V3 answer tag
with two in-range model IDs and either a single EOS followed by zero, or
two tokens whose first token is not EOS. Successful parsing preserves
both big-endian IDs and the count. Rejection, including a server zero-count
reply, bypasses the private release call.

The compiled caller supplies these IDs, the accepted count, a 1,024-byte
buffer and the skip-special flag to the text decoder. Its linked offsets
and token bytes match the repository tables. IDs 151643 through 151656
are skipped. IDs 151669 through 151935 fit the model vocabulary but are
invalid for the text decoder and take its private error path. Every table
piece has at most 128 bytes. Accounting for UTF-8 repair and the contents of each pinned piece gives
a sharp bound of 256 decoded bytes for a valid two-token response.

On successful decode, the caller releases exactly the returned slice.
The compiled output loop clones descriptor 1 and passes each unwritten
suffix to the file write routine. A positive short write advances by its
reported count. An interrupted OS write retries the same suffix. A zero
write or ordinary error stops the release, so an output failure after a
short write can leave a private prefix. These claims assume ordinary
helper calls, standard descriptor, errno and OS error-table behavior, and
accurate kernel write counts. The byte transition and token composition are checked below. The client evidence starts at the
channel request's return and leaves receipt-to-delivery timing open.
[Client reply and release replay](check_client_reply.py)

```sh
python3 -B proof/v3-oblivious-inference/check_client_reply.py REPLY_CLOSE_CLIENT .tools/verus/verus-x86-linux/z3
```

### Private text conversion

The pinned reply-close client's native byte transition agrees with a C
transcription of the source UTF-8 recurrence on all 17,652 valid pending
prefixes and all 256 next bytes. The replay lifts the reachable x86 byte
operations and actual jump table, compares the pending state and scratch
bytes, and checks the three-byte reserve on every transition. The native
append loop copies each emission in order. The outer loop carries pending
state across token boundaries, skips special tokens, and finishes an
incomplete prefix with one U+FFFD. An invalid token clears the private
buffer and returns an error before stdout release. These value claims
assume disjoint valid storage, ordinary helper returns, the x86-64 ABI and
standard libc memset semantics. This private processing follows socket
close. The check establishes no bound on elapsed time to delivery.
[Native text checker](check_text_value.py) · [Transition reference](text_transition.c) ·
[Source model](../../src/tokenizer_decode.rs)

```sh
python3 -B proof/v3-oblivious-inference/check_text_value.py REPLY_CLOSE_CLIENT .tools/verus/verus-x86-linux/z3
```

### Integer-only division candidate

The native gate at `0x47f51` divides two private binary32 values. The
standalone replacement takes two bit patterns and returns the rounded
quotient, including a canonical quiet NaN on invalid inputs. It normalizes
the significands, starts with quotient bit one, and appends one bit on
each of 23 iterations. The remainder carries the information needed to
round once, even at the normal/subnormal boundary. Zero, infinity and NaN
are selected after the ordinary calculation.
[Candidate](binary32_div.rs)

On x86-64 Linux with rustc 1.100.1 (20ddd0171), the checked function retires
518 architectural instructions on an ordinary call. The only branch before
return is the public countdown. Data loads and stores use fixed stack
offsets. The check assumes an ordinary call with a common stack layout.
It establishes the control and address trace for this standalone build.
It does not measure operand-dependent latency, transient effects or the
time to complete inference. The measured service still uses hardware
division. [Disassembly and result replay](check_binary32_div.py)

Z3 checks the initial remainder range, the exact quotient/remainder
induction step, and the midpoint comparison used for subnormal rounding.
Each satisfiable premise is followed by an unsatisfiable negation.
The executable replay independently compares 266,832 results to exact
rational division, covering all pairs of exponent fields, signed special
values and targeted underflow ties. The all-input native argument follows below.
[Arithmetic obligations](binary32_div.smt2)

```sh
d=proof/v3-oblivious-inference
rustc --crate-type cdylib -C opt-level=3 -C panic=abort "$d/binary32_div.rs" -o /tmp/v3_div.so
python3 -B "$d/check_binary32_div.py" /tmp/v3_div.so
.tools/verus/verus-x86-linux/z3 "$d/binary32_div.smt2"
```

### All-input native division result

The value replay lifts the x86 instructions from argument entry through
the return register. For a finite nonzero operand, the normalized
significand lies in `[2^23,2^24)`. The checked shift loses no bits and
subtracting that shift from the effective exponent preserves the operand
value, including for subnormal inputs. Let `den` be the normalized
denominator. The numerator is doubled when it is smaller than `den`, with
the quotient exponent decreased by one. This places the ratio in `[1,2)`.
Starting at quotient one, each of 23 steps doubles the exact represented
numerator and appends one bit. After the final step its significand is
exactly `q + r/den` in units of one low significand bit, with
`2^23 <= q < 2^24` and `0 <= r < den`. The lifted code checks the live
exponent, sign and final quotient parity at the rounding boundary.

For rounding, a wider floating-point witness represents the residual
fraction by 0, 1/4, 1/2 or 3/4 according to its relation to zero and the
midpoint. The integer lemmas show that this preserves the side of every
relevant midpoint and equality at ties, including after shifting into
subnormal units. The native result equals the SMT floating-point
round-to-nearest-even conversion of this witness for every finite operand
pair with nonzero magnitudes. Exceptional operands are checked directly
against canonicalized `fp.div`. The result concerns returned bits under
the ABI and valid stack assumptions. The integer implementation does
not reproduce floating-point exception flags. [Native value replay](check_div_value.py)

```sh
python3 -B proof/v3-oblivious-inference/check_div_value.py /tmp/v3_div.so .tools/verus/verus-x86-linux/z3
```

### Nitro service with integer division

The optional `--integer-divider` development build stages a private copy of
the inference source and installs the divider in the musl service. The
normal client build reproduces the pinned reply-close executable. The
service value check runs against the divider inside the linked static ELF.
It resolves five uses in the gate, the two RMS normalization divisions,
attention score scaling and softmax normalization. The only scalar or
packed floating-point divides identified in the full text disassembly are
two binary64 operations in the JSON parser. Changes in register allocation,
loops and layout elsewhere in this service require a fresh whole-decoder
check before transferring the predecessor's trace and numerical guarantees.
[Service checker](check_service_div.py) · [Image identity and payload replay](integer-divider-fixture/image-replay.json)

```sh
d=proof/v3-oblivious-inference
bash "$d/build.sh" /tmp/v3-integer-service --integer-divider
python3 -B "$d/check_service_div.py" /tmp/v3-integer-service/output/target/x86_64-unknown-linux-musl/release/nitro-service .tools/verus/verus-x86-linux/z3
```

The cross-build replay matches all 759 instruction sites in the checked
portions of six helpers, accounting for relocated branch targets, actual
constant words and the resolved memset. These are the matrix-vector and
embedding bodies through their ordinary returns, the exponential, square
root, request decoder and reply encoder. Together with the predecessor's
checks this transfers their ordinary-route guarantees at the same entry
invariants. [Cross-build replay](compare_div_helpers.py)

The compiler inlined the cache append into the new decoder frame. On a
valid active-cache entry, it copies the two 4,096-byte vectors into
adjacent stack regions, writes their 2,048 words to consecutive cache
indices, advances the layer or position, and wipes the 8,192-byte
temporary. The descriptor rejection path invokes the same wipe. The
replay follows the stack-record address from function entry across
branches, resolves the copy and wipe implementations, and checks capacity
for every pair at all 28 layers and 262 positions. This requires mapped
disjoint storage, an active descriptor for the next chronological record,
and ordinary x86-64 calls with the direction flag clear. Interruptions
during copying or wiping can leave a partial record. [Inlined cache check](check_div_cache.py)

```sh
python3 -B proof/v3-oblivious-inference/compare_div_helpers.py STACK_WIPE_SERVICE INTEGER_SERVICE
python3 -B proof/v3-oblivious-inference/check_div_cache.py INTEGER_SERVICE .tools/verus/verus-x86-linux/z3
```

On the new image, the reply-close client delivered `Hello!` for the
public prompt `hello`. The signed offer and receipt replay succeeded for
the 1,081-byte request and 46-byte response. The socket reached EOF
while stdout remained full. Cleanup restored the pre-launch huge-page
count and enclave inventory. [Signed transcript](integer-divider-fixture/replay.json) ·
[Launch and cleanup](integer-divider-fixture/result.json)

### Generator in the integer-divider image

At generator entry with a valid decoder, 261 allocated prompt slots, a
private used count from 1 to 261 and 151,936 logit words, the new image
makes the same 262 decoder calls as the checked predecessor whenever the
calls return under the decoder contract. A genuine prompt token, a
feedback token and a dummy token use the same call site. The cross-build
check matches 238 generator operations through normal return, including
the selection of the first maximum, EOS handling, cleanup and result
stores. It resolves the linked callbacks and checks the two instructions
moved across wipes against the x86-64 callee-saved register convention.
The evaluator makes the same poll and encodes the same fixed reply given
corresponding decoder results and poll outcomes.

A separate dataflow replay on the new generator follows 127 instruction
sites through both loop back edges. Making the counter, logits pointer or
one prompt-pointer byte private fails the respective check. The source
prefix induction, constructor and floating-point environment check also
replay. These guarantees concern the generator and the evaluator. A full
claim about the genuine result requires the revised decoder-step body
to establish its contract on every call. Host-visible latency and private
delivery timing remain open. [Generator comparison and replay](compare_div_generator.py)

```sh
python3 -B proof/v3-oblivious-inference/compare_div_generator.py STACK_WIPE_SERVICE INTEGER_SERVICE .tools/verus/verus-x86-linux/z3
```

### RMS normalization in the integer-divider image

For a valid BF16 descriptor and width 128 or 1,024, the first pass
accumulates every squared activation in source order, starting at positive
zero. The linked divider computes the mean square. The routine adds the
binary32 epsilon, calls the checked square root, and obtains its reciprocal
with the second divider call. The output pass reads both bytes of each
BF16 weight, expands them into the upper 16 bits of a binary32 word and
rounds the two multiplications in order. Each input and output offset, loop
exit and bounds guard depends only on the width, descriptor and common
buffer layout. This establishes the routine's contract for valid disjoint
storage and the documented floating-point environment. [RMS replay](check_div_norm.py)

```sh
python3 -B proof/v3-oblivious-inference/check_div_norm.py STACK_WIPE_SERVICE INTEGER_SERVICE .tools/verus/verus-x86-linux/z3
```

### Final vocabulary projection in the integer-divider image

Given the correct last-layer hidden state and the live BF16 decoder frame,
the integer-divider service computes the source model's full vocabulary
output. The checked last residual writes 1,024 hidden words. At layer 27
the routine takes its final 2,048 scale bytes from checkpoint offset
`0x470df800`, normalizes the hidden vector and multiplies it by the
151,936-row matrix at the start of the checkpoint. That matrix is the
same weight slice used for token embeddings. The loop canonicalizes
each NaN to `0x7fc00000` and preserves all other bit patterns.

This composition requires the source-sized immutable weight buffer, valid
disjoint output and scratch storage, the saved logits pointer in frame
slot `0x78` and ordinary helper returns under the documented binary32
environment. It leaves the computation of the incoming last-layer state
and its live-frame invariant as obligations for the layer proof.
[Native projection replay](check_div_logits.py)

```sh
python3 -B proof/v3-oblivious-inference/check_div_logits.py STACK_WIPE_SERVICE INTEGER_SERVICE .tools/verus/verus-x86-linux/z3
```

### Integer-image decoder entry and layer composition

For an in-range token, 151,936 output slots and an active BF16 decoder at
position 0 through 261, the compiled entry saves the caller's logits
pointer at stack offset `0x78` and calls the full embedding scan on the
checkpoint's first 311,164,928 bytes. Its 1,024 selected words initialize
the hidden vector. The replay checks the linked rotary table against all
262,144 source words. At every supported position it follows 16 query
heads and eight key heads through normalization and rotation, checking
the coefficient row, tensor accesses, operation order and returned words.
[Entry and head replay](check_div_entry_heads.py)

For each of the 28 layers the dispatch replay reconstructs the BF16
descriptors and the actual producer and consumer buffer addresses.
It checks all 196 per-layer matrix calls, the normalization widths, the
cache append, the attention arguments, both residual additions, the gate
and the move to the next layer. The final layer reaches vocabulary
projection with the saved logits pointer. Symbolic vector expressions
match the source recurrence **conditional on the attention helper
returning its specified result and preserving its frame contract**.
The comparison uses the checked native routines for the other operations,
valid disjoint storage, the ordinary ABI and the documented floating-point
environment. [Layer driver replay](check_div_layer_dispatch.py)

```sh
python3 -B proof/v3-oblivious-inference/check_div_layer_dispatch.py STACK_WIPE_SERVICE INTEGER_SERVICE .tools/verus/verus-x86-linux/z3
```

### Grouped attention in the integer-divider image

The native attention replay discharges the ordinary-return helper contract
used by the layer driver. Its bit-vector obligations quantify over all 262
positions, 28 layers, 16 query heads and live cache timesteps. On a valid
chronological cache, each 128-lane query uses key/value head `head / 2`.
The check follows the four-lane dot-product unroll, division by the head
scale, strict maximum, ordered sum of exponentials, in-place normalization
and all 32 packed value updates per timestep. The output starts at positive
zero. A missing latest cache record admits a guard failure.

The replay covers 28 conditional branch sites and checks stack intervals,
callee targets, loop induction, score stores, and the preserved registers
on ordinary return. It uses the checked exponential, square root, divider
and memset contracts, the established binary32 environment, the ordinary
ABI and valid disjoint buffers. It compares values under the existing NaN
convention. Its structural result concerns retired control and addresses in
bounded attention. Timing, host-visible transport and private deliveries
require separate evidence in the application experiment.
[Native attention replay](check_div_attention.py)

```sh
python3 -B proof/v3-oblivious-inference/check_div_attention.py STACK_WIPE_SERVICE INTEGER_SERVICE .tools/verus/verus-x86-linux/z3
```

### Absolute request release on the trusted Linux client

The optional `--timed-request` client sets one monotonic target one second
after its successful authentication return, before reading stdin. It
tokenizes into the fixed request and waits on that same absolute target,
including when preparation returns an error. A signal interruption
retries with the original target. The selected one-second window is a
development parameter. Stdin can block, and the scheduler can resume the
client after its target. Linux specifies both the absolute sleep and its
possible scheduling delay. [Clock semantics](https://man7.org/linux/man-pages/man3/clock_nanosleep.3p.html)

The native replay checks the clock calls and their Linux arguments, all
ordinary control paths to the protocol request, the request buffer passed
by address, and in-place overwrites of its 1,052 bytes on preparation
failure and successful protocol return. It follows the stream close,
private 16-byte reply validation, token decoding and guarded call to the
output routine. The replay checks the reply parser for all input words.
It assumes the ordinary helper ABI and the documented clock semantics.
[Release implementation](request_release.rs) · [Native replay](check_request_release.py)

For the timing projection, take a coupling with the same public history,
release target and delay from eligibility to the observed event.
Eligibility is the later of the target and preparation completion. For
every test of the event time, its absolute probability gap is at most
the coupled probability that either preparation is late. For a test
that asks whether the event occurred by a history-dependent cut, the
gap is at most the larger of the two marginal late probabilities. For
an ideal release ready at the public target, either bound reduces to
the real late probability. The checker proves these inequalities by
induction on arbitrary finite weighted paired laws and finds a differing
cut when one side is late. Applying the result to the first host-visible
packet requires the actual readiness and wake-to-wire laws, including
encryption, scheduling and partial I/O. An unbounded stdin wait can
exceed any finite window.

```sh
bash proof/v3-oblivious-inference/build.sh /tmp/v3-timed-request --integer-divider --timed-request
python3 -B proof/v3-oblivious-inference/check_request_release.py /tmp/v3-timed-request/output/target/x86_64-unknown-linux-gnu/release/nitro-client .tools/verus/verus-x86-linux/z3
```

### Timed request and stopped receipt on Nitro

The clean build reproduced the integer-divider service and the timed
client with SHA-256
`1f7e7231db1d450b60bf9b471b1e8ed3827aef4273b9097894bd8e44f99ce7fc`.
In a non-debug launch with the pinned Qwen weights, the observer measured
1,000,700,266 ns from the return of the last send forwarding the second
handshake flight to the return of the first positive read of the request
header. This measures one public prompt (`hello`) at the observer. The
client returned `Hello!` after the observer released its full stdout pipe.

The client sent the complete 36-byte framed receipt. The relay trace
records acceptance of its first 35 bytes on the VSOCK for the signed
launch CID, followed by a write-side shutdown. Replaying the claim that
all 36 were forwarded fails. The native service checks the response
writer's result, reads the four-byte receipt header and requires a
32-byte body before comparing the received words with the digest of
the retained response ciphertext. Both read loops advance by successful
socket returns, retain their cursor on interruption, and reject EOF or
terminal errors. For an ordered stream with ordinary libc and kernel
semantics, this service invocation could consume at most 35 receipt
bytes. If confirmation returned, it rejected. The service's actual
read count and return time were outside the observer's view. The
client's private delivery and the service's confirmation must therefore
have separate events in a simulator, including at adaptive stops.
[Signed transcript and stopped relay replay](timed-request-cut-fixture/replay.json) ·
[Native service reader](check_receipt_read.py)

Replay in the pinned verification environment with `scripts/env.sh` sourced.

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/replay_cut.py" VERIFY_PUBLIC_OFFER "$d/timed-request-cut-fixture" INTEGER_SERVICE .tools/verus/verus-x86-linux/z3
```

### Local receipt completion in the timed client

For an ordinary invocation on an authenticated stream with request and
response limits of 1,052 and 16 bytes, the timed client sends a 4-byte
header and a 1,081-byte request payload. It reads the entire 50-byte
framed response before calling the channel open routine. On successful
open it hashes the 46 ciphertext bytes following the header and calls
the receipt writer on the response stream. That writer sends a 4-byte
big-endian length and the 32-byte digest. Its success return gates the
client's delivered status and private record length.

For each of these five loops the native replay lifts the address, demand,
cursor update and branches into Z3. At every admissible cursor, a positive
short return advances by exactly the reported count. An interruption
retries at the same offset. Zero progress or a terminal error takes the
failure edge. Arbitrarily many retries can leave an operation pending.
A client stopped after 35 locally accepted receipt bytes has not passed
the delivery gate. The signed Nitro fixture shows why the 35-byte count
on the *forwarding* connection has a different consequence. The timed
client's reply parser and output gates still run after the local write.

This argument uses valid, disjoint buffers, ordinary ABI returns, the
authenticated channel and digest helper contracts, and ordered socket
semantics with byte counts bounded by demand. It covers the client's
own socket operations. The relay can observe different fragments and
return times. Relating those views at an arbitrary cut remains part
of the simulator proof. [Client transfer and delivery replay](check_client_receipt.py)

```sh
python3 -B proof/v3-oblivious-inference/check_client_receipt.py TIMED_CLIENT .tools/verus/verus-x86-linux/z3
```

### Peer observations and adaptive receipt polls

The client's header and payload writes are sequential. Bytes admitted
by a pending send can reach the peer before the client receives the
return count. For a single ordered stream after response forwarding,
the following are the exact possible cumulative counts of **returned
client send bytes** in the asynchronous byte-stream model. Here `n`
counts receipt bytes read on the peer's client-facing connection.

| Peer observation | Possible client count |
| --- | --- |
| 0 through 4 bytes, before observed EOF | 0 through 36 |
| 5 through 36 bytes, before observed EOF | 4 through 36 |
| Orderly EOF after reading n bytes | n |

A fifth byte requires the client to have finished the four-byte header
write. The peer can receive even the last digest byte while the client's
payload send is pending. At orderly EOF, ordinary close has completed and
the peer has drained the stream. The argument assumes one writer, no
external shutdown, no reset or discarded queued bytes, bounded positive
send counts, and the same addressed socket throughout. The model explores
15,601 reachable states and verifies both endpoints and every intermediate
count for all 74 prefix/EOF combinations. Reachability allows arbitrary
delays and fragmentation. It supplies possible states, without assigning
a probability or asserting their feasibility at any particular timestamp.

The signed run contains reads of 4 and 32 receipt bytes followed by EOF.
Its full receipt establishes completion of the writer at EOF under the
stated assumptions. Private delivery can still be pending at that cut.
The trusted client's full stdout pipe supplies a separate observation of
this behavior for the fixture. The replay computes cursor ranges using
only bytes observed by the indicated return. [Cursor model](receipt_cursor.py) ·
[Signed stopped run](timed-request-cut-fixture/replay.json)

For **one addressed monotone completion event**, fix a public upper bound
`B` on the number of ambiguous polls before the experiment stops. This
can be writer completion or private delivery, provided each public
classification is sound for the event being tested. A complete receipt
at orderly EOF gives a definite answer about writer completion and an
ambiguous answer about private delivery. The executable predictor takes
an independent uniform ticket from 0 through B at initialization. It
triggers on a definite completion or on the ticket's numbered ambiguous
poll, whichever happens first. Ticket zero skips all ambiguous polls.
It triggers at most once.

For every covered stopped reference history, at least one of the B+1
tickets reproduces every completion answer. Verus checks the witness,
the finite weighted count, and adaptive policies that select their next
poll or stop using their own previous answers. With common reference
tapes independent of the ticket, this yields **agreement probability at
least 1/(B+1)** and a distinguishing-advantage upper bound of **B/(B+1)**
for that completion-bit projection. The bound applies to all cuts
together, so it does not incur a separate charge at each poll. The
floor for exact path prediction is sharp with only these assumptions.
If all B polls are ambiguous, B+1 different first-completion positions
(including no completion) have the same public view. A fixed predictor
tape matches at most one. Uniformly weighting those positions gives the
matching upper bound for this prediction task. The advantage conclusion
uses only the agreement lower bound. The argument requires a common
public policy and observations on matching histories. Pricing differences in elapsed time, ciphertexts, transport
behavior, the recipient and private output bytes remains necessary for
the application bound. [Predictor and proof](receipt_poll.rs)

```sh
python3 -B proof/v3-oblivious-inference/receipt_cursor.py
source scripts/env.sh
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent proof/v3-oblivious-inference/receipt_poll.rs
```

### Private output prefixes in the timed client

For a successfully decoded V3 record let A be the private answer. Under
ordinary file-helper semantics, accurate write counts, and a retained
private destination with no other writer, each accepted write appends the
next bytes of A. The bytes from this answer observed by an ordered reader
at any stop therefore form a prefix of A of length at most 256. A write
can block after the socket has closed, and a reader can consume fewer bytes
than the writer has supplied. The byte count determines neither timestamp.

The bound accounts for malformed UTF-8 spanning tokens. Reserve three bytes
whenever a scalar is pending. For each consumed ASCII byte the emitted bytes
plus the change in reserve total at most one. For each other byte the total
is at most three. Scanning every pinned piece gives a cost of at most 128
except for the piece containing 16 em dashes. From every valid pending
state, the first dash settles the incoming reserve and emits its three bytes.
Each subsequent dash starts and ends with an empty state. Finishing the
second token spends at most the remaining reserve. Token 56940 consists of
128 spaces. Repeating it gives a valid two-token record with exactly 256
decoded bytes. Whether an admitted Qwen prompt generates that record is open.

The checker replays the existing receiver and native text proofs. It compares
482 instruction sites across the two pinned clients' token push, decode, and
stdout release routines, including their branch destinations, tokenizer
arrays, jump tables and helper bindings. The comparison abstracts source
locations on excluded panic paths and assumes ordinary behavior of the timed
client's linked file helpers. The native byte replay checks all 4,518,912
transitions and the em dash from each of the 17,652 valid pending states.

```sh
python3 -B proof/v3-oblivious-inference/check_timed_text.py REPLY_CLOSE_CLIENT TIMED_REQUEST_CLIENT .tools/verus/verus-x86-linux/z3
```

### Adaptive private byte reads

For the single retained destination consider an observer that sees the bytes
from each read, chooses its next capacity from its previous reads, and can
stop early. An empty byte observation can represent a poll with no available
bytes. The protected endpoint has the same genuine record in both executions.
Only this endpoint sees the record. The predictor supplies a quota or an
availability decision using its own tape and authorized public evidence.

| Private output behavior | Probability of matching all observed bytes through the stop |
| --- | --- |
| Ordered short transfers with at most P read polls | At least 1 / binom(P + 256, P) |
| One atomic write, at most B ambiguous polls, ordinary reads consuming the smaller of requested and available bytes | At least 1 / (B + 1) |

For arbitrary short transfers the predictor can sample a cumulative byte quota
for each poll before seeing the answer. Interleaving P poll steps with 256
single-byte quota increments gives binom(P + 256, P) equiprobable tickets.
Unused increments go after the last poll. Verus proves that every legal
stopped path of returned byte counts has a matching ticket and that the
protected read operation enforces both the actual record length and the
requested capacity. Matching the counts also matches the contents, so the
observer following its own history chooses the same next read or stop.
[Quota and private read proof](private_prefix.rs)

For the atomic write, once the bytes have entered the pipe they remain
available until consumed. Guessing this one availability transition suffices
for every subsequent byte read. Verus checks the composed histories with the
earlier completion predictor. Draw the ticket independently of the other
execution tapes. Every reference history with sound classifications has at
least one matching ticket, hence the stated probability after averaging over
those tapes. A predictor without any usable public evidence can classify
every poll as ambiguous. Evidence computed using the observer's private
bytes requires a separately authorized public disclosure. A test of these
byte histories has advantage at most one minus its agreement floor.
[Pipe availability proof](private_pipe_poll.rs)

The timed client offers the entire decoded answer on its first stdout write.
On Linux a write of at most PIPE_BUF bytes to a blocking byte-stream pipe
is atomic under ordinary operation. The local replay found PIPE_BUF = 4,096
and capacity = 65,536. It checked every answer length and first read capacity
from 0 through 256, as well as full-pipe refusal of all 256 nonempty write
sizes in nonblocking mode. This supports the ordinary single-reader pipe
case. Pending-call timing, EOF/error distinctions, and other recipients
require separate observations in the full experiment. The ideal application
also needs to supply the authorized record to the protected endpoint at the
corresponding cut. [Linux pipe semantics](https://man7.org/linux/man-pages/man7/pipe.7.html) ·
[Local kernel replay](check_private_pipe.py)

```sh
source scripts/env.sh
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent proof/v3-oblivious-inference/private_prefix.rs
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent proof/v3-oblivious-inference/private_pipe_poll.rs
python3 -B proof/v3-oblivious-inference/check_private_pipe.py
```

### Service response release on the guest clock

The optional `--timed-response` service arms a guest-monotonic target 180
seconds after its final read of the 1,085-byte framed request. The anchor
therefore follows even a fragmented or delayed request. The fixed-size
response is encrypted before the writer asks the gate to open. Each header
and payload write passes through that gate. On ordinary returns after a full
request, a refusal also waits before returning to the socket owner. A
truncated request never arms the gate. The new executable is paired with
the previously measured timed-request client. Building the overlay also
produces a distinct client binary; the fixture uses the prior pinned client.

The ELF checker follows both writer loops, the last-read counter, the
checked addition of 180 seconds, and the wait loop that re-reads the clock
after sleep. Under ordinary Rust time-helper, ABI and kernel behavior,
successful writes on an armed stream have a guest-clock lower bound.
The service can resume late. The 180-second choice is a development setting
above the preceding fixture's observed inference interval. A host that can
delay execution has no corresponding finite upper bound. If the observer
can see the transition from computing to sleeping, that observation has
its own timing cost.

For a by-time test at cut T, place both targets and observed returns on a
common time axis. Suppose both computations finish by their targets and
the two target-plus-dispatch times differ by at most J. Z3 checks that a
different response-presence bit requires T to be in the interval from the
first target-plus-dispatch time minus J (inclusive) to that time plus J
(exclusive). Cuts earlier than both targets see neither response. Applying
the bound requires the probability of a late computation, excessive clock
or dispatch differences, and cuts inside the interval. An adaptive observer
can concentrate its cuts near the target.

[Gate implementation](response_release.rs) · [Native and timing checks](check_response_release.py)

```sh
d=proof/v3-oblivious-inference
bash "$d/build.sh" /tmp/v3-gated --integer-divider --timed-request --timed-response
python3 -B "$d/check_response_release.py" /tmp/v3-gated/output/target/x86_64-unknown-linux-musl/release/nitro-service .tools/verus/verus-x86-linux/z3
```

The non-debug Nitro fixture returned `Hello!` for `hello`. The elapsed
observer time from the last request-forward return to the first response
read return was 179.997790773 seconds. Measuring from *before* the final
request send instead gives 179.997853195 seconds. On the ordinary causal
path this wider host interval contains the guest's final read, its timer
sample, and its first reply write. With the checked gate and guest clock
semantics, the 180 guest seconds exceeded even this enclosing host interval
by at least 2.146805 milliseconds. This rules out using exact equality of
guest and observer elapsed time for this fixture. It gives a lower bound on
the discrepancy in one run. An upper bound for other runs and a law for
wake-to-network delay remain open. The attestation authenticates the image;
the trusted observer supplies the host brackets. The capture used the
verified timed client, the host restored its huge-page count, and no
enclave remained after cleanup.
[Image and payload replay](timed-response-fixture/image-replay.json) ·
[Attestation, control checks and observed intervals](timed-response-fixture/replay.json) ·
[Launch and cleanup](timed-response-fixture/result.json)

### Decoder in the response-gated service

The integer-divider and response-gated ELFs have 15 common inference symbols,
covering 3,541 distinct instruction sites. The comparison checks each operation,
operand, instruction length, local branch destination and external call binding.
It compares scalar constants, all 262,144 rotary words, pointer-referenced
Rust source locations, and the linked copy and fill bodies. Static references
have a consistent one-to-one address correspondence across the two layouts.
The three external Rust panic routines keep their original entry contracts.
On ordinary paths with the predecessor's valid layout, floating-point, ABI
and memory assumptions, the decoder's checked arithmetic and architectural
access schedule therefore carry over to the service used in the 180-second
fixture. This includes generator control, grouped attention and the integer
divider. The comparison makes no claim about equality of elapsed cycles.

The compiler inlined the old evaluator into the new producer handler. The
checker follows the ordinary fixed-width handler from its length guard through
request decode, generation, wiping 1,044 bytes of token IDs, the zero-timeout
cancellation poll, and encoding the 16-byte result. The handler also copies
the 1,052-byte request into its stack frame and stages the 16-byte encoded
reply there. It returns without overwriting those two local copies. The
source-level clears do not establish native erasure of that frame.
[Native comparison and inlined handler](compare_response_decoder.py)

```sh
python3 -B proof/v3-oblivious-inference/compare_response_decoder.py INTEGER_SERVICE RESPONSE_GATED_SERVICE
```

### Borrowed request and reply records

The optional `--borrowed-records` overlay accepts the existing request and
response slices directly after checking their lengths. The earlier handler
allocated a second 1,052-byte request and a second 16-byte encoded response
on its stack. In the successor's emitted service the parser reads at offset
9 in the channel's request record and the encoder writes at offset 10 in the
channel's response record. The width checks still reject invalid dimensions.
The token-ID workspace occupies 1,044 bytes and passes through its fixed-size
zero-fill before parsing and after generation. The generator still produces
a private intermediate result. This proof concerns the two serialized record
copies and the ID workspace.

Verus checked 442 inference bodies, 706 boundary bodies and two producer
bodies, including the genuine-answer contract at the slice interface.
The linked ELF replay checks the direct pointers and extents at the calls
and the 13 parser and 16 encoder branch sites at the admitted widths.
The two clock routines and the guard on each response write were checked
again. Nine inference routines retain all 1,568 of their predecessor's
instruction sites, including grouped attention, matrix-vector multiplication,
embedding lookup and integer division. The compiler changed the generator,
decoder step and normalization bodies. Their whole native numerical and
architectural proofs still require requalification for this image.
[Source overlay](borrowed-records.patch) · [Linked service checks](check_borrowed_records.py)

```sh
d=proof/v3-oblivious-inference
bash "$d/verify_producer.sh" --integer-divider --timed-response --borrowed-records
bash "$d/build.sh" /tmp/v3-borrowed-service --integer-divider --timed-request --timed-response --borrowed-records
python3 -B "$d/check_borrowed_records.py" RESPONSE_GATED_SERVICE /tmp/v3-borrowed-service/output/target/x86_64-unknown-linux-musl/release/nitro-service .tools/verus/verus-x86-linux/z3
```

A fresh non-debug Nitro run with the pinned timed-request client and Qwen
weights returned `Hello!` for `hello`. The host interval enclosing the
guest's read, timer sample and first write was 179.997805413 seconds. The
180-second guest wait thus exceeded that interval by at least 2.194587 ms
on this run. The verifier accepted the signed offer and rejected the changed
nonce and signature controls. The host restored its huge-page allocation and
enclave inventory.
[Image replay](borrowed-records-fixture/image-replay.json) ·
[Transcript and timing](borrowed-records-fixture/replay.json) ·
[Hardware run and cleanup](borrowed-records-fixture/result.json)

### Borrowed-record generator and normalization

The rebuilt generator matches all 260 normalized instruction sites in the
previously checked stack-wipe generator. The check resolves the decoder call
and compares the linked memset primitive. A separate flow check covers 128
sites in the rebuilt round loop. Under the decoder-step contract, the loop
executes 262 calls, feeds back the first genuine prediction when required
and selects the reference reply even when padding continues. The native
BF16 normalization check covers the four-word accumulation order, epsilon,
division and square-root calls, weight addressing and output stores at both
public widths (128 and 1024). It assumes valid input, output and BF16 weight
buffers of the specified width. The decoder replay below checks the ordinary
step contract. The session replay also follows the successful constructor call with capacity 263,
its copied decoder and logits descriptor, and the native floating-point
environment check through the call to serve the model. It tracks the
constructed producer pointer through the protocol and handler to the
generator argument.

```sh
python3 -B "$d/check_borrowed_generator.py" STACK_WIPE_SERVICE BORROWED_SERVICE .tools/verus/verus-x86-linux/z3
```

### Borrowed decoder entry and Q/K/V projections

On the admitted route the token is in range, the logits buffer has 151936
entries, the round position is below capacity and the weights have the BF16
tag and expected extent. The native caller passes the token to the checked
embedding scan, which initializes 4096 output bytes and visits all
155582464 BF16 elements. Its address sequence is independent of the token.
After this call the verifier follows position setup for all 262 rounds and
compares the entire linked rotary table with the source coefficients.

At each of the 28 layer indices, given the public loop-entry state, native
dispatch reaches normalization and the query, key and value projections
with the expected dimensions, weight ranges and activation addresses. The
next descriptor selects that layer's query-head normalization weights.

The verifier follows the live frame and rotary row into all 16 query and
eight key heads for each of the 7,336 position–layer pairs. At every head
it checks the normalization arguments and the 128 resulting rotary words
as expressions over private activations. It compares the read and write
addresses and their multiplicities, and tracks branch and address operands
using public state. These checks use the normalization and memset contracts.

The 156 normalized instruction sites of the linked cache append match the
stack-wipe image. The replay checks chronological staging and commit, the
8,192-byte wipe on ordinary return, and the layer, position, buffer and
length arguments passed to attention. The previously checked grouped
attention body and its numerical helpers carry over through the gated and
borrowed ELF comparisons. On success the driver follows both residual
additions, the 3,072-lane SiLU gate, each layer back edge and the final
tied vocabulary projection. The 28 resulting hidden-state and cache
expressions agree with the source recurrence. A bit-vector check covers
canonicalization for any binary32 logit, followed by the native success
return after all 151,936 words.

This result assumes admitted inputs, the checked BF16 layout and active
cache, valid disjoint storage, the ordinary x86-64 ABI and the documented
floating-point environment. It supplies the ordinary decoder-step result
used by the padded generator. Host-visible instruction latency, interrupted
cleanup, transport, scheduling and addressed delivery remain separate
obligations in the full experiment.

```sh
python3 -B "$d/check_borrowed_entry.py" STACK_WIPE_SERVICE BORROWED_SERVICE .tools/verus/verus-x86-linux/z3
```

### Cancellation sampling and the response deadline

In the borrowed-records ELF the admitted handler returns from generation at
`0x12562`, clears the ID array and calls the zero-timeout poll at `0x12596`.
A negative syscall result or a returned bit in `0x2038` clears the poll's
contribution to reply validity. The handler encodes the result at `0x125ca`
and calls the response routine at `0x126c5`. The first response write waits
for the 180-second guest deadline. Consequently, two executions can both be
ready before the deadline and sample different cancellation states.
[Handler and gate replay](check_borrowed_records.py)

The stopped-trace proof compares a joint projection consisting of the
timestamp of the first observed response and the poll acceptance bit once
available to a private observer. This bit is an auxiliary input to the
genuine reply and is meaningful even when another validity check suppresses
the result. Each coupled execution supplies its host-time gate target,
readiness, nonnegative wake and transport delay, syscall-error flag, poll
sample cut and private-status availability cut (possibly absent). The
first response may also be absent. For a response that occurs, the
arrival model is `max(target, ready) + delay`. The gate's guest timestamp
requires a host-clock mapping to supply the target.

For a common addressed transport-event history and a persistent close,
with successful poll syscalls, the poll decisions differ exactly when the
close takes effect strictly after the earlier sample and at or before the
later sample. For general events, constancy of the masked event predicate
between the samples suffices. At each query the proof charges a ticket if

- only one response is visible or both are visible with different timestamps,
- the private status is available in exactly one execution, or
- both private statuses are available and either the syscall-error flags
  differ or the masked transport predicate varies across the sample interval.

The policy may choose its next cut or stop using its entire observed
history. For any Boolean test of this projection, the acceptance-probability
gap is at most the total mass of tickets charged at least once divided by
the total positive coupling mass. It counts each ticket once even when the
policy keeps polling. The two marginals must be the actual laws for the
comparison. A simulator must separately implement its arm using permitted
observations. The current hardware fixture records a response interval but
does not locate the internal cancellation sample or determine the joint
mass. An absent first response is covered as a pending observation at a
cut. Distinct EOF and error observations, later partial transfers and the
delivered byte sequence require further coverage.
[Adaptive timing and cancellation proof](poll_release.rs)

```sh
source scripts/env.sh
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent proof/v3-oblivious-inference/poll_release.rs
```

### Shared guest deadline for cancellation and response

The optional `--timed-poll` profile arms a session-local deadline on the
last read of the 1,085-byte framed request. The handler runs the padded
decoder, wipes the token array and waits for that deadline before sampling
the socket. It still uses the zero-timeout poll and the existing event
mask. The response writer waits on the same deadline. The guest can
sample after the deadline if the computation overruns or the scheduler
delays it. An unavailable deadline suppresses the poll and its successful
status. Partial request reads leave the timer unarmed.

The linked ELF uses one stack-resident deadline for the stream and the
producer callback. The verifier follows both pointers, checks the
180-second checked addition and monotonic-clock wait loop, and requires
a successful wait on every ordinary handler path reaching the poll. It
also checks the guards on header and payload writes. All 4,011 distinct
inference instruction sites match the borrowed-records predecessor after
relocation, including branch destinations, the rotary table, linked
constants, copy and fill primitives. The staged source replay passed 442
inference, 706 boundary and two producer obligations.
[Native verifier](check_timed_poll.py) · [Service overlay](timed-poll.patch)

When both decoders are ready by their targets, the poll sample times in
the host model reduce to the mapped targets plus their dispatch delays.
For a common persistent close and successful poll syscalls, a difference
requires the close to take effect inside the interval between the samples.
If the mapped targets plus dispatch delays agree, the decisions agree.
The machine-checked result uses explicit bounds on those times. The
guest clock alone supplies no such host bound.
[Conditional timing result](poll_release.rs)

The non-debug session with the previously pinned timed-request client
returned `Hello!` for `hello`. Signed-offer and receipt replay passed.
The host interval enclosing the full guest wait was 179.997710121 seconds,
which leaves a guest-minus-host difference of at least 2.289879 ms on
this run. The observer did not timestamp the internal poll. The host
restored its original enclave inventory and huge-page allocation.
[Image](timed-poll-fixture/image-replay.json) ·
[Attestation and timing](timed-poll-fixture/replay.json) ·
[Launch and cleanup](timed-poll-fixture/result.json)

```sh
d=proof/v3-oblivious-inference
bash "$d/build.sh" /tmp/v3-poll-service --integer-divider --timed-request --timed-response --borrowed-records --timed-poll
python3 -B "$d/check_timed_poll.py" BORROWED_SERVICE /tmp/v3-poll-service/output/target/x86_64-unknown-linux-musl/release/nitro-service
python3 -B "$d/replay_session.py" PINNED_VERIFIER "$d/timed-poll-fixture"
```

### Inferring a poll interval from a completed run

The timed-poll fixture brackets the internal poll between the start of the
last request send and the return of the first positive response read. The
relay's monotonic timestamps are 2,125,393,820 and 182,123,103,941 ns from
its local origin. The native gate guarantees at least 180 guest seconds
from arming to sampling cancellation. Thus a pure multiplicative upper
bound on guest elapsed time divided by host elapsed time must allow at
least 180,000,000,000 / 179,997,710,121 on this run, about 12.722 ppm
above unity. This is a lower bound on any admissible cap.

For a proposed envelope `guest_elapsed <= r * host_elapsed + A`, let
`m = ceil(max(0, 180,000,000,000 - A) / r)`, in host nanoseconds.
The interval for the poll is [send start + m, response return]. An empty
interval rejects the proposed envelope for this fixture. The proof also
bounds the sum of the pre-arm and post-poll host delays by the interval
width. Every integer point inside the interval satisfies the timing
inequalities for some arm time, so narrowing it further requires evidence.
The proof permits a computation overrun. It uses the upper envelope over
the actual arm-to-poll interval and requires no common clock origin.

| Assumed maximum guest rate excess, additive allowance zero | Host interval width for this poll | Maximum guest lateness past target |
| --- | ---: | ---: |
| 12 ppm | Inconsistent | — |
| 13 ppm | 50,090 ns | 50,091 ns |
| 20 ppm | 1,310,049 ns | 1,310,075 ns |
| 100 ppm | 15,708,321 ns | 15,709,892 ns |

These are retrospective sensitivity calculations. The replay uses the
observer's committed socket brackets and accepts the signed offer under
the pinned timed-poll policy. The observer supplies the timestamp evidence.
For two coupled completed runs with such brackets and successful polls,
the proof also restricts the region in which a persistent close could give
different cancellation decisions. Evaluating that region still requires
the coupled transport law, including when a response never arrives.
[Verifier](poll_release.rs) · [Fixture calculation](timed-poll-fixture/replay.json)

AWS documents an EC2-instance clock accuracy mechanism using ClockBound
and, where available, an ENA-provided hardware-clock error bound. The
enclave runs its own kernel. Applying an instance accuracy estimate here
requires a separate mapping to the enclave's monotonic clock throughout
the interval. The fixture contains no certified value for that mapping.
[AWS EC2 timestamp comparison](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/compare-timestamps-with-clockbound.html) ·
[Nitro Enclaves user guide](https://docs.aws.amazon.com/pdfs/enclaves/latest/user/enclaves-user.pdf#page=20)

### Stopped receipt on the shared-deadline image

A second non-debug timed-poll launch used the public prompt `hello`.
The client produced `Hello!` after it sent a 36-byte framed receipt.
The signed module identity matched the launch addressed by the relay.
The relay's VSOCK accepted 35 receipt bytes before write-side shutdown.
The replay rejects the alternative claim that all 36 reached that stream.
[Transcript and relay replay](timed-poll-cut-fixture/replay.json)

On ordinary execution with the response stream open, the native reader
requests the remaining length at each iteration. A positive read advances
the cursor by the count returned. Interruption preserves the cursor, and
EOF or terminal error ends the read unsuccessfully. Confirmation requires
four header bytes and 32 digest bytes on that connection. Under ordered
socket semantics the addressed service could never confirm this receipt,
even though private output eventually reached the client. The actual guest
read count and its return time remain unobserved.
[Native receipt proof](check_timed_receipt.py)

In the relay's monotonic time, local client receipt completion lies between
the start of the final positive response send to the client and the return
of orderly EOF after all 36 receipt bytes. A send can make bytes visible
before returning. This bracket spans 398,766 ns in the original completed
fixture and 424,950 ns in the stopped fixture. Both bounds use the native
client's ordering and the ordered-stream assumptions of the cursor proof.
They apply retrospectively to these runs. A simulator still needs to
account for observations made while the local write is pending.
[Completed fixture](timed-poll-fixture/replay.json) · [Stopped fixture](timed-poll-cut-fixture/replay.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/replay_cut.py" PINNED_VERIFIER "$d/timed-poll-cut-fixture" TIMED_POLL_SERVICE .tools/verus/verus-x86-linux/z3
```

### Joint prediction of local receipt and private output

For one successful client path, local receipt completion precedes private
output availability. An observer at a cut can see one of three cumulative
states: writing, written with output pending, or output available. Availability
here means the private output has become available at least once. For a
failed or stopped exchange either event can stay pending through the budget.
Remote service confirmation is a separate event and has no role in this order.

For a budget of B adaptive observations, sample two ordered indices uniformly
from the pairs 0 ≤ w ≤ a ≤ B. Predict local completion from index w onward
and private availability from index a onward. Index B represents an event
unseen during the budget. Every monotone reference history has a matching
pair, including histories where both events occur between the same two
observations. Up to the first difference, an adaptive observer chooses the
same next action on the predicted history as on the reference history.

There are N = (B+1)(B+2)/2 pairs. A ticket drawn independently of the
reference tape therefore matches the entire joint history with probability
at least 1/N. This gives a coupling mismatch charge of at most 1 − 1/N for
these two statuses, conditional on the remaining observations being coupled
through matching prefixes. For two observations the charge is at most 5/6.
The match floor is sharp for blind prediction when all N histories share
the same side information and the observer takes all B observations: each
predictor tape can match at most one of the N distinct histories. This
sharpness statement concerns the abstract model. Reached prefixes on a
specific deployment may provide more information.

The verifier checks adaptive replay, the ticket count and bijection, and
the executable binary-search decoder for a 32-bit poll budget. The sampler
must supply a uniform ticket. Deployment still needs to connect the two
abstract status events to the permitted ideal delivery interface and couple
the other observed events, including timestamps and partial reads.
[Joint predictor and proof](receipt_delivery.rs)

```sh
source scripts/env.sh
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent proof/v3-oblivious-inference/receipt_delivery.rs
```

### Scheduling the inherited addressed ideal poll

The simulator can choose when to enable a poll on a registered socket. Its
decision uses the public observation index, the address and a ticket fixed
beforehand. The functionality calls the inherited addressed receipt poll
with the protected writer's genuine completion bit. Delivery requires both
that bit and an entry queued for the same socket, context and attempt.
The poll consumes the entry once and privately returns its stored bytes to
the registered attempt and context. Its public return is unit. The counter
advances on every command, including a poll on another address.

Fix one owner, the other observations and the environment tape. Compare
this scheduler with a reference that polls the same queue when the owner's
private output becomes available. Each arm chooses its next command on its
own return history. If the reference stages are monotone and the protected
writer is complete whenever the reference would consume a queued entry,
some ordered ticket pair reproduces all addressed replies and the final
queue through the adaptive stop. The readiness premise applies only at
such a consumption. This comparison starts with the same protected queue
in both arms and models a delivery-only suffix.

For these private replies alone, only the availability index affects any
return. A uniform independent ticket from 0 through B therefore matches
the entire return history with probability at least 1/(B+1). At two polls
this is 1/3. If a separate channel also reveals writer completion, the
two-index calculation still applies to the joint stages. Establishing
the shared queue, writer readiness in the coupled execution, and the
conditional law of other observations remains necessary for deployment.
[Scheduled ideal poll](addressed_delivery.rs) · [Verifier](check_addressed_delivery.py)

The checker stages the existing ideal game and its original receipt poll.
Verus verified 73 obligations. Removing either the protected completion
check or the owner check made the authorization proof fail.

```sh
source scripts/env.sh
python3 -B proof/v3-oblivious-inference/check_addressed_delivery.py
```

### Producing the protected delivery record

For a fresh registered address, the queue proof starts before response
publication. It invokes the same bounded Qwen evaluator as the producer.
Given the same model weights, request bytes and cancellation decision, two
genuine evaluations agree on all four big-endian words and therefore on all
16 response bytes. This includes EOS and the count-zero failure encoding.

The protected submission applies the tokenizer's text model with special
tokens skipped and the client's 1,024-byte capacity. Its relation to a
successful native-client path uses the checked reply parser and tokenizer
contracts. A successful publication with rendered text inserts that text
under the registered address. A published failure consumes the one-use
address with no text entry. Suppression leaves the queue unchanged.
Private rendering, status and output length leave the simulator's saved
state and this activation's public return unchanged.

Starting from a common coherent pre-publication state, the two arms now
derive equal queues from independently produced replies. The prior
1/(B+1) match floor for private delivery histories applies when publication
agrees and the protected writer is ready at reached deliveries. Coupling
the publication event and cancellation decision with actual transfer times
remains open. This theorem covers successful private text and its absence.
Error-channel output, partial output writes and their timing still need
their own observations in the application comparison.
[Publication and delivery theorem](queue_publication.rs)

The producer verification command checks the composed proof against fresh
inference exports, and rejects mutations that queue raw token records or
ignore publication failure.

```sh
bash proof/v3-oblivious-inference/verify_producer.sh --integer-divider --timed-request --timed-response --borrowed-records --timed-poll
```

### Exact private-delivery probability at a stopped history

The simulator draws one uniform threshold from 0 through B and permits
the protected poll at that index and later. Fix the other tapes. Follow
the observer's commands on a history of empty private replies until the
reference first delivers or stops. An ideal poll is eligible when it
addresses the owner, the protected writer is ready and the ideal queue
contains the record. The simulator does not receive that eligibility bit.

* If the reference first delivers at index j, a matching ticket must be
  greater than the last earlier eligible index and at most j. At j the
  ideal must be eligible and its record must equal the reference record.
  If either check fails the interval is empty.
* If the reference stops without delivery, every ticket greater than the
  last eligible index matches, including ticket B. In both cases the first
  possible ticket is zero when there was no earlier eligible index.

The interval size divided by B+1 is the **exact** match probability for
this private transcript. After matching a delivery both queues have spent
their entry. The observer can use the delivered bytes to choose further
commands or stop. A first difference in a returned row remains visible at
every later cut of that history. The theorem permits distinct queues,
different publication and cancellation decisions, arbitrary writer
readiness and early stops. For independent genuine replies to the same
bounded Qwen request and weights, any two present published entries have
equal text: cancellation produces the count-zero record, and both
successful evaluations agree on all four words.

In a checked four-poll example the owner is addressed at indices 0, 2
and 3. The ideal writer is ready throughout and the reference delivers at
2. Tickets 1 and 2 match, giving 2/5. This illustrates why observing a
writer late, or polling a different socket, matters to the bound.

For a test of the public transcript and all private returns, the verified
acceptance gap is bounded by the fraction of tickets outside the interval
or having unequal public observations. These failures can be correlated.
A deployment bound needs a coupling with the correct marginal execution
laws, including the actual public observations and reached commands in
this model. No hardware distribution is inferred by counting tickets.
[Interval, exact count and joint test](delivery_window.rs) · [Independent publication outcomes](queue_publication.rs)

### Adaptive joint public and private observations

The delivery bound also applies inside the inherited joint environment.
At each round the environment sees its entire history and can stop, choose
a private port, or signal the host. The host gets its public history and
the signal. Each arm executes the selected host action on its own state and
tape, produces a public return, and performs the addressed private poll.
A public return may include a timestamp, a partial socket return or an
error. The right arm uses one threshold ticket throughout.

Fix both tapes and initial states. At each reference round, compare its
whole observed row with the ideal poll enabled and withheld. If only the
enabled row matches, the ticket must be at most the current index. If only
the withheld row matches, it must be greater. If neither matches the
interval is empty. If both match, the ideal successor states coincide:
the public backend has made the same transition and the receipt queue
can consume an entry only when it emits a private reply. Intersect these
constraints through the actual adaptive stop, including public observations
after private delivery. The resulting integer interval contains exactly
the tickets for which independent executions have identical joint histories.

For a finite weighted coupling of tapes and initial states, with B rounds
and one independent uniform ticket, let M be the weighted sum of interval
sizes and W the total setup weight. For W positive, every stopped Boolean
test has acceptance gap at most 1 − M/((B+1)W). A checked three-round
example uses the first public return to select the private port, then
signals receipt of its answer to the host. Two of four tickets match when
the final public response agrees. A different final public response leaves
zero matching tickets.

The transport backend receives its state, host action and coin. Its
transition and protected readiness on a shared prefix must be independent
of the hidden threshold. Feedback through observed replies and later
commands is allowed. To evaluate M for the release, the two backends and
the setup coupling must reproduce the actual initial states, observations
and marginal execution laws. The three-round example supplies no deployment
frequency. [Joint game proof and checked example](adaptive_delivery.rs)

### Hardware bracket for private pipe availability

A fresh non-debug timed-poll launch ran the approved `hello` exchange and
returned `Hello!`. The observer had filled the 65,536-byte stdout pipe
before starting the client. It checked that the pipe was still full at
socket EOF and recovered the original filler bytes. After draining them,
it waited for readability and measured six queued bytes before reading
the answer. The measured atomic write limit was 4,096 bytes. Under ordinary
single-reader pipe semantics the six-byte answer became available in one
write. Its availability was pending at every socket return through EOF.

| Event | Earliest observer time (ns) | Latest observer time (ns) |
| --- | ---: | ---: |
| Local client receipt completion | 182,376,577,536 | 182,377,002,727 |
| All six answer bytes available in the pipe | 182,377,026,210 | 182,377,303,962 |

Thus between 23,483 and 726,426 ns elapsed from local receipt completion
to answer availability. The upper endpoint uses the positive byte-count
probe. Readability alone can also indicate EOF. The signed offer binds the
service profile; the observer supplies the socket and pipe timestamps.
[Run and measurements](timed-poll-pipe-fixture/replay.json) · [Pipe observer](blocked_output.py)

Consider hypothetical addressed status polls at each socket return from
the final response forward through EOF and once more at the positive byte
probe. There are six such cuts on this trace. With the same queued record
and same public returns, an ideal writer eligible at EOF and at the last
cut matches on exactly one of seven uniform thresholds, regardless of its
earlier readiness. Alternatively, a scheduler with access to the designated
peer's EOF can withhold the ideal poll through that return and enable it on
the next cut. On this schedule six of seven thresholds match; threshold
zero matches deterministically. Neither calculation uses the private byte
count as an input to the scheduler. The actual observer measured the pipe
at EOF and after the drain. The other private polls are counterfactual.

This replay uses the fixture's full pipe and a common public tape. With a
different pipe or a delayed peer EOF observation, private output may already
be available at an earlier cut. Establishing the coupling probability on
such schedules remains necessary for the release.
[Verified threshold interval](adaptive_delivery.rs)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/replay_session.py" PINNED_VERIFIER "$d/timed-poll-pipe-fixture" --require-private-pipe
```

### Private output before the peer observes EOF

The observer can leave the output pipe empty, finish forwarding the receipt,
read the private answer, and only then issue the socket read that observes
EOF. The six-byte read returned 1,647 ns before the EOF call began and
3,379 ns before that call returned. The native client has already closed its socket by the time it writes
the answer. Peer observation of that close can occur later. The replay
checks the answer bytes and brackets the private read between the last
receipt-forward return and the start of the designated socket's EOF read.
[Captured session](timed-poll-read-first-fixture/replay.json)

A Verus theorem covers every policy that enables the modeled ideal writer
only after the designated peer has observed EOF. On any host and environment
tapes, an addressed private return strictly before that observation is
impossible for this policy. A test that accepts on such a return therefore
has an acceptance gap equal to its real probability for this candidate.
The hardware run exhibits the event under an intentionally chosen schedule;
it does not estimate its probability across deployment schedules.

There is also a sharp bound for uncertainty about two specific output
schedules. Suppose the observer polls the registered owner before EOF and
again after EOF. The protected writer can supply the same genuine record
at either poll. The public rows and information available to the simulator
at the first poll are common. If the source can first deliver at either
poll, a fair choice between immediate permission and waiting for EOF
reproduces the complete history with probability 1/2 on either schedule.
Any fixed predictor tape gives only one first private row, so its first
reply cannot match both schedules. Averaging shows that no distribution
over such tapes guarantees more than 1/2 in the worse case. This result
assumes eventual delivery by the second poll, along with matching public
observations. [Policy, order invariant and two-schedule proof](eof_delivery.rs)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/session.py" launch --read-before-eof TIMED_POLL_BUNDLE TIMED_CLIENT OUTPUT_DIR
python3 -B "$d/replay_session.py" PINNED_VERIFIER "$d/timed-poll-read-first-fixture" --require-read-before-eof
```

### Addressed receipt handoff to a retained output pipe

A protected recipient can take custody of its genuine record as soon as the
addressed receipt writer finishes. The pipe adapter consumes that queue
entry once and holds the bytes across backpressure. On an admitted atomic
write it appends the whole answer behind any existing pipe contents. This
gives a sufficient condition for dispensing with a timing guess at the
recipient: both arms may finish their receipt writes at different times
while output is blocked, provided both have the same record by the same
admitted write. Earlier reads see the existing pipe contents. At admission
the two endpoint states coincide, including the consumed receipt entry.
The argument also permits one handoff to occur at admission itself.

For private nonblocking reads, the formal return distinguishes bytes, a
zero-length read, EOF on a positive demand, and an empty open pipe
(EAGAIN). A close can remain hidden behind unread bytes. At a selected
read, the two histories agree exactly when the returned counts and prefixes
agree and, for positive demand with no bytes, the two close states agree.
Verus lifts this criterion through the joint game's adaptive commands,
public signals and stops. The transport backend supplies public returns,
kernel write admission and close events. The theorem allows the backends
to differ on internal events that leave the reached observations equal.
[Protected pipe and joint-history proof](retained_pipe.rs)

The local Linux replay checked 66,049 answer-size/read-capacity pairs and
257 close-and-drain cases. It also filled the 65,536-byte pipe, drained 256
bytes, and attempted a nonblocking 256-byte write. The write still returned
EAGAIN. Draining the rest of the head page freed a pipe slot and the same
write returned all 256 bytes. The model therefore requires a kernel
admission event in addition to nominal free capacity. [Kernel replay](check_private_pipe.py)

This composition describes the interface where the private pipe is the
recipient and the environment observes its reads. An environment with a
separately visible receipt handoff still needs that event in its history.
Application-level use requires corresponding genuine records, coupled
socket timing and pipe operations, the ordinary atomic writer, and the
actual recipient's read and closure behavior. The measured ready and
blocked schedules alone do not establish those laws.

### Page occupancy and bounded pipe writes

For a fresh positive anonymous-pipe write shorter than one page, the model
admits the entire record if there is a free buffer slot or the final buffer
is mergeable and has enough space after its last byte. A partial read of the
first buffer advances its offset and reduces its length by the same amount.
With a single writer it cannot create append space at the tail. If the
write was initially blocked by the layout, removing the entire first buffer
frees a slot. This rule describes ordinary progress with live readers,
successful allocation and copying, fixed capacity and no concurrent writer.
A scheduled blocking writer can still return later. [Linux v6.18.62 write path](https://github.com/gregkh/linux/blob/v6.18.62/fs/pipe.c#L401-L540)

The proof feeds this decision into the protected receipt queue's atomic
write. For lengths through 256, each layout has a cutoff: 256 with any
unused slot, otherwise the remaining mergeable tail space capped at 256
(or zero with no mergeable tail). Two layouts agree on admission for every
bounded length exactly when their cutoffs agree. If the cutoffs differ,
one plus the smaller cutoff is a witness. The cutoff is used inside the
proof; it need not be disclosed to the simulator.
[Page model, drain rule and publication proof](pipe_pages.rs)

For a pipe holding exactly its byte capacity, the model proves both end
buffers must occupy a whole page. Without another writer, the first
positive bounded write can fit after exactly one head page has been
drained. This specializes the result to the earlier capacity-full Nitro
fixture without needing its unobserved per-slot offsets.

The Linux replay exercised all 256 positive answer lengths, all 257 tail
slacks from zero through 256, and three head drains (zero, one byte short
of one page, and one page). All 197,376 admission decisions matched;
65,792 writes succeeded even though a zero-time poll did not report
POLLOUT. A separate blocking writer was observed sleeping in the kernel
write path with the pipe full and again after a partial drain. It returned
the entire record after the rest of the head page was drained. This was
tested on the host's Amazon Linux 6.18.62 kernel. Applying it to a given
protected write requires its page layout and event ordering. The replay
does not establish a scheduler latency or a coupling of layouts across
executions. [Kernel replay](check_private_pipe.py)

### When a difference in output write times is observable

Two open pipes start with the same unread prefix. One accepts the genuine
answer before the other. Consider the interval between those two atomic
writes. Along the execution with the later write, add up the byte demands
of reads addressed to this recipient during the interval. An unselected
poll or a read on another port contributes zero.

For a nonempty answer, the two read histories agree **exactly when this sum
is at most the number of unread bytes at the start of the interval**.
A read ending exactly at the last old byte still agrees. The first read
asking for even one byte beyond the prefix gets a different count, or
finds an empty open pipe on the later execution. This can reveal the
timing difference even when the answer starts with the same byte values
as the old prefix. An empty answer always preserves the read history.

The joint-game proof permits the environment to stop or choose its next
read from its public and private observations. During the interval both
arms use the same public backend state and tape on matching prefixes.
The proof consequently measures demands on just the later arm, even if the
other arm chooses different actions after a discrepancy. Both writers stay
open and there are no further appends during the interval. Given matching
reads, receipt authorization, room and admission at the later write, the
protected endpoint states then coincide. With common subsequent operations,
the entire discrepancy charge for these private reads is the probability
of exceeding the prefix during that interval. This includes distinct write
times; no equality of elapsed write latency is required.
[Exact read and catch-up proofs](write_skew.rs)

The Linux replay compared two real pipes across 198,147 schedules with
prefix and answer lengths from zero through 256. It tested reads below,
at and above the prefix boundary, checked the returned bytes and EAGAIN,
then appended the delayed answer and checked both remaining streams.
[Paired kernel replay](check_private_pipe.py)

### Observable pipe metadata during output padding

A recipient holding the read descriptor can query the number of buffered
bytes with FIONREAD. If one open pipe already contains a nonempty answer
and the other still contains only the old prefix, a single such query
distinguishes the two states, regardless of the prefix length. A readiness
poll requesting POLLIN distinguishes them exactly when the later pipe is
empty. Closing the last writer also sets POLLHUP on a connected anonymous
pipe, even with unread bytes. [Linux pipe implementation](https://github.com/gregkh/linux/blob/v6.18.62/fs/pipe.c#L579-L659)

For any bounded adaptive sequence of reads, count queries and readiness
polls during that open-writer interval, Verus proves an exact criterion.
For a nonempty answer, histories agree if every addressed read fits the
remaining old prefix, every addressed readiness poll sees old bytes, and
there is no addressed count query. The criterion is evaluated on the
later-write execution. It assumes successful probes, representable counts,
and no other changes to the pipes. The kernel replay checks counts and
readiness for all 66,049 pairs of prefix and answer lengths through 256,
and hangup before and after draining each of 257 closed pipes.
[Adaptive probe theorem](write_skew.rs) · [Kernel replay](check_private_pipe.py)

### Absolute deadline for the service poll and response

The `--absolute-poll` service adds 180 seconds to one guest
CLOCK_MONOTONIC sample when the complete request arrives. The cancellation
poll and the response gate pass that stored timestamp to
`clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, ...)`. An interrupted
wait reuses the timestamp. Other timer errors follow the existing gate
error paths. The linked service check follows the session-local deadline
to both uses, checks the timer arguments at first call and retry, and
compares 4,011 inference instruction sites with the timed-poll service.
[Implementation](absolute_poll.rs) · [Native check](check_absolute_poll.py)

This changes a measurable property of the gate. Consider a guest that
samples its clock with 10 ms left and loses 7 ms before entering sleep.
The absolute timer becomes eligible after the remaining 3 ms. A relative
10 ms sleep started at that entry becomes eligible 7 ms later. Across
interrupted attempts with exact kernel-reported remaining durations,
`saved_wait` proves that the eligibility improvement equals the smaller
of the accumulated time outside sleep and the remaining relative duration.
The formula concerns timer eligibility in one clock domain. Returning to
userspace, writing the socket and admitting the recipient's pipe write
each require further execution.

For two waits on the same target and an ordered sequence of common
dispatch opportunities, `absolute_window` gives the exact condition for
a difference in the first observed return. There must be an opportunity
at or after the earlier eligibility time and strictly before the later
one. This includes truncated sequences and entry after the deadline. Both
waits entering by the deadline gives identical first returns in this
model. The proof also transfers matching poll times into the earlier
public response and private status experiment for any stopped cut with
matching poll errors, visible response times and delivery presence.
Establishing a common dispatch schedule or bounding deviations
in the real and ideal games remains open. [Timing proof](poll_release.rs)

The development profile pairs this service with the previously measured
timed-request client. To rebuild and check the service in the pinned tools:

```sh
d=proof/v3-oblivious-inference
bash "$d/build.sh" /tmp/v3-absolute-service --integer-divider --timed-request --timed-response --borrowed-records --timed-poll --absolute-poll
python3 -B "$d/check_absolute_poll.py" TIMED_POLL_SERVICE /tmp/v3-absolute-service/output/target/x86_64-unknown-linux-musl/release/nitro-service
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent "$d/poll_release.rs"
```

A non-debug Nitro run of the absolute-poll image returned `Hello!` for
`hello`. The signed offer, receipt digest, public frame widths, launch
measurements and cleanup replayed against the pinned client and policy.
The host interval enclosing the final request read through the first
response write was 179.998099601 s. The successful absolute wait required
at least 180 s on the guest monotonic clock. Using a common unit-rate
clock with zero allowance would exclude this recorded execution. After
receipt completion, the private pipe observation brackets answer
availability between 24,230 and 779,252 ns later on this run.
[Signed replay and timing](absolute-poll-fixture/replay.json) ·
[Launch and cleanup](absolute-poll-fixture/result.json)

```sh
python3 -B "$d/replay_session.py" PINNED_VERIFIER "$d/absolute-poll-fixture" --require-private-pipe
```

### Host-clock budget for the first request byte

The trusted client and its loopback observer run on the same Linux host
monotonic clock. Let S be the start of the send supplying the final byte
of the second handshake flight, and R the first positive request read
return. The checked client authenticates before arming its one-second
absolute deadline and waits before submitting any request bytes. Its
successful wait therefore returns in **[S + 1 s, R]**. S uses the send
start because the recipient can consume bytes before the send returns.
The trace replay follows partial sends and reads when selecting these cuts.
[Native request gate](check_request_release.py) · [Session replay](replay_session.py)

The width R − S − 1 s equals the sum of four nonnegative durations:

- From S to the client's clock sample.
- Preparation lateness beyond the target, zero when preparation finishes on time.
- From eligibility (both preparation complete and target reached) to the wait return.
- From that return through encryption, socket I/O and the observer's first positive read return.

Verus proves the identity and constructs timing witnesses for every
nonnegative partition of the width under these order and deadline
constraints. Thus each duration is bounded separately, while the trace
alone cannot assign a positive minimum to any one of them. Across eight
archived runs of the measured client with the public input `hello`, the
width ranged from 566,051 to 721,883 ns. The absolute-poll run gave
679,599 ns. These are bounds for reached exchanges. Delayed stdin,
scheduling and transport can increase the width in other executions.
[Timing proofs](poll_release.rs) · [Absolute-poll replay](absolute-poll-fixture/replay.json)

For the guest service, the replay separately reports the least nonnegative
integer rate excess in ppm compatible with each timed-poll bracket at
zero additive allowance. For a positive host bracket H and guest delay D
this is max(0, ceil(1,000,000 × (D − H) / H)). A zero host bracket admits
no finite rate for positive D. The criterion applies directly to elapsed
time over the bracket and allows variation in instantaneous clock rate.
At 11 ppm the absolute-poll fixture admits a poll, whereas the earlier
timed-poll fixture requires 13 ppm. These measurements constrain candidate
clock assumptions from below. A deployment upper bound still requires
evidence covering other executions. [Timed-poll replay](timed-poll-fixture/replay.json)

### Exact distance between stopped joint histories

Fix a causal environment and host policy. Run each world on its own finite
weighted law of initial states and tapes. Group runs by the entire history
returned by the joint game, including each round's environment signal,
public return and addressed private replies up to the actual stop. Multiple tapes that
produce the same history contribute to the same bin. The two worlds may
have different tape lengths, weights, supports and numbers of runs.

For each history h let L(h) and R(h) be its respective normalized masses.
The largest absolute acceptance gap over tests of this history is exactly
the sum of max(0, L(h) − R(h)) over h. A test accepting precisely the
histories with higher left mass attains this statistical bound. Efficient
observers inherit the upper bound, while evaluating the maximizing test
may require the entire distribution. The verifier checks the
counts against direct tests on both original runs. This avoids charging
a timing difference on a particular pairing when the distributions of
complete histories agree. It retains correlations between public timing
and the recipient's observations. [Stopped-law proof](history_distance.rs)

For the retained open pipe, fix the genuine receipt record, old prefix,
public backend and tape during the interval between early and late writes.
Suppose the early write has probability p in one world and q in the other.
For adaptive ordinary reads the exact maximum advantage during the interval
is **zero** if the record is empty or total addressed demand on the late
execution fits the old prefix. Otherwise it is **|p − q|**. This result
uses the authorized record and the actual stopped read history. Count and
readiness queries have their own visibility criteria.
[Pipe probability proof](history_distance.rs) · [Metadata criteria](write_skew.rs)

More generally, let d₁ and d₂ be the total variation distances of the
conditional joint histories within two release orderings. The test gap is
at most |p − q| + min(p,q)d₁ + min(1 − p,1 − q)d₂. This accommodates
differences in timing and delivery even within the same ordering. Applying
it to deployment requires the two lawful mode probabilities and conditional
histories for each permitted policy. The captured examples exercise output
on both sides of observed EOF under different observer policies. They do
not estimate the probabilities for one fixed policy.

### Choosing a release probability from public bounds

Consider a single opportunity to admit an authorized output write to an open pipe.
Condition on the same genuine receipt record, prior unread bytes, public
backend and tape during the interval between the two possible writes.
Suppose the real probability of granting early admission lies in the
public interval [L, H]. The simulator can grant early admission with probability
(L + H)/2 without observing that chance. Across all probabilities in the
interval and all tests of the stopped history, the tight worst-case
advantage takes one of two values.

- **0** when the two choices produce the same stopped history.
- **(H − L)/2** when their histories differ. A test selecting the early
  history attains this value at either endpoint. Every fixed alternative
  probability incurs at least this much at one endpoint.

With no rate information, [0, 1] gives **½** in the observable case. For
ordinary addressed reads, the early choice must admit a nonempty record
and demand must exceed the old unread prefix on the later-write execution.
If the writer is unready or the record does not fit, both ticket choices
leave the same protected state at this decision. The coin controls only
the admission grant. For endpoints on a grid of 2ᵏ tickets, k + 1 independent
fair bits implement the midpoint exactly. The verifier counts all leaves
of the bit tree. The unrestricted fair-coin case needs one bit.
[Ticket, minimax and counting proofs](release_probability.rs)

When histories can also differ *within* each ordering, let F and S be
public upper bounds on the conditional distances for early and late
respectively. The choice minimizing the earlier mixture certificate is
((1 − F)L + (1 − S)H)/(2 − F − S) when the denominator is positive.
When F = S = 1 the certificate gives 1 for every choice. If both distances
are at most ε, a fair coin gives an upper bound of **(1 + ε)/2** even
when L = 0 and H = 1. For these bounds to apply to the whole application,
one causal simulator must realize both conditional laws with the stated
errors for each allowed policy, using public information at the decision
point. In particular, the probability calculation supplies neither a
joint timing law nor a guarantee that a blocked write can be admitted.
[Conditional history laws](history_distance.rs) · [Calibration](release_probability.rs)

### Rejoining the joint execution after a delayed write

The early arm admits the authorized answer to an open pipe. During the
interval before the late arm admits it, the environment may stop, signal
the host, read bytes, request FIONREAD or poll for POLLIN and POLLHUP.
Only the addressed recipient receives the private return. The two arms
start with the same unread prefix and public backend. On matching histories
the backend takes the same state, host action and coin. At the catch-up
round the pending writer is ready and granted admission before the
recipient's probe. The initial capacity covers the prefix and answer,
and the modeled counts fit a signed 32-bit integer.

For a nonempty answer, missed exposure has an exact criterion along the
late arm. Every reached addressed read during the interval must fit the
remaining old bytes, every addressed readiness poll must find old bytes,
and no addressed count query may occur. If the environment reaches the
catch-up round with these conditions satisfied, the protected receipt
queue, retained writer record, unread stream, open flag and public backend
state coincide. Any subsequent common transition function and tape acting
on that state give the same stopped history. If an earlier observation
differs, the recorded histories stay different through every continuation.
[Joint transition and rejoining proof](write_continuation.rs)

The probability bound now charges only the setups in which a probe can
expose the write. With a public range [L,H] for the conditional grant
probability in **each** setup and an independent midpoint ticket, the
acceptance gap is at most **Pr(exposure) × (H − L)/2** for the full
modeled history. The theorem weights complete setups before the ticket
draw, allowing the real grant probability, adaptive probes, record and
later public events to vary together. An unready writer, insufficient
space or an empty record contributes zero at this decision. Applying the
bound to a deployment requires the common setup law and a continuation
whose observable behavior depends only on state covered by the proof.
[Weighted stopped-test bound](write_continuation.rs)

Linux pipe pages provide a concrete limit on that last premise. For a
common starting layout, one admitted ordinary write smaller than a page
and any sequence of drains confined to the old prefix, the page layouts
also coincide at catch-up except in one case. A nonempty early write
merged into the last old page and the reads consumed exactly the entire
old prefix. Then the early answer retains a positive page offset, while
the late answer starts a fresh page. This can affect subsequent writes.
[Page layout proof](pipe_pages.rs)

The kernel replay exercised 512 paired one-slot cases with answer lengths
1 through 256. Both arms had the same unread bytes, FIONREAD count and
readiness after catch-up. Leaving one old byte made both arms refuse the
next 256-byte write. Draining the final old byte made only the late arm
accept it. A continuation that allows further writes to that pipe must
account for its page layout; the modeled reader-only observations can
still agree at that point. [Kernel replay](check_private_pipe.py)

### Reader observations after the final answer write

After catch-up, the two ordinary pipes may have different page offsets.
For any valid layouts representing identical unread bytes, the Verus
reader theorem gives identical stopped histories through any finite
sequence of adaptive reads, FIONREAD queries and POLLIN/POLLHUP probes,
given common public behavior, initial closure status and last-writer
closure schedule. Reads drain the underlying layouts independently.
If closure times differ, an individual probe sees the discrepancy
exactly when it polls readiness on this descriptor or requests a
positive read on this descriptor with zero bytes remaining. A count
query and a zero-length read conceal that discrepancy.
[Reader theorem](reader_tail.rs)

In the pinned timed client, a positive successful write of the entire
remaining answer takes the loop exit, closes the duplicate descriptor
and returns success. The successful application main path then wipes
buffers and calls deallocation and drop helpers before returning. The
native check follows branches in the caller and both drop helpers. All
reachable external transfers in the drop helpers resolve to the Rust
deallocator, whose two jumps resolve to libc free. This applies under
the native ABI and ordinary allocator behavior. The runtime after main
returns and other descriptor holders must make no further appends. The
original output descriptor can keep the pipe open after the duplicate
closes. On Linux, 256 paired early/late executions checked the count,
readiness, returned bytes and eventual EOF across both closes.
[Native check](check_timed_text.py) · [Kernel replay](check_private_pipe.py)

### Bounding observable last-writer skew

For two reader continuations with the same initial unread bytes, the
first difference can now be located using the left history, the right
public backend and the right last-writer closure schedule. Both runs
may have different public machines, initial close states and random
tapes. At each reached round the proof checks two events in order.

1. The public return differs for the action actually chosen by the host.
2. The public returns agree, the observer samples closure, and only one
   last writer has closed. The preceding section gives the exact sampling
   rule, including a readiness poll while bytes remain buffered.

If neither event occurs before the observer stops, the complete histories
agree. If either occurs, the theorem returns its round index and proves
all preceding rounds agree. The denominator for the probability bound is
the total weight of a nonempty finite coupling of the two executions.
For every stopped test, its acceptance gap is at most the mass of pairs
with a reached event divided by this denominator. Simultaneous public
and private differences count once. The theorem allows correlation
between timing, probes and public returns. Applying it to deployment
requires a coupling with the original marginal laws and a bound on the
probability of reaching one of these events after the final append.
[First difference and finite-law proof](reader_tail.rs)

### Last writer observed open after the answer arrived

In a fresh non-debug timed-poll session, the recipient observed socket
EOF, drained the full 65,536-byte backlog and waited for the answer.
FIONREAD returned six. An immediate poll with an empty interest mask
returned no events. A subsequent poll reported POLLHUP and another
FIONREAD still returned six. The recipient had consumed no answer bytes.
The client exited successfully with the genuine fixture answer `Hello!`.
The signed offer was checked with the pinned verifier; the recipient's
timestamps come from the observer's monotonic clock.

| Event | Earliest observer time (ns) | Latest observer time (ns) |
| --- | ---: | ---: |
| Atomic answer admission | 182,125,777,292 | 182,126,048,242 |
| Last-writer closure | 182,126,061,885 | 182,126,298,618 |
| Elapsed from admission to closure | 13,643 | 521,326 |

For the last-writer lower endpoint, the open observation occurs somewhere
inside the immediate poll, so its **start** supplies the lower bound.
After a drained backlog, a model that appends its sole answer and closes
the last writer atomically gives probability zero to a positive count
followed by an open observation. For that model the test's advantage is
exactly the probability of observing the event in the real game. The
capture establishes its occurrence on this execution. A deployment
probability across original runs remains unmeasured.
[Replay](timed-poll-last-writer-fixture/replay.json) ·
[Launch and cleanup](timed-poll-last-writer-fixture/result.json) ·
[Atomic-close exclusion](reader_tail.rs)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/replay_session.py" PINNED_VERIFIER "$d/timed-poll-last-writer-fixture" --require-last-writer
```

### Padding final closure with a retained writer

A trusted holder can retain one pipe write descriptor until a public
timer release. It writes no data. The recipient can read the answer
normally. Linux reports last-writer hangup after **both** the application
writers retire and the holder releases its descriptor, in either order.
The ideal reader closes at the holder's public release. Its timer uses
a target and the clock values at actual dispatch opportunities. It has
no input from application exit, answer bytes or the recipient's probes.

For the reader suffix, assume equal unread bytes at entry, no further
appends and a common public backend and holder-release schedule. For any
finite adaptive observer and permitted page layouts, the two histories
differ exactly when a reached probe samples closure after holder release
while application writers still exist. Thus the acceptance gap is at most
the probability of such a probe, which is at most the probability that
application writers outlive release at a modeled round. If all retire
by release, this part of the advantage is zero. The holder's deadline
can be missed on either side; the common-release premise concerns actual
dispatch. A recipient that can separately observe process exit, timer
setup or dispatch can also act on those public observations, which must
be covered by the common public backend or an additional charge.

The Linux check exercises both close orders at every answer size from
zero through 256 bytes, including an open empty read after draining and
EOF after the second close. [Verus proof](held_writer.rs) ·
[Linux check](check_private_pipe.py)

In a non-debug Nitro run the launcher retained its output descriptor
and armed a one-second timer when the designated peer observed socket
EOF. A separate thread released the descriptor without waiting for the
child or inspecting its answer. The recipient reaped the successful
client, observed that the pipe was still open, and later observed HUP
with all six answer bytes buffered. The client had exited at least
998,116,617 ns before holder release. Release occurred 89,116 to
109,303 ns after the timer target. This is a launcher prototype with
one observed dispatch schedule. A deployment needs a trusted holder
and a release event available to its causal ideal. The measured
client's own exit remains a separate observation where visible.
[Signed replay](timed-poll-held-writer-fixture/replay.json) ·
[Launcher observations](timed-poll-held-writer-fixture/summary.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/session.py" launch --hold-writer TIMED_POLL_BUNDLE TIMED_CLIENT OUTPUT_DIR
python3 -B "$d/replay_session.py" PINNED_VERIFIER "$d/timed-poll-held-writer-fixture" --require-writer-gate
```

### Staging the private answer until a public write opportunity

A trusted launcher can separate local client completion from the first
byte the recipient can read. The child writes its genuine bounded answer
into a private staging pipe. The launcher writes the answer once to a
different recipient pipe at or after a public target. A second target
controls closure. A late client or a full recipient pipe can still delay
admission. The recipient need not participate in the timing mechanism.

The Verus model starts with a genuine record in the addressed queue, in
protected client custody, or already delivered. It takes the record only
on the protected completion signal, enforces Linux page-slot and merge
eligibility for a bounded atomic append, retains the record across failed
opportunities and closes only after sending. An adaptive recipient may
read, poll or query FIONREAD between any two modeled operations.
With common public returns, release opportunities and initial reader
state, the complete histories agree unless exactly one arm is ready at
a reached fitting write opportunity. Early differences in readiness
while the gate is shut or the pipe cannot admit the record cost zero.

For separate public machines, dispatch schedules and initial page layouts,
the finite-law acceptance gap is at most the probability of reaching
one of three events before the test stops.

1. The actual public returns differ.
2. Exactly one arm has appended the answer.
3. Both have the same append status and a probe observes unequal closure.

The bound counts only the first event. The append charge is conservative
if the recipient never observes the interim difference. This comparison
requires the same unread bytes, initial delivery status and genuine
record in each paired setup, with each arm sourcing its own protected
completion. It covers the portion of the application after publication
of the addressed record. Assigning the probability requires the original
laws and a causal realization of the public backend, including dispatch.
[Staging and finite-law proof](staged_output.rs)

For two successful publications the composition theorem derives the staged
record from two independent genuine Qwen evaluations on the same weights
and request. It permits separate prior protected states, page layouts,
public machines and completion tapes. The canonical decoder result and
addressed publication establish equality of the protected text before the
recipient proof starts. [Publication-to-recipient proof](queue_publication.rs)

In the non-debug Nitro fixture the designated peer's socket EOF armed a
write target one second later and a close target 100 ms after that.
The trusted launcher had the child's six-byte answer 999,858,401 ns
before the write target. At that point the recipient pipe was empty,
open and unreadable. The write occurred 92,867 to 110,422 ns after its
target; the next probe returned six bytes and POLLIN. Closure occurred
98,781 to 115,646 ns after its target. All six bytes remained buffered at
POLLHUP and the recipient then read `Hello!`. The staging timestamp and
diagnostic probes are observer instrumentation. Deployment must isolate
the staging pipe and client-exit information wherever the game treats
them as private. This signed fixture exercises a successful bounded
result. The terminal-failure experiment below covers a client exit before attestation.
[Signed replay](timed-poll-staged-output-fixture/replay.json) ·
[Raw timing and probe results](timed-poll-staged-output-fixture/summary.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/session.py" launch --stage-output TIMED_POLL_BUNDLE TIMED_CLIENT OUTPUT_DIR
python3 -B "$d/replay_session.py" PINNED_VERIFIER "$d/timed-poll-staged-output-fixture" --require-staged-output
```

### Terminal failures and empty successful answers

After socket EOF arms the staged launcher's timer, a child that exits
with an error takes the same write and close opportunities. The launcher
discards any staged stdout from that child, leaves the recipient pipe open
at the write opportunity, and closes at or after the close target. The
child's failure status is still available to its caller. The capture's
`write_attempted` field distinguishes a skipped write from a successful
zero-length write; both cases have a write-opportunity time bracket.

The terminal proof permits independent cancellation, publication, and
client success in the two executions. Each arm either holds its own genuine
addressed record or has no answer. Terminal completion is protected in
both arms. For a finite coupling, the stopped test advantage is at most
the probability of a reached public difference, different bytes appended,
or a probe that detects different closure states. Only the first event
counts. A failed run paired with a successful run incurs no append charge
until different bytes actually reach a pipe.

If neither arm appends any bytes, the public and observed closure
differences characterize unequal histories exactly. With common public
behavior, terminal completion and release opportunities, a genuine empty
answer and a failed result give identical recipient histories through
all adaptive reads, byte counts and readiness polls, even with different
valid page layouts. Public child exit codes, stderr, pre-EOF behavior and
other host observations still belong to the application experiment.
[Terminal recipient and finite-law proof](terminal_output.rs) ·
[Independent Qwen outcomes](queue_publication.rs)

In a local run of the pinned client, the peer closed normally after
receiving the challenge and before sending an offer. The client exited
with status 1. The recipient observed zero bytes and no readiness events
before and after the write opportunity, then zero bytes and POLLHUP
after closure. Two controlled child processes reproduced the same probe
sequence: one failed after producing six private stdout bytes, and one
succeeded with zero bytes. This fixture exercises a pre-attestation
failure; no enclave offer was signed for this exchange. External kills,
observation timeouts and launcher exceptions before the public gate is
armed have separate timing behavior.
[Recorded run](staged-failure-observation.json) · [Reproduction](check_staged_failure.py)

```sh
python3 -B proof/v3-oblivious-inference/check_staged_failure.py TIMED_CLIENT TIMED_POLL_POLICY
```

### Starting the comparison before protected publication

The recipient world can start with its pipe open while the service is
still computing or the client is waiting for an offer. At each waiting
round it executes the public backend, services the chosen pipe probe and
keeps any unread backlog. It installs the terminal disposition only on
that arm's protected resolution event. The two arms can resolve on
different rounds, and an adaptive observer can stop before either resolves.

The refinement proves that each complete stopped history equals the
corresponding terminal history with completion disabled up to resolution.
This transformation is internal to the proof. The simulator receives no
resolution signal from the real arm. A genuine Qwen evaluation is
required for an arm that reports successful publication. A pre-offer
failure with no result needs no hypothetical evaluation.

The bound now counts public differences across the waiting rounds as well
as later differences in appended bytes or observable closure. The two
arms can start with different valid pipe page layouts and the same unread
bytes. For a finite coupling with the original marginals and positive
total weight, the acceptance gap is at most the fraction of weight
reaching one of the three events. The proof supplies the reduction. The
public backends and tapes must still represent the deployment's causal
socket, clock, dispatch and failure laws. The pinned missing-offer run
observed no readiness events and EAGAIN on a positive read while the
child was still waiting for its offer. [Deferred-publication proof](deferred_publication.rs) ·
[Pre-offer observation](staged-failure-observation.json)

### Exact advantage gained at each observable round

For two finite execution laws under the same adaptive environment and
host policy, the prefix proof groups complete stopped histories in two
stages per round. The public stage adds the signal and public return, or
the fact that no next round occurred. The private stage adds the addressed
replies. Both stages retain every preceding public and private row. This
ordering attributes the incremental information in the public return first.

Each stage increases total variation by a nonnegative amount. The sum of
these increments equals the exact maximum acceptance gap for a Boolean
test of the complete history. The arms may have different weights and
tape lengths. The calculation can assign zero additional cost to a
private observation even when the two conditional private laws differ:
a preceding public observation may already distinguish enough mass on
that branch. Conversely, matching the public and private marginal laws
separately can miss information in their correlation.

For a shared parent prefix with masses a and b, the common mass lost on
observing its children is at most min(a,b) times the conditional total
variation. Equality holds for equal parent masses. Summing over parents
bounds the fraction of remaining common mass lost at a stage by the
maximum conditional total variation over its shared parents. Multiplying
lower bounds on retained fractions gives a lower bound on final overlap,
and subtracting from one gives an advantage upper bound. These claims
require conditional bounds for the original laws on reached histories.
The signed fixture timestamps alone do not establish them.
[Prefix, overlap and parent-loss proofs](prefix_distance.rs)

The calculator uses integer masses and exact fractions. The input has
`left` and `right` arrays. Each row has a nonnegative integer `mass` and
a `rounds` array of objects containing `signal`, `public` and `private`.
Preserve all observations available to the test. A count table obtained
by sampling gives the distance between empirical laws only. The built-in
examples include equal clock and readiness marginals with joint advantage
½, a private conditional difference contributing zero extra advantage,
and a stopped run compared with a run that reports another round.
[Finite-law calculator](prefix_distance.py)

```sh
python3 -B proof/v3-oblivious-inference/prefix_distance.py --examples
python3 -B proof/v3-oblivious-inference/prefix_distance.py --laws LAWS.json
```

### Randomized write and close deadlines

An optional staged launcher draws **two independent private offsets**.
Each is uniform on the integers from 0 to 255,999,999 ns under the random
source assumption. It adds the first to a one-second write delay and the
second to a 1.4-second close delay from the observed arming time. The ranges
leave at least 144 ms between nominal targets. Actual dispatch, readiness
and pipe admission can still be late.

For either arm, the nominal write and close targets then have a uniform
joint distribution on an integer rectangle. Let W and H be the widths,
and let the two base target differences be dw and dc ticks. The exact
maximum test advantage from observing the target pair is

```text
1 − max(W − dw, 0) × max(H − dc, 0) / (W × H).
```

The common rectangle gives the upper bound, and testing membership in
one arm's rectangle attains it. A single offset reused for both targets
leaves their spacing unchanged; different base spacings then give
advantage 1 to a test that observes the pair. Sampling at millisecond
spacing above unaligned nanosecond bases would similarly reveal the
base modulo one millisecond. The implemented sampler uses contiguous
nanosecond offsets. [Target-pair proof](release_jitter.rs)

In the staged game, matching nominal targets can still have different
histories. On the common rectangle, the proof charges the reached public,
append or closure discrepancy from the deferred-publication theorem. No
target match is claimed outside that rectangle. Each ideal timer must be
realizable from that arm's own clock and allowed public inputs. The setup
law and conditional tapes must have the original marginals, and the ticket
pairs must be independent uniform draws given the setup. Diagnostic tickets
must stay within the trusted boundary if the proof treats them as private.

For example, suppose both base target differences are at most **1 ms**.
Then the unmatched target probability is at most **511/65,536**, about
**0.779724%**. If a fraction at most ε of matched targets still has a
charged history discrepancy, the full stopped-test bound for that setup
is (511 + 65,025ε)/65,536. If a fraction β of the original setup mass
exceeds the displacement limit, the weighted bound is
β + (1 − β)(511 + 65,025ε)/65,536 under the same residual premise on
the remaining setups. This includes observations before the deadlines.
A public difference already observed during arming still counts. The
1 ms hypothesis concerns differences between real and ideal base targets;
a measurement of actual write lateness on one run cannot establish it.
[Conditional application proof](jittered_recipient.rs)

The non-debug enclave run returned `Hello!`. The trusted launcher staged
the six bytes 1.121 seconds before the write target. The write was bracketed
93,955–109,261 ns after its target and the close 91,745–103,703 ns after
its target. These observations exercise one successful path. They do not
estimate β or ε. If the host observes the launcher's ticket, timer syscall
arguments or diagnostic log, that observation must be included in the
joint history or the launcher must be isolated from that host.
[Session replay](timed-poll-jittered-output-fixture/replay.json)

Run the launcher with `session.py launch --stage-jitter IMAGE CLIENT OUTPUT`.
To check the captured run with the pinned public-offer verifier:

```sh
python3 -B proof/v3-oblivious-inference/replay_session.py "$VERIFIER" \
  proof/v3-oblivious-inference/timed-poll-jittered-output-fixture --require-target-jitter
```

### Deadlines derived from the public socket EOF

The opt-in `--stage-public-eof` launcher takes the completion timestamp
of its one-byte client socket read returning EOF. This is the last row
in the forwarding observer's socket log. It schedules the answer write
one second after that timestamp and the final close 1.1 seconds after
it. It uses the same elapsed-clock origin for the subsequent waits. The
launcher takes no additional clock sample to set the base. The logged
return is the anchor even if the launcher is descheduled immediately
after the read.

For an observer model in which this EOF timestamp is already public, the
ideal arm can run the same rule using its own public history. At any
stopped prefix the pair of nominal deadlines, or their absence, is a
deterministic function of that prefix. Revealing that pair adds exactly
zero total variation for any two finite positive-mass original history
laws, including laws with different distributions of EOF times. The
proof compares optimal tests in both directions. A difference already
visible in the public EOF row remains in the original history distance.
If the clock bracket is trusted diagnostic data outside the modeled
public interface, instantiation requires a simulator with a lawful
source for that timestamp. [Public deadline proof](public_deadlines.rs)

The staged-game theorem starts each arm unarmed, retains its own first
EOF timestamp, and keeps both output gates closed until arming. On a
common public prefix the gates may subsequently differ if clocks fall
on opposite sides of a deadline or if dispatch differs. The bound on
the complete adaptive test is the probability of a reached discrepancy
in public returns, answer admission, or observed closure, under a
coupling with the original marginals. Bounding these probabilities
requires backend evidence, including failure, timeout and interruption
paths. The zero increment covers the nominal deadlines alone.

The non-debug enclave run returned `Hello!` and staged the answer
999.8752 ms before the write target. Write admission was bracketed
94.356–112.118 µs after the target, and close 96.994–113.309 µs after
its target. Replay binds the anchor to the archived socket return,
checks both offsets, and validates the signed offer. A separate run of
the pinned client with a missing offer returned zero recipient bytes.
The failed child with six private stdout bytes and the successful empty
child also yielded an empty open pipe followed by hangup.
[Enclave replay](timed-poll-public-eof-fixture/replay.json) ·
[Failed-client and empty-output controls](timed-poll-public-eof-fixture/missing-offer.json)

```sh
python3 -B proof/v3-oblivious-inference/session.py launch --stage-public-eof "$IMAGE" "$CLIENT" "$OUT"
python3 -B proof/v3-oblivious-inference/replay_session.py "$VERIFIER" \
  proof/v3-oblivious-inference/timed-poll-public-eof-fixture --require-public-eof
```

### Collection timeout after socket EOF

Once the staged launcher has armed its deadlines, expiration of
`child.communicate` commits the recipient to an empty output. The launcher
passes the write opportunity, holds the last writer until the close
opportunity and then raises a timeout without attaching partial stdout or
stderr. It can close later if collection expires after the nominal deadline
or the OS delays dispatch. This ordering applies to a live child as well
as a child that exits during cleanup.

In a loopback control a child wrote six stdout bytes and ten stderr bytes,
then waited on a separate descriptor. A concurrent recipient observed the
empty open pipe after collection expired and observed hangup after the
close deadline. Only then did the child write four more stdout bytes and
exit successfully. The recipient read zero bytes. Reproduce the control
with `python3 -B proof/v3-oblivious-inference/check_staged_timeout.py`.
[Recorded control](timed-poll-public-eof-fixture/collection-timeout.json)

Verus proves that, from the timeout cut, the recipient history matches a
terminal no-answer arm under arbitrary later child-completion bits,
adaptive probes and stops, given the same backend. The one-sided theorem
keeps the opposite arm's genuine result and publication schedule. If the
opposite arm can deliver a nonempty answer, differences in admission still
count. This covers the recipient behavior after an armed timeout. The
probability of reaching that cut, public cleanup and pre-EOF failures
remain part of the deployment proof. [Timeout suffix](terminal_output.rs) ·
[One-sided comparison](deferred_publication.rs)

### Forwarding failure before the client EOF

The staged observer now retains the last recipient writer until the
existing public session deadline if forwarding fails before the client
EOF. The failure handler starts a worker before killing or reaping the
child. The worker closes the writer once its wait returns. A failure when
starting the child follows the same deadline in the outer context. A
failed capture can therefore take the rest of the public 900-second
session budget to return. Once EOF has armed the release, the staged
write and close schedule takes over.

A loopback run used the normal V3 observer with the pinned client and a
two-second public budget. The relay closed after the framed 32-byte
challenge, before sending an offer. With subprocess cleanup deliberately
held, a separate recipient observed the empty pipe still open 1.981 s
before the deadline and hangup 2.174 ms after it. These times bracket
observations by the reader. Run `check_pre_eof_failure.py CLIENT POLICY`
to repeat the control. [Recorded forwarding failure](timed-poll-public-eof-fixture/pre-offer-forwarding-failure.json)

In the pre-EOF failure model each arm retains its own failure time and
public backend. If the failure has arrived by the first reached close
dispatch at or after the deadline, every adaptive recipient history agrees
with that of a terminal empty pipe under the same backend. Early stops
are included. Even if failure arrives late, its exact contribution to a
history difference against that reference is a reached probe sampling
unequal closure states. If both writers close before the next such
probe, their different close times add no discrepancy on this path. The
asymmetric theorem charges that sampled difference or a reached public,
admission or closure discrepancy against an opposite arm
that can still publish a genuine answer. Public failures, thread activity
visible outside the trusted launcher, and actual dispatch delays still
require their original execution laws. [Verus comparison](pre_eof_failure.rs)

### Public simulator for the staged recipient

Two pre-EOF failure runs can be compared directly even when their clocks,
dispatch tapes and observation budgets differ. Along the common history
the first difference is exactly one of the following events.

- The current public returns differ.
- The public returns agree, but an addressed probe samples unequal close
  states in the two pipes.
- The environment requests another round and only one execution has a
  remaining round.

If the environment stops first, unused rounds carry no charge. The theorem
allows unequal initial pipe layouts with the same bytes and valid geometry.
For a finite coupling, every stopped test's advantage is bounded by the
total weight of pairs with a first difference divided by total weight.
The mismatch event is exact for each coupled path; a particular test can
have smaller advantage. [Paired failure proof](paired_failure.rs)

In the no-answer case an ideal scheduler can issue the close directive
from its own session deadline and dispatch coin. The protected reader
returns addressed observations; the scheduler receives no private reply
or child failure signal. Verus proves equality with the terminal absent
record experiment and gives an exact comparison against a pre-EOF path.
[No-record simulator](failure_simulator.rs)

The mixed-outcome scheduler starts pending. A timely public EOF arms the
one-second write and 1.1-second close targets. If the session deadline
wins first, the scheduler enters an absorbing expired state and permits
the backend's write and close opportunities at or after the deadline.
The protected functionality
still applies its own queue, readiness and delivery rules on either branch.
In particular, expiry does not discard an authorized answer. As a modeling
choice, a newly observed EOF stamped at the deadline arms the schedule
when it is still pending. A later EOF cannot reverse a recorded expiry.
Once the protected no-answer writer has passed its empty write and the
scheduler has expired, its full subsequent history equals the no-record
simulator's history, even if subsequent clock readings move backwards.

The proposal and public output depend only on public state, host action
and the simulator's own backend coin. The proof keeps the same public
transition across different protected results, completion bits, recipient
states and recipient probes, for a fixed host action. The environment can
still communicate what it saw privately and change the next host action.
Splitting a tape into protected bits and backend coins preserves its
modeled history. Deployment still has to show the simulator can sample
the backend coins from allowed information, even when the real timing
is correlated with private computation.
The stopped-test bound charges the joint public, admission and closure
discrepancies against this specific ideal recipient. Instantiating the
transport and clock kernel with a permitted original execution law, and
bounding those charges across strategies, remain deployment obligations.
[Mixed-outcome simulator and application bound](recipient_simulator.rs)

In a pinned-client loopback control, an independent reference writer
received only the public session deadline at setup. The relay ended before
the offer. One zero-timeout poll sampled both recipient descriptors at
each of two scheduled cuts. Both were open and empty at the first cut,
about 498 ms before the deadline. Both showed hangup at the second, about
250 ms after it. The readers returned zero bytes. The two observations
leave the relative close order between the cuts undetermined. Run
`check_pre_eof_failure.py --compare-simulator CLIENT POLICY` to repeat.
[Paired observation](timed-poll-public-eof-fixture/paired-pre-offer-failure.json)

### Signed run at the 64-byte input boundary

The `boundary64` public fixture consists of `What is 2 + 2?` followed by
50 ASCII spaces. The host differential runner used the pinned BF16 weights
(SHA-256 `a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9`).
The formatted prompt used 21 tokens. Ordinary two-token greedy evaluation
and the padded 262-round run agreed on IDs 17 and 488, yielding `2 +`.
The independent non-debug Nitro launch returned those same three bytes.
The request, response and receipt payloads were 1,081, 46 and 32 bytes,
matching the five-byte `hello` fixture that returned six private bytes.
The offer has its own allowed length range. The observer supplies the
public test input and checks the client output. Attestation authenticates
the responder image and challenge. [Decoder reference](timed-poll-boundary64-fixture/decoder-reference.txt) ·
[Hardware replay](timed-poll-boundary64-fixture/replay.json)

The selected public case is required explicitly for capture and replay.
The default is `hello`.

```sh
python3 -B proof/v3-oblivious-inference/session.py launch \
  --stage-public-eof --fixture-case boundary64 "$IMAGE" "$CLIENT" "$OUT"
python3 -B proof/v3-oblivious-inference/replay_session.py "$VERIFIER" \
  proof/v3-oblivious-inference/timed-poll-boundary64-fixture --require-public-eof --fixture-case boundary64
```

### Calibrating the public forwarding clock

The comparison tool replays each selected public fixture, compiles the
verified offer parser, and checks its signed module ID against that run's
Nitro launch ID. It requires distinct launches under the same policy and
checks the offer observation against the launch time interval. Each clock
starts at the observer timestamp immediately after forwarding the complete
challenge. A phase ends at the timestamp after the last forwarding send
returns. The final point is the observed client EOF. This definition
allows frame lengths and short-return counts to vary across sessions.

For a fixed sequence of target times, the best integer target at each
phase is halfway between the earliest and latest recorded times, rounded
down. The smallest error covering every recorded point is the largest of
the phase half-ranges rounded up. The targets remain ordered because the
observed times are ordered in every run.

The second calculation covers the six forwarding phases after the
challenge. At each phase the proposed forwarding time is the later of
a common target and that run's completed receive. For observed receive
time `a`, completed forwarding time `t` and earliest forwarding time
`m` for the phase, the row needs a radius of at least
`min(t − a, ceil((t − m)/2))`. Taking the largest such requirement
over the phases and runs gives the optimal uniform radius `R`.
Setting each target to `m + R` attains it. This fit gives the scheduler
credit for the current completed receive. A simulator must generate that
receive on its own public interface. The proof shows that additional
receive-time error adds at most its magnitude to the forwarding-time
error before dispatch. EOF is a receive observation and has no outgoing
forwarding step. [Timing proofs](public_timing.rs)

The fitted radii are errors in nanoseconds on these captures. To turn
timing into a statement about distinguishing advantage, a public test
must be evaluated under the original execution laws. For example, if
a fixed public timing event has probabilities `p` and `q` for two
setups that present the same allowed simulator inputs, a common simulator
has advantage gap at least `|p − q|/2` against one setup on that event.
The event must also assign an outcome to stopped runs where the milestone
is absent. The observed sample range alone supplies neither probability.

Across the two `hello` launches and the 64-byte fixture, all eight
normalized return timestamps of the boundary case lay inside the
corresponding two-`hello` ranges. A fixed public milestone schedule
needed **2,247,305 ns** of uniform error, set by request forwarding.
The receive-aware forwarding schedule needed **2,203,685 ns** on its
six phases, set by response forwarding. Each run made 22 observed socket
calls. Offer payloads were 4,670, 4,669 and 4,668 bytes in capture order;
the offer is exchanged before the client reads its prompt. These are
post-hoc fits to three successful runs under one observer. The result
does not establish a worst-case clock envelope or a population advantage.
[Comparison data](timed-poll-boundary64-fixture/timing-comparison.json) ·
[Repeated hello launch](timed-poll-repeat-hello-fixture/replay.json)

Reproduce the comparison from the root in the pinned proof environment:

```sh
source scripts/env.sh
d=proof/v3-oblivious-inference
python3 -B "$d/compare_public_timing.py" "$VERIFIER" \
  "$d/timed-poll-public-eof-fixture" "$d/timed-poll-boundary64-fixture" \
  "$d/timed-poll-repeat-hello-fixture" --case hello --case boundary64 --case hello
```

### Held-out public forwarding forecast

The forecast was frozen on main at commit `6f93c914` before the fourth
launch completed. It uses three previously recorded launches. Starting at
challenge forwarding, it predicts each receive from its own previous send
time plus the midpoint of the observed transit range. It predicts the
next send at the later of predicted receive and the public target. EOF
uses the last send-to-EOF gap. Scoring replays the signed offer and
rejects calibration launches and different policies.
[Frozen plan](timed-poll-boundary64-fixture/forward-clock-plan.json) ·
[Scorer](forward_clock.py)

The fourth non-debug launch used the same public 64-byte input as the
second launch. It produced the reference two-token result and made 22
observed socket calls. Four of seven milestones fell below their
forecast intervals. Request, response, receipt and EOF were early by
828,725 ns, 900,390 ns, 959,324 ns and 959,140 ns respectively,
measured from the lower endpoints. The largest absolute error from
a point prediction was 3,196,155 ns at request forwarding. Thus the
frozen envelope fails as a universal timing constraint, even on a
repeated public input. These measurements do not identify a secret
dependency or estimate a probability of coverage.
[Held-out score](timed-poll-held-out-boundary64-fixture/forecast-score.json)

For the serial stage model, Verus proves the exact reachable interval
by induction. If the previous interval is [L,H], transit is in [a,b],
the target is T, and e and d bound early and late forwarding, the new
interval is [max(L+a,T−e), max(H+b,T)+d]. Completion must also follow
receipt. Every integer in the new interval has a predecessor allowed
by these constraints. An observer testing readiness at time k can
separate two feasible completions exactly when L ≤ k < H.

For a single observed integer timestamp with N feasible values, a
uniform simulator has worst-case distinguishing advantage 1−1/N
against point laws supported there. The bound is sharp. Every candidate
finite sampler assigns probability at most 1/N to some feasible time,
and an equality test for that time witnesses the gap against its point
law. More generally, if a fraction α of a finite original law lies in
the interval, the uniform simulator's advantage is at most 1−α/N.
The frozen response interval has 4,407,370 nanoseconds counted
inclusively. Even assuming full coverage, the sharp support-only bound
is about 0.999999773 for that timestamp. This calculation describes
uncertainty about the original law and does not quantify leakage in
the application. It does not compose into a transcript bound.
[Clock proof](forward_clock.rs)

Run in the pinned proof environment with the public offer verifier:

```sh
d=proof/v3-oblivious-inference
plan="$d/timed-poll-boundary64-fixture/forward-clock-plan.json"
python3 -B "$d/forward_clock.py" freeze "$d/timed-poll-boundary64-fixture/timing-comparison.json" | cmp - "$plan"
python3 -B "$d/forward_clock.py" score "$VERIFIER" "$plan" "$d/timed-poll-held-out-boundary64-fixture" --case boundary64
```

### Separate absolute deadlines for cancellation and response

The shared 180-second target leaves the service free to write as soon as
post-poll processing finishes. In the split-deadline development image, the
final request read arms two guest-monotonic targets from one sample.
The cancellation poll keeps its 180-second target. The first response
write and the armed finish path wait until 181 seconds. Interrupted waits
reuse their original target. A late response waits only until it becomes
eligible. The extra second is a chosen public budget for poll lateness,
reply preparation and sealing. Its adequacy for every schedule is open.
[Service implementation](separate_deadlines.rs)

For two executions with the same anchor, if both reach the write gate by
181 seconds they have exactly the same eligibility time. If either
overruns, only the part of the readiness difference above the target
survives. On an ordered common sequence of dispatch opportunities the
first observed gate returns differ exactly when an opportunity falls
between the two eligibility times, including the earlier endpoint and
excluding the later. The proof permits the observation to stop before
either return. Translating that result into equal host observations
requires accounting for dispatch, clock mapping, and subsequent socket
delivery. The worst-case application advantage is still 1.
[Timing theorem](poll_release.rs)

The linked check traces the same deadline cell through the producer and
response stream, the 180- and 181-second absolute targets through the
waits, and successful waits to the cancellation poll and response writes.
It compares 4,011 inference instruction sites against the pinned
absolute-poll service. Rebuild with the following commands in the pinned
environment. Use the measured timed-request client for launch.

```sh
d=proof/v3-oblivious-inference
bash "$d/build.sh" /tmp/v3-split --integer-divider --timed-request --timed-response --borrowed-records --timed-poll --absolute-poll --separate-deadlines
python3 -B "$d/check_separate_deadlines.py" "$ABSOLUTE_SERVICE" /tmp/v3-split/output/target/x86_64-unknown-linux-musl/release/nitro-service
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent "$d/poll_release.rs"
```

The previous single-deadline image provides a check on the size of the
guard. On its signed `hello` run the host bracket lasted 179,998,099,601 ns.
Assume that guest elapsed nanoseconds from arming to readiness are at
most the host bracket times (1 + e/1,000,000), with zero additive
allowance. At e = 20 ppm this places readiness within 1,699,562 ns of
the nominal cancellation target on that run. The greatest integer e
for which the bracket forces readiness by the proposed 181-second
target is 5,566 ppm. This is a sensitivity calculation on the prior
launch. The model has no measured universal clock rate or worst-case
readiness guarantee. [Prior host bracket](absolute-poll-fixture/replay.json)

On the new image the 64-byte public boundary fixture returned `2 +`
and the host bracket lasted 180,998,421,763 ns. Its 1,578,237 ns
shortfall against 181 guest seconds rules out a shared unit-rate clock
with zero allowance for this bracket. Under an assumed 20 ppm excess
and zero allowance, the maximum compatible guest lateness beyond the
new response target is 2,041,731 ns. Zero lateness is compatible as
well. The observation brackets the write and does not directly timestamp
reply readiness. [Signed boundary replay](separate-deadlines-boundary64-fixture/replay.json)

At a stopped host observation, the split-deadline theorem also accounts
for the first response read. Each side has its own map from gate dispatch
to the host read, including an absent return. On common ordered dispatch
opportunities, a difference in the observed response time requires a
dispatch opportunity between the two eligibility times or different
transport results at the reached dispatch. The private cancellation
status additionally depends on poll dispatch, errors and whether the
recipient has received it by the cut. This criterion admits different
orders of readiness at poll and write. It does not assume identical
transport behavior at unvisited dispatch times.

A second non-debug launch paired these service gates with the trusted
public-EOF recipient schedule. It returned `Hello!` to the five-byte
prompt `hello`. The host request-to-first-response bracket lasted
180,997,747,108 ns. The recipient staged all six answer bytes
999,876,670 ns before its public write target. Its write began 88,977 ns
after that target and finished 106,447 ns after it. Signed offers,
fixed encrypted frame widths and receipt digests replay on both
launches. Each run restored its original hugepage count and ended with
no running enclaves.
[Signed public-EOF replay](separate-deadlines-public-eof-fixture/replay.json)

```sh
python3 -B "$d/replay_session.py" "$VERIFIER" "$d/separate-deadlines-boundary64-fixture" --fixture-case boundary64 --require-private-pipe
python3 -B "$d/replay_session.py" "$VERIFIER" "$d/separate-deadlines-public-eof-fixture" --require-public-eof
```

### Exact cancellation cost at adaptive observations

For the poll/response projection, the coupled cost now counts exactly
the trials where the stopped observation histories differ. A transient
event between polls costs nothing if both polls return the same decision.
A poll error on one side and a cancellation event on the other can also
produce the same observable rejection. Different decisions only count
once the recipient can see them. Differences in response timestamps,
response visibility and private delivery presence still count at any
reached cut where they change the view.

The two original worlds can have different event functions. Each computes
its own poll decision from its own events at the actual sample time.
Induction shows that replacing just the internal decision representation
preserves its entire adaptive stopped trace. The first unequal observation
persists even if the policy then chooses different actions or stops on one
side. Thus the existing finite coupling bound can use the exact mass of
unequal projected traces for those two worlds. Evaluating that mass in
the deployment still requires their original joint observation laws.
[Stopped poll and response theorem](poll_release.rs)

### One-way shutdown during the split response deadline test

A non-debug launch of the split-deadline service processed the public
prompt `hello`. After forwarding the complete request, a loopback proxy
targeted a write-direction shutdown 180.5 seconds later on its host clock.
The shutdown began at +180.600155668 s and returned at +180.600232421 s.
The proxy started forwarding the complete response 406.498104 ms after
shutdown returned. The proxy times describe its TCP endpoint. They do
not order the guest poll against the time the shutdown became effective
at the guest.

The signed offer binds the run to its measured enclave. Replay of the
relay's two syscall traces shows the request reached the addressed
vsock, its write direction was shut down, and **zero receipt bytes**
were forwarded on it. The client still completed its local 36-byte
receipt and the public-EOF recipient delivered all six bytes of
`Hello!`. The linked receipt reader starts with an empty four-byte
header cursor. The native cursor check follows EOF to frame failure
and a false confirmation return. Replaying the relay with one forwarded
receipt byte or a full receipt both failed. Cleanup restored the initial
hugepage count and left no enclave running.

A simulator that suppresses private delivery when the service receives
zero receipt bytes disagrees on this execution. A simulator can still
use the public client-side EOF and its own transport state. This run
establishes reachability and gives no worst-case probability of disagreement.
[Signed replay and relay evidence](separate-deadlines-half-close-fixture/replay.json) ·
[Native empty-receipt check](check_empty_receipt.py)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/session.py" launch --stage-public-eof --response-half-close "$IMAGE" "$CLIENT" "$OUT"
python3 -B "$d/replay_cut.py" "$VERIFIER" "$d/separate-deadlines-half-close-fixture" "$SERVICE" "$Z3"
```

### Recipient observations from an independent public clock

A local reference pipe observed its own socket EOF, waited for the public
one-second write and 1.1-second close deadlines, and held a six-byte
fixture answer for the recipient. It used no archived timestamps to
schedule its operations. Its write started 1,102,458 ns after the write
target and its close started 211,322 ns after the close target. These
times come from a separate Linux process, outside the enclave.
[Reference capture](public-eof-reference-probes.json)

Comparing relative to each run's EOF, the reference pipe agreed at the
before-write probe in both split-deadline `hello` archives. At each
archived after-write probe the reference still had zero bytes. At each
final probe the reference still had a writer while the archived pipe
reported hangup. These are comparisons at the same elapsed time. The
reference did not get to choose its observation time after its own write
or close. [Replay and intervals](public-eof-probe-comparison.json)

For a single atomic write of a nonempty record, followed by a last-writer
close with no intervening reads, the count and hangup flag distinguish
three states. The proof finds the exact set of possible states at any
integer cut when the operation times are known only through syscall
brackets. Replay classifies every cut from EOF through the archived final
probe as certainly equal, certainly different, or unresolved. The
certainly different regions total 1,023,794 ns for the ordinary session
and 918,633 ns for the interrupted session. These are widths in the two
recorded comparisons. Turning them into a probability would require a
law for choosing a probe and for the original executions.
[Probe proof](recipient_probes.rs)

Inverting all six archived observations gives inclusive delays of
0–142,095 ns for writing and 0–112,129 ns for closing, relative to the
respective nominal deadlines. Every pair in that rectangle reproduces
the three observed states in both sessions. A zero-delay schedule
therefore passes the sampled states, yet its state provably differs from
the ordinary session for 179,939 integer cuts and from the interrupted
session for 253,885 cuts. Matching the sampled states leaves those
opportunities visible to a differently timed observer. This comparison
models a non-consuming snapshot, on a pipe with the same protected
record. It does not cover a read that drains the pipe or a probe made of
two syscalls that straddle a transition.

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/compare_recipient_probes.py" capture
python3 -B "$d/compare_recipient_probes.py" score "$VERIFIER" "$d/public-eof-reference-probes.json" "$d/separate-deadlines-public-eof-fixture" "$d/separate-deadlines-half-close-fixture"
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent "$d/recipient_probes.rs"
```

### Inverting consuming recipient reads

For a pipe with one atomic publication and one later last-writer close,
the protected record and the bytes already consumed determine the next
read result in each of three phases. A positive demand on an empty open
pipe returns EAGAIN. An empty closed pipe returns EOF. A zero demand
succeeds with zero bytes in every phase. At any probe the phases that
could give its observed reply form a contiguous interval, including an
empty interval for an impossible reply.

The read theorem recovers exactly the write and close times compatible
with a sequence of such replies. It advances the cursor by the bytes
actually returned, allows each syscall to take effect anywhere from entry
through return, and retains one pair of event times throughout the trace.
For non-overlapping calls, the witnesses for successive syscalls occur
in call order. The theorem also handles byte-count and readiness queries
as separate operations. The native fixture scorer inverts the consuming
reads and independently checks the count and readiness observations.
The addressed-pipe refinement checks the translation of partial reads,
EAGAIN, EOF and zero demands to the application's private replies.
[Read theorem](recipient_probes.rs) · [Addressed-pipe refinement](reader_tail.rs)

A non-debug split-deadline launch exercised consuming reads during a
one-way transport shutdown. The staged recipient read the pipe before
publication and got EAGAIN. After publication it read `He`, observed
four unread bytes, and read `llo!`. A further positive demand got EAGAIN
until last-writer close, after which it got EOF. The local receipt was
complete and the relay's addressed vsock accepted zero receipt bytes.
[Signed run, native receipt check and read fit](separate-deadlines-consuming-fixture/replay.json)

The prior independent reference writer started at +1,001,102,458 ns
relative to its public EOF. In the new run the two-byte read had already
returned at +1,000,154,735 ns. No pair of event times in that reference's
write and close brackets can reproduce even the first two consuming
calls. This comparison holds the reference's recorded dispatch times
fixed and applies the observed demands to its pipe state; it does not
assume that running a different reader leaves the actual OS scheduler
unchanged. Among schedules with the public deadline floors, the five
calls allow write delays from 0 through 154,735 ns and close delays from
0 through 152,211 ns. The earlier non-consuming probes alone give
different constraints. Neither sequence measures the probability of
disagreement under the original laws.
[Reference comparison](separate-deadlines-consuming-fixture/reference-comparison.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/session.py" launch --consume-recipient --response-half-close "$IMAGE" "$CLIENT" "$OUT"
python3 -B "$d/replay_cut.py" "$VERIFIER" "$d/separate-deadlines-consuming-fixture" "$SERVICE" "$Z3"
python3 -B "$d/compare_recipient_probes.py" score "$VERIFIER" "$d/public-eof-reference-probes.json" "$d/separate-deadlines-consuming-fixture"
```

### Dispatch laws for adaptive consuming reads

For each recorded syscall, the possible dispatch rectangle allows any
instant from entry through return. A smaller rectangle forces the reply
even at both endpoints. The phases giving the reply are contiguous, so
both endpoints suffice for every intermediate instant. Intersecting these
conditions while advancing the cursor bounds the probability of the
entire read history. The policy chooses each next command using its own
earlier replies. The clock selecting the syscall instant can depend on
the sampled write and close times. For two separately weighted original
laws, the proof also sums their common guaranteed mass over distinct
stopped reply histories. Trials outside the credited rectangles or clock
conditions remain in the denominator. The resulting advantage upper bound
for any test of these replies is one minus the common credited fraction.
[Schedule and stopped-law proof](recipient_schedule.rs)

On the signed five-read fixture, write delays through 150,114 ns and
close delays through 149,407 ns force all the observed replies when the
calls use their recorded windows. With independently uniform integer
delays from 0 through 999,999 ns, the match probability lies between
2.242838192% and 2.3552676032%. Keeping those uniform marginals while
allowing arbitrary dependence gives conservative bounds of 0% and
15.2212%. Delays from 0 through 99,999 ns force the observed sequence
for every pair. The chosen delay distributions illustrate the theorem.
The signed run supplies the syscall brackets, not a deployment law.
[Probability replay](separate-deadlines-consuming-fixture/dispatch-probability.json)

Two possible slots already show why dependence matters for security.
Let each of writing and closing be equally likely to take its early or
late slot. A recipient first tries to read the whole record between the
two write slots. Between the two close slots it polls readiness if that
read returned EAGAIN, or reads one byte if it drained the pipe. It can
tell whether both events chose the same slot. One law pairs equal slots
and another pairs opposite slots. They have identical marginal timing
laws and this test has acceptance gap 1. If a single simulator must cover
all such balanced two-slot laws, its sharp worst-case bound is 1/2.
Independent slots attain it for every Boolean test of the pair. The
bound concerns uncertainty about dependence in this model; the
deployed process has additional observations and unknown timing laws.
A Linux pipe check replays all four event orders with the public fixture
answer. [Event orders and results](dispatch-dependence.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/score_recipient_schedule.py" "$VERIFIER" "$d/separate-deadlines-consuming-fixture" --width-ns 100000 --width-ns 1000000
python3 -B "$d/check_dispatch_dependence.py"
```

## Adaptive probes with hidden release targets

The recipient can count unread bytes, poll readiness, or issue consuming
nonblocking reads. It may stop at any time and choose its next command and
probe time from earlier replies. Both executions share the public EOF anchor,
genuine protected record, and two independent uniform integer target offsets.
The public write and close windows are disjoint. The target draws are hidden
from the recipient while it chooses probes.

For a budget of B probes, window widths Ww and Wc, and maximum write and
close lateness Dw and Dc (all times in ticks), every test of the stopped
history has advantage at most

```text
min(1, q + B × (Dw/Ww + Dc/Wc)).
```

Here advantage is the absolute difference of test acceptance probabilities.
The bound permits correlated delays in the two executions and delays that
depend on both tickets. For the pipe history, q is the probability that either
execution violates event order or a lateness limit. The first probe at or
after a target can distinguish the dispatches only inside that target's delay
window. Before write the recipient has seen no data. To bound close exposure,
fix the write target and run the policy with close suppressed. Each of its B
probe instants then covers at most Dc possible close tickets.
[Verus proof](adaptive_dispatch.rs)

For full application views, the theorem charges q once for the union of those
timing violations and any failure to reproduce either original stopped view
from a common state machine driven by pipe replies. Applying it requires the
correct original execution distributions and a simulator using only permitted
information. A host-visible clock, interruption, or scheduling decision that
differs outside the reconstructed history contributes to this obligation.
With five probes, 256 ms windows and 1 ms lateness limits, the additive term is
5/128 (3.90625%). The unrestricted game supplies neither that probe budget
nor a deployment bound on q.

The split-deadline service was exercised with `--public-eof-jitter` and
`--response-half-close`. In one signed non-debug launch the client returned
`Hello!`. The measured syscall brackets place write 88,347–104,143 ns after
its target and close 85,944–96,533 ns after its target. The audit records
the tickets after the run. The probes in this capture are sequenced with
the writer. This single observation establishes neither a lateness tail
probability nor independence from a host observer.
[Archive and replay output](separate-deadlines-public-jitter-fixture/replay.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/replay_cut.py" "$VERIFIER" "$d/separate-deadlines-public-jitter-fixture" "$SERVICE" "$Z3" --require-target-jitter
```

## Public wake arguments for release

In the original randomized launcher each sleep duration depended on the
selected ticket. The current `--public-eof-jitter` collector instead issues
1,025 Linux absolute monotonic sleeps per window. The arguments follow the
public EOF timestamp in 250 µs steps across both 256 ms windows. The writer
releases at the first scheduled tick at or after its target, then finishes the
rest of that public sequence. A signal interruption retries the same absolute
deadline. The trusted collector still stores the draws and the host can observe
the effects and timing of writing and closing.

For arbitrary write and close tickets the checked model gives identical timer
arguments through every prefix with common sleep results, including retries.
Each action occurs at exactly one selected grid index on successful progress.
Rounding adds at most 249,999 ns to the nominal target. The dispatch lemma
therefore permits 750,001 ns after the selected wake for each action in the
earlier 1 ms example. Establishing the post-wake latency and other full-view
conditions on the deployed platform remains necessary.
[Schedule proof](wake_schedule.rs) · [Collector timers](public_ticks.py)

The kernel-trace control checks every absolute deadline and the two callback
positions for each of three ticket pairs. It includes the first and last ticks,
an exact interior boundary and a target one nanosecond past that boundary.
The control traces the release loop locally. The Nitro replay separately
checks the measured start and return against the selected grid points. In
the non-debug half-close run, the six-byte answer was written 60,267–71,426 ns
after the selected write tick. The last writer closed 59,542–70,192 ns after
the selected close tick. The launch attests the service image. The collector
supplies the host-clock measurements.
[Session replay](separate-deadlines-public-wakes-fixture/replay.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/check_public_ticks.py"
python3 -B "$d/replay_cut.py" "$VERIFIER" "$d/separate-deadlines-public-wakes-fixture" "$SERVICE" "$Z3" --require-public-wakes
```

## Fixed-size release draw

The current public-EOF collector requests three bytes with one call to
`os.urandom(3)`. Two disjoint ten-bit fields choose the write and close
indices in 0 through 1,023. The high four bits are unused. Each window
still makes all 1,025 absolute sleep requests, including the last public
tick after the last eligible index. Index 0 selects the start of the
window. The windows begin 1 s and 1.4 s after the public EOF anchor. The
post-run replay checks both indices and both deadlines against the recorded
word. Earlier nanosecond-ticket captures retain their original replay rules.

The inverse map has exactly sixteen words per index pair. The counting
theorem sums any acceptance or residual test over the raw-word law and
proves that its numerator equals sixteen times its slot-grid count. Thus hidden
uniform bytes give two independent uniform slots with no rejection sampling.
The fixed entropy request is a statement about the collector interface.
The trust assumptions concern the random bytes, their availability to the
recipient, and the host observations allowed during sampling. The checker
exercises the actual Python decoder on every three-byte word.
[Decoder](public_ticks.py) · [Exhaustive check](check_release_slots.py)

Let B be the probe budget and Dw and Dc the allowed write and close lateness
in nanoseconds after their selected wakes. For any stopped test the bound is

```text
min(1, q + B × (ceil(Dw / 250000) + ceil(Dc / 250000)) / 1024).
```

The proof keeps each adaptive probe's actual nanosecond time. Each instant
can intersect at most one selected slot per 250 µs of positive lateness,
rounded up. A probe exactly at the far end of a delay interval observes
the completed transition. If lateness is zero the term for that event is
zero. Previous replies may determine later probes and each arm's actual
dispatch delays may depend on both slots. The common release windows
and protected record must agree across arms. The full-view residual q
covers unequal dispatch pairs with bad event order or delays beyond the
selected limits, plus either original view differing from the common
driver's reconstruction. If both arms write and close at identical times,
a long common pause alone contributes zero, whatever its duration. Applying
the theorem to the service still requires the correct execution laws, a
permitted simulator and a bound on q.
[Slot counting and full-view theorem](release_slots.rs)

| Maximum delay after each selected wake | Additive term for five probes |
| --- | --- |
| 0 | 0 |
| 250 µs | 5/512 (0.9765625%) |
| 750 µs | 15/512 (2.9296875%) |
| 1 ms | 5/128 (3.90625%) |

A non-debug half-close launch returned `Hello!`. The collector recorded
word `db4f52`, selecting slots 850 and 723. Its write syscall fell
59,562–70,293 ns after the selected wake and its close syscall fell
59,223–69,671 ns after its selected wake. These are host-clock brackets
for one execution. The replay validates the signed service offer separately.
[Signed-session replay](separate-deadlines-slot-draw-fixture/replay.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/check_release_slots.py"
python3 -B "$d/replay_cut.py" "$VERIFIER" "$d/separate-deadlines-slot-draw-fixture" "$SERVICE" "$Z3" --require-slot-draw
```

## Recipient probes by completed wake count

The synchronous collector executes a selected write or close after its
own timer returns and before it starts the next wait. Number the successful
timer returns starting at one. The write is bracketed by returns
`1 + write_slot` and `2 + write_slot`. The close is bracketed by
`1026 + close_slot` and `1027 + close_slot`. A probe can see either side
of an event while its completed-wake count equals the first of the two
bracketing indices. At every other count the order alone determines the
pipe phase. These statements apply on the successful, single-write,
single-close path. The event ordering can break ties in clock readings.

For B adaptive recipient probes and uniform hidden slots, the stopped
test bound is `min(1, q_order + 2B/1024)`. The test may stop early and
may read an arbitrary number of bytes in each command. The two arms may
answer differently anywhere inside a selected interval. There is no limit
on the duration of a wake, the time between wakes, or the time a syscall
takes inside its interval. Before the write, the driver follows a path
independent of the write slot. Once the write slot is fixed, the
corresponding path with close suppressed is independent of the close slot.
Each probe on either path can select at most one index for that event.

The original-source theorem executes each arm from its own private state.
It charges q_order once for the union of reached deviations in either arm.
Those include a different initial projection, a different next probe or
stop, a backwards count, a wrong pipe reply outside the active release
intervals, or a different public state after processing a reply. The
projection must retain the original test's full view, including permitted
timestamps. The common driver may retain wall-clock observations and
adapt future choices from previous replies. It must generate those
observations without looking up the hidden slots. The terminal test may
inspect both slots after stopping. They can be included in the post-run
audit without feeding them back into the next probe. If a delayed callback
changes an observable timestamp or how many wakes have returned at a probe,
that change can still contribute to q_order. A numerical deployment claim
requires the original laws, a legal simulator, and a bound on those reached
deviations. [Original-source and event-order proof](wake_order.rs)

The diagnostic launcher traces only the collector process. It records raw
write arguments, close returns and absolute sleeps. The replay checks all
2,050 deadlines against the collector's monotonic origin and public EOF,
the successful bounded write, and the close on the same descriptor. The
archived interval elides buffer pointers. The trace supplies host-side
ordering evidence. The signed offer separately authenticates the service.

In the non-debug half-close run the collector wrote six bytes on descriptor
5 between returns 464 and 465, then closed descriptor 5 between returns
1,349 and 1,350. The public EOF replay decoded slots 463 and 323, respectively.
The fresh launch returned `Hello!`.
[Kernel trace and signed replay](separate-deadlines-wake-order-fixture/replay.json)

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/session.py" launch --public-eof-jitter --trace-public-wakes --response-half-close "$IMAGE" "$CLIENT" "$OUT"
python3 -B "$d/replay_cut.py" "$VERIFIER" "$d/separate-deadlines-wake-order-fixture" "$SERVICE" "$Z3" --require-wake-order
```

## Executable simulator for a public wake count

Given g successful timer returns, the public scheduler grants the write
when g exceeds `1 + write_slot` and grants the close when g exceeds
`1026 + close_slot`. Earlier callback opportunities have finished by then.
The scheduler retains one three-byte word for the session. It takes no
answer bytes, output length, completion signal or private query as input.
The recipient's environment may choose its next probe from the replies
delivered to its own address. [Verified executable rule](wake_simulator.rs)

The port proof begins with the genuine bounded record held for its
recipient and an empty open output pipe. It runs the inherited ideal
publisher and receive port, decodes their returned rows, and advances the
environment from those rows. It handles partial reads, empty reads,
EAGAIN, EOF, byte counts and readiness. The refinement iterates through
any finite adaptive stopping budget. With a common nondecreasing public
progress driver the simulator has zero deviation from the order model.
The staged comparison therefore bounds every stopped test by
`min(1, q_real + 2B/1024)`. Here q_real covers the real arm's reached
initial, scheduling, pipe-reply or public-state deviations. For a full
test, the driver still has to reproduce its allowed wall-clock and transport
history. It may use public observations and its own coins. A future or
private observation cannot supply a wake count.
[Application port comparison](recipient_simulator.rs)

The diagnostic recipient requests FIONREAD at wake 512. If it reads zero
it requests FIONREAD at 768. Otherwise it polls readiness at 1538. All
three call sites precede that wake's callback and use the wake count and
earlier reply alone. With a common nonempty record the simulator and the
successful serial collector give identical probe replies for every slot
pair, even when the final audit discloses the word. This pathwise result
concerns the two-probe history. The first signed replay returned `Hello!`;
the recipient counted zero bytes at 512 and six at 768. The kernel replay
checks the probe choices, descriptor, returned values, write and close
among all 2,050 wakes. [Signed replay](separate-deadlines-adaptive-wakes-fixture/replay.json)

The 64-byte boundary fixture returned the three-byte record `2 +`. Its
first count was three, so it took the other branch and sampled readiness at
wake 1538. The kernel returned mask 17, indicating readable data and a
closed writer. [Boundary-input replay](separate-deadlines-boundary-adaptive-wakes-fixture/replay.json)

The event-order lemma extends the match beyond these particular probe
times. For a recipient sampled before the callback of its current wake,
the physical pipe phase is the conservative phase at every such probe.
Induction gives identical stopped states for any finite adaptive sequence
when the reached real public driver steps agree, non-boundary replies
meet the pipe contract, and boundary replies reflect that phase. Under
these conditions the additive probe-budget term is zero. For a general
recipient that can probe on either side of the current callback, the
earlier budget bound continues to apply.

Changing the simulator to grant immediately when the selected timer returns
gives an exact total variation distance of 1/1024 on the same probe history.
The checked acceptance-count identity holds for every Boolean test and the
test accepting two empty counts attains that distance. Exhausting the
1,048,576 slot pairs gives a distance of 2,559/1,048,576 when the final
word is also visible under immediate grants. The conservative simulator
matches every pair under both observation choices.
[Exact count proof](wake_simulator.rs) · [Executable replay](wake_gate_replay.rs)

```sh
d=proof/v3-oblivious-inference
source scripts/env.sh
"$ZDR_VERUS" --edition=2021 --compile --no-cheating --triggers-mode silent "$d/wake_gate_replay.rs" -o /tmp/v3-wake-gate
/tmp/v3-wake-gate 9f8627
python3 -B "$d/replay_cut.py" "$VERIFIER" "$d/separate-deadlines-adaptive-wakes-fixture" "$SERVICE" "$Z3" --require-adaptive-probes
```

The replay word reproduces the fixture under the proof coupling. With no
argument the executable samples its own word.

## Release simulation from public EOF and monotonic time

The staged-output simulator chooses its own three-byte release word. Given
public EOF time and a subsequent monotonic clock reading, it computes whether
to grant publication and closure. It uses 1,024 possible slots for each event,
spaced 250 µs apart. Publication starts at EOF + 1 s and closure at EOF + 1.4 s.
The simulator places each transition 125 µs after its selected grid point.
This offset is a design choice. The addressed port supplies the genuine record.

For a nonempty undrained record, consider a recipient that checks the byte
count at EOF + 1,127.875 ms. On zero it checks the count at +1,191.875 ms.
Otherwise it polls readiness at +1,528.125 ms. Assume uniform independent
slot indices, real dispatch between each nominal deadline and 125 µs later,
and probe times in both arms between the requested instant and 124,999 ns
later. Then the two reply histories agree for **every** release word. With
a 250 µs probe allowance, at most 2,560 of 1,048,576 slot pairs can differ.
The bound is sharp for a test given the release word after the probes.
Including envelope failures of probability at most q gives a bound of
min(1, q + 5/2048) on this recipient test. Earlier transport observations,
the law of the public clock and any additional observer timestamps require
their own accounting before applying a bound to the entire interaction.
[Clock model and counting proof](clock_simulator.rs) · [Addressed recipient refinement](recipient_simulator.rs)

In two signed launches both replies matched for every possible instant within
each measured syscall bracket for the sampled word. The 64-byte prompt took
the zero-count branch and both probes finished within the 250 µs allowance.
The hello prompt took the readiness branch and both brackets exceeded the
allowance. A separate kernel trace confirms the hello reader's waits and
probe results. The two runs establish neither a uniform dispatch limit nor
a population value of q.
[Boundary replay](separate-deadlines-boundary-clock-probes-fixture/replay.json) · [Hello replay](separate-deadlines-clock-probes-fixture/replay.json)

Compile `wake_gate_replay.rs` with the repository Verus compiler and
`--compile --edition=2021`. Run the binary with `--clock 0 random` and
supply one monotonic nanosecond timestamp per input line to read the two grant
flags. For the signed archives use `replay_cut.py` with
`--fixture-case boundary64 --require-clock-probes` for the boundary case
and `--require-clock-trace` for hello.

## One addressed readiness disclosure

The protected caller allocates one latch for an authenticated address and epoch
and binds it to the request, model and a public deadline chosen in advance.
A protected publication uses the genuine 16-byte wire record before decoding
it into recipient text. The latch accepts the first such record committed
strictly before the deadline. The first checkpoint observation at or after
the deadline emits its presence bit. A delayed callback cannot turn a late
commit into an on-time commit. Earlier observations and repeated callbacks
emit nothing. Once sampled, this latch accepts no further records.

The simulator receives the bit from the ideal functionality. With the same
public grant decision, its choice of whether to release at this checkpoint
is pointwise equal to the real eligibility decision for every genuine record,
including a private zero-token status. This removes the need for a distribution
on readiness in this decision. Execution of the grant can still diverge.
Applying the interface requires one protected latch per authenticated epoch,
ordered commit and sampling with faithful public timestamps, and a host-visible
event with the original timing law. The signed collector fixtures exercise
the clock-driven recipient under the earlier interface. They do not exercise
this disclosure. [Checkpoint implementation and proofs](readiness_checkpoint.rs)

## Native trusted-client checkpoint

The `--timed-request --readiness-checkpoint` overlay creates one worker for
the authenticated request and one protected response slot. The checkpoint
is set before launching the client. Once the prepared request reaches the
adapter before that deadline, the worker receives the authenticated response
and checks its 16-byte body. A valid one- or two-token answer and the canonical
zero-token status both qualify. The latter represents a padded private refusal,
failure, or cancellation. A channel error with no padded body leaves the slot
empty. The wire proof establishes that **every genuine V3 record qualifies**,
including malformed-request and cancellation results, given the model's
embedding table size.

The worker reads the monotonic clock under the slot mutex. It commits only
if that reading precedes the cutoff. The timer thread sleeps to the absolute
deadline, takes the slot under the same mutex, and sends the presence bit
as one byte on a dedicated local datagram socket. The proof covers both
orders of lock acquisition, ties, delayed sampling and an absent record.
Only the saved response can subsequently reach text decoding and private
output. The scope joins the worker even on a miss, so protocol completion
and client termination can occur later.

The executable check verifies the measured worker's record qualification
branches, all paths in its private reply parser, the strict cutoff comparison,
the timer retry loop, and the one-byte send instruction sequence. It rejects
a change that suppresses a padded error. The clock model assumes faithful
monotonic readings representable in nanoseconds, a successful timer wait
and mutex serialization. Stops before enrollment or during a syscall,
datagram delivery time, worker join, and later output remain part of the
application experiment. The dedicated datagram is observed by the local
fixture process. The Nitro signature authenticates the service offer.

```sh
d=proof/v3-oblivious-inference
bash "$d/build.sh" /tmp/v3-checkpoint-build --timed-request --readiness-checkpoint
client=/tmp/v3-checkpoint-build/output/target/x86_64-unknown-linux-gnu/release/nitro-client
python3 -B "$d/check_client_checkpoint.py" "$client" .tools/verus/verus-x86-linux/z3
python3 -B "$d/session.py" launch --checkpoint ready "$SEPARATE_DEADLINES_IMAGE_DIR" "$client" "$READY_OUT"
python3 -B "$d/session.py" launch --checkpoint miss "$SEPARATE_DEADLINES_IMAGE_DIR" "$client" "$MISS_OUT"
```

[Client](client_checkpoint.rs) · [Serialized checkpoint and qualification proof](readiness_checkpoint.rs) · [Measured ready branch](separate-deadlines-checkpoint-ready-fixture/replay.json)

Two non-debug Nitro sessions used the same client, service image, and
`hello` prompt. With a public 210 s checkpoint the client released
`Hello!`; with a public 30 s checkpoint it withheld the answer even after
the encrypted response and its receipt crossed the relay. The local observer
received one byte in each session, 366,176 ns and 391,362 ns after the
respective deadlines. Both archives replay with `replay_session.py` and
the pinned offer verifier. The measured latenesses do not establish an
upper bound for other runs. [Measured deadline miss](separate-deadlines-checkpoint-miss-fixture/replay.json)

## Exact arrival time of the readiness bit

Fix the public prefix, reached checkpoint and disclosed bit. Suppose the
receiver can distinguish each of the `k` integer timestamps in a public
window. Over all in-window laws, the smallest worst-case distinguishing
advantage for that timestamp is **1 − 1/k**. A simulator attains it by
drawing uniformly. For any competing simulator the real law can put all
its mass on the least likely timestamp. Testing that single timestamp
establishes the matching lower bound. The proof uses finite weighted laws
and permits the competing simulator to sample outside the window.

For example, a guaranteed window from the deadline through 400 µs later,
inclusive, has 400,001 nanosecond values. Its optimal worst-case bound is
400,000/400,001. The two archived receiver delays fit this illustrative
window. They provide no guarantee on its coverage for a third request.
If the real law can miss the window with probability at most q, the uniform
in-window simulator gives an upper bound of max(q, 1 − 1/k) for this
observation, including tests that accept a missing event.

A stronger premise has a precise payoff. Suppose public, justified
probabilities assign a total mass β across the timestamps, and every
allowed conditional law has at least those probabilities in the corresponding
buckets. The simulator reproduces that mass and spreads the remainder
uniformly. The sharp bound becomes **(1 − β)(1 − 1/k)**. The proof covers a
shared randomized continuation that takes the timestamp as input and runs
the rest of the observer's test. Using it for the full application requires
showing that the two original executions have that conditional continuation,
including stops and transport. A marginal histogram pooled across private
inputs cannot establish the per-prefix premise.

The compiled `wake_gate_replay` program accepts `--checkpoint LO HI BIT`
and emits one simulated absolute timestamp and the supplied bit. It uses
fresh 64-bit draws with rejection sampling for arbitrary inclusive windows.
A one-value window and the entire unsigned 64-bit domain are supported.
This samples the simulator's public transcript. Physical delivery to a live
observer still has its own timing law. [Timestamp sampler and minimax proofs](checkpoint_timing.rs)

## Fixed work at the readiness checkpoint

Build the client with `--timed-request --readiness-checkpoint --fixed-checkpoint-record`.
For a complete authenticated response with a 16-byte body, the measured
classifier executes 34 instructions including its return. It reads four
32-bit words at offsets 4, 8, 12 and 0 in that order. A bit-vector proof
over all 128 input bits checks the returned eligibility byte against the
V3 wire predicate. The decoded machine code has no branches within the
predicate and all four data addresses depend only on the record pointer.
The caller takes the same edge to the mutex for every genuine body,
including canonical zero-token statuses. Outer envelope checks, contention,
physical instruction latency and the post-checkpoint text decoder have
separate behavior. Two controls change a load offset and an accepted tag.
Run the check with `check_fixed_checkpoint_record.py CLIENT Z3`.
[Classifier](checkpoint_record.rs) · [Native verifier](check_fixed_checkpoint_record.py)

A non-debug Nitro session ran the fixed-work client on the 64-byte boundary
prompt. It emitted one and returned the genuine three-byte output `2 +`.
The observer recorded arrival 593,147 ns after the 210 s checkpoint. This
exceeds the illustrative 400 µs arrival window above. Replay checks the
signed service offer, addressed receipt and observed TCP transcript.
[Boundary session](fixed-checkpoint-record-boundary64-fixture/replay.json)

## Independent time padding after checkpoint work

Suppose a reached checkpoint yields a pre-padding time somewhere in a public
range of width D ticks (latest minus earliest). After fixing that time, add
an independent hidden uniform offset from 0 through W − 1, with D ≤ W.
For observation of the resulting exact target, the optimal worst-case
advantage is **D/(2W)**. The simulator chooses the earliest or latest
allowed base with equal probability and adds an independent uniform offset.
The proof bounds every test by counting the overlapping parts of the shifted
windows. Testing membership in the earliest window separates the two extreme
laws by D/W, so every simulator has worst-case error at least half that gap.
The construction also works for odd D and a one-tick clock.

For example, a guaranteed 400 µs range of pre-padding work plus 100,000,000
equiprobable nanosecond offsets gives **0.2%** for the exact target. For a
stopped interaction the bound becomes min(1, D/(2W) + q), where q bounds
the chance that the actual full view differs from a shared continuation at
the same target. Applying this requires accounting for earlier observations,
independence of the padding given those observations, and the actual service
and receiver timing after the target. Revealing the raw draw together with
the target reveals the pre-padding time. Even one tick of subsequent
data-dependent delay can produce disjoint even- and odd-timestamp laws.

The offline simulator accepts `--padded-checkpoint EARLIEST LATEST W BIT`.
The measured fixed-work client runs the single-checkpoint protocol. Its
signed measurements do not instantiate this additional random delay or
establish a bound on q. [Timing and stopped-view proof](checkpoint_padding.rs)

## Padded notification in the native client

Build the fixed-record checkpoint client with the additional
`--padded-notification` flag. Eligibility still uses the original public
cutoff. After the client takes the protected slot, it requests four fresh
bytes and schedules a second absolute monotonic wait. Its target is the
original public cutoff plus the low 27 bits of the draw, in nanoseconds.
Only a successful wait permits the one-byte notification. On a uniform
draw there are exactly 32 preimages per target offset. Checked addition
handles timestamp overflow. This profile anchors the target to the public
cutoff, so **the simulator can reproduce the target exactly** for either bit
without estimating when the worker finished. The native checker covers
the fixed classifier, the four-byte entropy read, target mask and overflow
test, timespec conversion, absolute wait with interrupted-call retry, and
the one-byte send after success.

The two-wait construction separates late entry into the second wait from
later delivery. If entry always occurs within L nanoseconds after the
checkpoint, at most min(1, L/134217728) of uniform targets can already
have passed. This holds even when entry depends on the draw. The bound
is sharp for observation of the target and the earliest possible dispatch
time, max(entry, target). For instance, a *guaranteed* 1 ms entry bound
would price this term at about 0.745%. For the full stopped view the proof
also charges divergence from a shared continuation at that earliest
dispatch. Entropy and syscall failures, preceding observations, scheduling
after the target, and subsequent transport need their own accounting.

The signed ready fixture includes a trace of the client main thread's
three absolute waits. An independent reader saved a prefix after the
tracer printed the notification argument and sampled its own monotonic
clock. That prefix establishes entry before the target on this run under
the shared host clock. The observer still received the datagram later.
The fixture records neither a universal entry cap nor the original raw
entropy bytes. [Ready session](padded-notification-ready-fixture/replay.json)

```sh
d=proof/v3-oblivious-inference
bash "$d/build.sh" /tmp/v3-padded-client --timed-request --readiness-checkpoint --fixed-checkpoint-record --padded-notification
client=/tmp/v3-padded-client/output/target/x86_64-unknown-linux-gnu/release/nitro-client
python3 -B "$d/check_notification_target.py" "$client" .tools/verus/verus-x86-linux/z3
python3 -B "$d/session.py" launch --checkpoint ready "$SEPARATE_DEADLINES_IMAGE_DIR" "$client" "$READY_OUT"
```

The compiled simulator accepts `--notification DEADLINE BIT`, with an
optional hexadecimal word for deterministic replay. The simulated timestamp
is the requested notification target. [Client timer](checkpoint_delay.rs) · [Target and stopped-view proofs](checkpoint_padding.rs)


With the same public prompt and a 30 s cutoff the client emitted zero and
withheld the late answer. The kernel requested an offset of 45,574,207 ns.
The independent reader saw the entered wait by 542,095 ns after the cutoff.
The datagram arrived 1,426,305 ns after the requested target. With the 210 s
cutoff the corresponding values were 76,276,894 ns, 1,734,182 ns, and
505,056 ns. These two successful trace replays price the already-past-target
event as zero on the sampled runs. They do not bound its probability across
deployments. [Miss session](padded-notification-miss-fixture/replay.json)

An observer may also sample when the wait *begins*. A repeated trace-file
read in these fixtures obtained an upper bound on entry before receipt.
For a stronger observer that sees exact entry time, two calls can start at
different times and both return on the same target. If k distinct entry
times are possible at each target, the verified finite-law bound for joint
target and exact entry is 1 − 1/k using a uniform conditional entry
simulator. It allows the real entry distribution to depend on the target.
A complete simulation must reproduce the appropriate early observations as
well as the eventual send.

Use `replay_session.py VERIFIER ARCHIVE --require-notification-entry` to
require an independent observation of the entered syscall before its target.
This rejects an archive containing just the completed waits. The native
verifier also checks successful partial entropy reads: each consumes its
returned byte count, advances the buffer by that count and requests the
remaining bytes. A zero-byte read before completion takes the error path.
The all-input target check covers checked overflow and rejects a mask that
drops one more entropy bit.

The 64-byte boundary session exercised the integrated entry watcher. The
ready bit was one and the private output was the genuine three bytes
`2 +`. The observer saw the client in the notification wait by 4,029,581 ns
after the cutoff. Its selected offset was 87,111,816 ns, and the datagram
arrived 918,601 ns after that target. [Boundary replay](padded-notification-boundary64-fixture/replay.json)

## Arm the notification timer before starting the request worker

The `--prearmed-notification` stage adds a one-shot absolute monotonic
timer to the padded-notification profile. The client draws its 27-bit
offset, arms the timer for the public cutoff plus that offset, starts the
protected worker, and reads the timer. After expiration it takes the slot
mutex and emits one readiness byte. The worker uses the original strict
cutoff for committing a genuine padded record. Thus a record that finishes
during the extra wait still misses the checkpoint.

The Verus lemma `move_snapshot` proves equality of the readiness bit and
retained record for any two allowed sample times and worker orderings, given
the same record and commit time. It includes an exact-cutoff commit. Moving
the sample can affect scheduling and hence the commit time in a different
execution. The theorem does not assume two deployments have identical
scheduling laws. [Latch proof](readiness_checkpoint.rs)

The executable notification simulator uses the same timer and randomness
code. After the timer expires it consumes one externally supplied bit and
sends one datagram. Traced tests supply each bit after the expiration read
returns and check the received byte. EOF and malformed input yield no
datagram. The executable simulates this interface only. Worker creation,
network traffic, post-expiration mutex acquisition and observed delivery
time remain visible in the application. [Shared timer](checkpoint_timerfd.rs) ·
[Simulator trials](prearmed-simulator-observation.json)

Validate the built client, simulator, and archived boundary session with

```sh
python3 check_prearmed_client.py CLIENT Z3
python3 check_prearmed_simulator.py SIMULATOR
python3 replay_session.py VERIFIER prearmed-boundary64-ready-fixture --fixture-case boundary64 --require-prearmed-entry
```

The client trace records timer enrollment, thread creation, and the
eight-byte read return. A live observer saw the read in progress before
the cutoff. The notification socket independently records the byte and
its receipt time. The trace omits the sender's write syscall and the read
payload. The pinned native continuation checks the expiration count before
accessing the slot. [Ready boundary session](prearmed-boundary64-ready-fixture/replay.json)

With the same 64-byte prompt the 210 s checkpoint produced one and delivered
the private bytes `2 +`. The 30 s checkpoint produced zero and withheld
the answer. The observed receipt times were respectively 1.479 ms and
1.322 ms past their chosen targets. Both reads were observed in progress
before their original cutoffs. These are individual measurements.
[Missed boundary session](prearmed-boundary64-miss-fixture/replay.json)

## Checkpoint datagrams across a sender stop

A disclosure has two distinct events. The sender can enqueue the byte and the
observer can read it later, even after the sender exits. If the sender stops
while its write is blocked on a full queue, the observer can see no byte from
that epoch. Waiting for the timer alone therefore cannot establish receipt.

The Verus theorem `queued_cut` takes the protected latch, an arbitrary
initial FIFO containing only unrelated messages, and an adaptive public
queue driver. At every finite prefix the ideal driver supplied with the
permitted bit has exactly the same queue and receive history as the real
driver supplied with the latch result, provided the two use the same
actions and capacities at equal states. The concatenation of received and
queued messages contains the addressed byte exactly once after admission,
and zero times before admission. A sender stop preserves already queued
messages. Provenance is a model label. The fixture socket carries the byte
alone. This proof covers a live receiver and one notification writer for
the epoch. Establishing equality of the deployed scheduling laws, including
when the sender first attempts its write, remains open.
[Queue invariant](checkpoint_queue.rs) · [Latch composition](readiness_checkpoint.rs)

Four Linux trials filled the receiver with 513 unrelated datagrams and
witnessed the pinned simulator inside a one-byte write to a socket. For each
allowed bit, killing the blocked sender left only the fillers. Freeing one
slot allowed the sender to exit successfully, after which the receiver
drained the remaining fillers followed by the exact readiness byte.
The native client checker resolves its connected datagram helper to
`write`. The four pressure trials ran on the simulator binary. Repeat with
`python3 check_checkpoint_queue.py SIMULATOR` on x86-64 Linux with permission
to inspect the child’s syscall through procfs. [Trial results](prearmed-queue-observation.json)

## Different write entry times at the checkpoint queue

The verified criterion `admission_gap` allows the two senders to enter
their writes at different ticks. For an adaptive driver shared up to the
first queue difference, the complete queue histories agree through tick
N exactly when the actual run has no earlier send opportunity where all
three conditions hold.

- Exactly one sender has entered its write.
- The sender is live and its notification has yet to enter the queue.
- The queue has room for the byte.

For any finite weighted coupling of entry times, public histories, drivers
and stopping horizons, `test_gap` bounds the advantage of every queue-history
test by the probability of such an opportunity. If the receiver keeps
the queue full until both senders have entered, the queue-history charge
is zero regardless of their entry skew. The host can also see elapsed time,
syscall entry and subsequent worker activity. Those observations need their
own joint law. [Formal criterion and bound](checkpoint_queue.rs)

The non-debug Nitro boundary client and the physical simulator exercised the
same 30 s cutoff and a public drain target 2 s later, on independent monotonic
clock origins. A fresh filler socket observed a full receiver after 513
unrelated datagrams. In each run the tracer saw a one-byte write pending
before the receiver removed the first filler. Each receiver drained all
513 fillers and then received zero. The client withheld its late answer.
Receipt occurred 36.684 ms past the drain target on the client fixture
and 31.337 ms past it on the simulator fixture. The gate observer samples
the tracer before draining, so actual drain start includes diagnostic and
scheduling delay. Both observations establish entry by the actual drain
start. They do not establish entry by the nominal target or a population
bound on when the receiver gets scheduled. [Paired replay](checkpoint-queue-boundary64-miss-fixture/replay.json)

Use `session.py launch --checkpoint miss --checkpoint-queue --fixture-case
boundary64 IMAGE CLIENT OUTPUT` to capture the instrumented client and
`check_gated_simulator.py SIMULATOR 0` for the simulator. Replay the archived
pair with `replay_session.py VERIFIER checkpoint-queue-boundary64-miss-fixture
--fixture-case boundary64 --require-prearmed-entry --require-checkpoint-queue`.
The signed Nitro offer authenticates the enclave measurements. The FIFO and
clock evidence comes from the local observer.

## Execute the public transport simulator against the measured service

The distinct `--cover-transport` binary authenticates a fresh Nitro responder,
sends the fixed public prompt `hello` through the padded Noise channel and
runs the native response and receipt worker. Its stdin accepts the single
readiness byte after timer expiration. The worker's dummy response stays
inside the trusted client. Private delivery still belongs to the ideal
functionality. The experiment exercises the public transport component with
fresh enclave issuance and independent Noise coins. The complete simulation
also needs the protected issuance resource, the genuine addressed port,
and their joint timing and stop law.

The native checks identify the five-byte input in the measured simulator and
follow its one-byte read from duplicated stdin through validation into the
connected datagram send. On the selected actual and cover binaries the SMT
checker verifies the reached cursor steps for a four-byte frame header,
1,081 request bytes, 50 framed response bytes, and a receipt comprising a
four-byte header and 32 bytes. For every legal cursor and bounded progress
count, a short return advances the cursor by the returned count, interruption
retries the same position, and zero progress or a terminal error leaves the
success path. This is conditional on the adapter's returned tag; the
OS chooses the actual return and timing. [Cursor checks](check_cover_cursors.py) ·
[Disclosure path](check_cover_transport.py)

The cover client was given one at a 30 s cutoff while its worker was still
blocked on the 50-byte response. The observer witnessed the completed
notification write and then the still-pending receive. The run later
completed its authenticated receipt and exited with empty stdout. This is
a deliberate simulator input. An honest client disclosing one has already
completed its local response read and receipt write before the cutoff.
Hence a test observing these worker events distinguishes this ordering.
Externally supplying the bit solves the prediction problem, but a simulator
also has to correlate its earlier transport history with the genuine bit.
[Positive-bit stress run](cover-transport-one-fixture/replay.json)

For a coupled finite population let p be the fraction of epochs with
disclosed one and q the fraction whose cover transport finished by the
cutoff. The mass of positive disclosures paired with unfinished transports
is at least max(0,p−q). The bound is sharp given only those two marginals.
The Verus proof connects the genuine cutoff to preceding transfer completion
and proves the counting bound and its attainment. The bound concerns tests
with access to the corresponding worker observations. It gives no estimate
of p or q on a deployment. [Transport cutoff and counting proof](readiness_checkpoint.rs)

Build with the prearmed flags plus `--cover-transport`. Run
`session.py launch --checkpoint ready IMAGE COVER_CLIENT OUTPUT` to supply
one or `--checkpoint miss` to supply zero. Both cover diagnostics use the
same 30 s cutoff. Replay either using `replay_session.py VERIFIER ARCHIVE
--require-prearmed-entry` and check the executables using
`check_cover_transport.py COVER_CLIENT` and
`check_cover_cursors.py REAL_CLIENT COVER_CLIENT Z3`.

The zero-bit cover run used the same 30 s cutoff as the real 64-byte
boundary miss. With independent signed offers the public five-byte cover
and real request had identical post-offer frame widths and forwarding
return counts in these two runs. Their offers differed by one byte. Both
observers made 22 forwarding calls. The notifications arrived 13.436 ms
and 35.856 ms past the cutoff for real and cover respectively. These
paired observations do not estimate the distance of the two laws.
[Replay comparison](cover-transport-zero-fixture/comparison.json)

## Compute the private record alongside public cover transport

The addressed fixture computes the genuine reference answer in a separate
process using the pinned BF16 weights, bounded prompt preparation and ordinary
two-token greedy Qwen generation. The encrypted cover worker still submits
`hello`. In the trusted fixture driver two callbacks meet at one protected
slot: one has the 16-byte genuine record, and the other has observed the
matching receipt on the cover connection and completed the local forwarding
call. The later callback samples the monotonic clock under the slot lock.
Only a commit strictly before the public cutoff qualifies. The cover reads
one readiness byte after its timer expires. On a positive notification, the
private port delivers the genuine record over a connected per-epoch Unix
socket pair and the recipient decodes it. The fixture retains diagnostics
for public test inputs. It does not attest the host-side reference process.
[Reference workload](../../examples/v3_private_record.rs) · [Port driver](addressed_reference.py)

In the ordinary 210 s run the reference on the 64-byte boundary input
produced tokens 17 and 488. The callback committed 27.867 s before the
cutoff, and a separate tracer saw the completed cover receipt and worker
socket close before that cutoff. The observer got one, the addressed
recipient got `2 +`, and the cover client produced empty stdout. Both the
bit and the private answer match the earlier real-client execution. The
reference is computed afresh in this run. The archived real run is used
only for comparison. [Ordinary run](addressed-reference-ready-fixture/replay.json) ·
[Comparison](addressed-reference-ready-fixture/comparison.json)

The Verus theorem `paired_ports` links two cutoff latches to the inherited
addressed poll. Given the same genuine record, protected owner, queue and
grant, it proves exactly when the bit and private poll agree, including
missing prerequisites, wrong-destination polls and repeated delivery
attempts. The theorem allows different actual and reference commit times.
The later callback and local forwarding return can move the reference
commit across a cutoff. The original client's local receipt write can
complete at a different time. The callbacks, private decoder and interface
to the recipient therefore still need a joint timing and failure law for
the original application experiment. [Latch and poll composition](readiness_checkpoint.rs)

Build the private executable from the workspace root with the pinned build
image and workspace toolchain. The static link settings used here are

```sh
source scripts/env.sh
export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C target-feature=+crt-static"
cargo build --locked --offline --release --target x86_64-unknown-linux-gnu \
  --example v3_private_record --features v3-oblivious --target-dir "$OUT/target"
```

Pass `--addressed-reference "$OUT/target/x86_64-unknown-linux-gnu/release/examples/v3_private_record"`
to the enrolled cover launch with `--checkpoint ready` or `--checkpoint miss`.
Replay using `replay_session.py VERIFIER ARCHIVE --require-prearmed-entry
--require-addressed-reference`.

In the interrupted run the proxy shut down the request direction before
forwarding the response. The cover client still wrote the 36-byte framed
receipt to its immediate peer. The signed-module and relay replay found zero
receipt bytes accepted by the enclave-facing stream. The live reference
committed 27.823 s before the cutoff and delivered the genuine padded record
to an independent recipient, which decoded `2 +`. This exercises private
delivery without requiring enclave receipt confirmation. The reference
driver still depends on the local forwarding call returning and on actual
notification and recipient scheduling. [Interrupted run](addressed-reference-half-fixture/replay.json)

## One cutoff for the local receipt and the genuine record

Add `--local-receipt-cut` to the prearmed cover staging options. The native
worker uses the authenticated request protocol, including its full local
receipt write, then latches success under the strict monotonic deadline.
The worker accepts every successful protocol return for this purpose.
Separately, the private reference prepares the genuine padded record. The
request-specific port receives the worker's local ticket, checks when the
private record was prepared, and returns one joint bit. A zero is final.
The addressed recipient can receive the genuine record only after the public
positive notification. Actual arrival may lag the cutoff. The socketpair
models a protected interface. Its physical visibility and timing on the
deployment platform remain part of the full-view proof obligation.

The ready fixture matched the real recipient's `2 +` for the 64-byte
request while the simulator submitted `hello`. The private record was ready
197.902 s before the 210 s cutoff. The native transport trace includes the
complete local receipt. The paired public notifications arrived 82.759 ms
and 116.646 ms after the respective cutoffs. Those are individual runs.
[Ready comparison](local-receipt-ready-fixture/comparison.json)

The `receipt_opportunity` theorem consumes the opportunity even when either
prerequisite is absent and returns no further signal on a repeated poll.
The Verus check rejects changing the conjunction to a disjunction.
`check_cover_transport.py CLIENT` checks the pinned native ticket exchange
and the branch enforcing the upper bound on the returned bit.
[One-shot theorem](readiness_checkpoint.rs)

For a separate genuine positive run, `--watch-commit` brackets the commit
between the start of the final response forwarding write and the observed
exit of the request worker. The 6.117 ms bracket ends 26.860 s before the
cutoff. Its comparison uses the earlier forwarding-gated reference. The
reported disagreement intervals apply only to those fixed executions as
the comparison threshold varies. [Genuine commit bracket](commit-bracket-boundary64-fixture/comparison.json)

At the 30 s cutoff the private record was ready with 17.870 s to spare.
The cover worker was still waiting for the response after the zero bit was
sent. It subsequently wrote the full matching receipt. The recipient got
no private record and the public socket got no second bit through session
completion. [Final miss replay](local-receipt-miss-fixture/replay.json)

For a coupling with the same addressed poll state, caller and grant,
`receipt_cut_views` characterizes exactly when the joint observation of
checkpoint presence, bit and addressed reply differs. Charge a difference
in reaching the checkpoint. When both reach it, charge only a real positive
with a missing on-time cover receipt, a real positive with a timely cover
receipt and missing on-time genuine record, or a real negative when both
reference prerequisites are timely. These events are disjoint. Dividing
their total count by the number of equally weighted coupled runs bounds
every test of this projection. This calculation needs no independence
between failure, timing, and private record preparation. Application to
deployment needs a coupling of the actual stopped laws under the same
adaptive host and bounds for their other observations.

### Holding receipt forwarding through the public checkpoint

With `--hold-receipt` the observer reads the complete receipt from the
client, holds the frame, and waits for the public checkpoint notification
before beginning the first onward send. The gate reads only the public
notification. The local-receipt ticket in the diagnostic archive is the
simulator's own transport state. The only private-reference result returned
to the simulator is the conjunction. Use `--watch-commit` to collect the
worker-exit bracket on either positive path. The reference joint eligibility
time is the later of the genuine record preparation and the local receipt
latch. The lower end of the worker bracket is the first instant of the
last successful response forwarding write, and its upper end is a live
observation that the worker task has exited. These are host diagnostics.
The signed service offer binds the image and profile.

The native cursor check covers short positive I/O returns, interrupted
retries, zero and fatal returns on the reached 4/1081-byte request writes,
50-byte response read and 4/32-byte receipt writes. The enrolled cover
binary checks the channel open and hashes the ciphertext body before
writing the digest. Run `check_cover_cursors.py REAL_CLIENT COVER_CLIENT Z3`.

Under this same host rule both independent non-debug launches returned one
and the addressed recipient decoded `2 +`. The observer held the complete
receipt from 26.861 s before the genuine cutoff and 27.853 s before the
cover cutoff. The first onward sends began 0.531 ms and 0.312 ms after
the respective public notifications. The cover joint eligibility time was
between 990.177 ms and 994.368 ms earlier than the genuine commit on the
elapsed-time scale. Both brackets give a positive at 210 s. For these
fixed executions, a virtual cutoff at 183 s gives different bits. Neither
the joint host timing distribution nor the outcome of rerunning with a
different actual deadline is determined by these brackets.
[Matched held-forwarding executions](local-receipt-held-fixture/comparison.json)

### What a public choice of cutoff can hide

For a public uniform choice among `n` consecutive integer cutoffs, suppose
both executions reach the checkpoint and both commit times are in the same
fixed closed interval `[early, late]` for every choice. The two times may
depend on the choice. For any test of the cutoff, bit and common addressed
poll, the advantage is at most the fraction of cutoffs in `(early, late]`.
Always committing at opposite endpoints attains the bound. Clipping to the
public cutoff range matters at both ends. A bound on *skew alone* gives
no such guarantee. A commit at `k-1` and a commit at `k` differ by one
tick yet give opposite bits for every positive public cutoff `k`.
[Cutoff envelope and endpoint proofs](readiness_checkpoint.rs)

For the two fixed held-forwarding executions, 990,176,793 through
994,367,209 of the 30 billion integer nanosecond cutoffs in [180 s, 210 s)
separate their bits. This gives 3.301% through 3.315% when varying the
threshold on those recordings. An adaptive host can change the executions
when it learns the actual cutoff. The experiment still uses one cutoff
per epoch, and its full-view deployment bound remains 1.

The held runs also record the public return from the final request
forwarding send. Relative to each epoch, that return came 991.124 ms
earlier on the cover path. From that public event to eligibility, the
cover-minus-genuine difference was between −3.243430 and +0.946986 ms.
The interval includes zero. Most of the measured elapsed-time difference
was already visible by the time the public request was forwarded.
[Forwarding and commit brackets](local-receipt-held-fixture/comparison.json)

For the original fixed cutoff, `after_request_bound` conditions on the
common public prefix and its request-forwarding time. In a proposed
post-request interval [fast, slow], a cutoff at or before the early end
is exposed only by an actual early positive. A cutoff after the late
end can be exposed by a missing or late commit. If neither side ever
commits, both bits are zero. Inside the interval the theorem charges
the reached poll whenever either arm has a commit. Averaging these
charges bounds the bit and addressed poll for a coupling of the original
laws; distinct earlier prefixes, different reachability and the rest of
the host view require separate accounting. The two recorded runs do not
establish such a coupling or a deployment interval.

For the same bound one can count the public interval plus two individual
tail rates. On an early cutoff, count commits earlier than the lower
endpoint. On a late cutoff, count absent commits and commits strictly
later than the upper endpoint. Each arm's tail can be estimated separately
under its original law and the same public prefix. No independence between
the arms is required. These rates remain unbounded for deployment.

The incremental distance from revealing the binary outcome has an exact
alternative for independently tabulated executions. For each reached
prefix, express both arms' masses in common units. Splitting the prefix
into zero and one loses precisely the smaller of the excess real-zero and
excess cover-one masses, plus the smaller of the excess cover-zero and
excess real-one masses. Excess is clipped at zero. Sum over prefixes and
divide by total mass. If the prefix already identifies the arm, the bit
adds zero distance there. Missing notifications and exact arrival times
belong in the surrounding history. [Prefix split proof](prefix_distance.rs)

### Measuring a cutoff without prescribing its bit

Pass `--checkpoint-seconds 183` on both launches. This selects the budget
before the run. The verifier checks the disclosed bit against the actual
client exit and addressed answer for either outcome. With `--observer-clock` to reproduce the original
per-observer clock initialization the genuine boundary request missed
while the cover reference released the genuine answer. The cover worker's
socket had already closed 817 ms before its cutoff. Each of these was an
independent non-debug launch. [Same-budget comparison](cut183-cover-fixture/comparison.json)

The default for `--checkpoint-seconds` is `--forwarding-clock`. The public forwarding log starts the epoch
before creating either client or preparing the private reference. The
private producer checks the pinned executable and weights before running
Qwen, concurrently with public transport startup. The original cover
initialization had synchronously validated both before starting its
checkpoint clock. In the held comparison this placed the cover clock
1.235 s after forwarding log enrollment, versus 0.000314 s in the genuine
run. These are measured offsets for those runs.

Under the shared-clock profile, both 183-second trials yielded zero. On
each path the observer had yet to begin forwarding the response at cutoff.
No authenticated receipt could be complete. The genuine and cover public
notifications arrived 102.460 ms and 8.615 ms after the cutoff. This
establishes a common bit from a public cause in these runs. The difference
in arrival time is still part of the full observation.
[Shared-clock 183-second comparison](clock183-cover-fixture/comparison.json)

The replay computes a conservative upper bound on response bytes already
forwarded at cutoff. It counts all remaining demanded bytes while a send
may be in progress, all returned bytes from earlier sends, and zero bytes
from sends whose entry bracket starts at or after cutoff. Under in-order
delivery through the observed stream, a bound below 50 forces zero.
The transport composition calls the staged client's verified
`read_and_deliver` on its 50-byte buffer. A positive requires consuming
the full wire response, authenticating it and appending the complete
framed digest to the local output before the worker registers. Verify with
`check_addressed_delivery.py --exports EXPORTS --transport-boundary`,
using the verified inference and boundary exports for this staging.
[Transport composition](receipt_transport_cut.rs)

At 210 seconds the shared-clock cover worker completed its matching receipt
and the addressed recipient decoded `2 +` for the 64-byte genuine input.
The Qwen record was ready 196.600 s before cutoff. The public cover worker
sent `hello`. This is a separate positive run of the revised reference.
[Shared-clock positive replay](clock210-cover-fixture/replay.json)

### Notification timing relative to the armed target

Each independent client draws an offset in [0, 134217728) ns. On the
shared-clock 183-second genuine and cover runs the offsets were
101,950,222 ns and 7,621,233 ns. The observer received the bit 509,522 ns
and 993,631 ns after the respective targets. The cover lag exceeded the
genuine lag by 484,109 ns on that pair. A single pair does not estimate
a distance between the timing laws.
[Timing decomposition](clock183-cover-fixture/comparison.json)

The `notification_coordinates` proof preserves exact total variation when
replacing arrival time with time since the target in a view that includes
the target. It retains the bit, an absent notification at a stopped prefix,
and arbitrary accompanying observations, including later recipient actions.
No independence is required. Removing the target gives an upper bound for
the resulting projection. Thus public target padding by itself gives no
discount on differences in the joint post-target law.
[Timing projection proof](prefix_distance.rs)

### Preparing the one-bit notification at the receipt cutoff

The staged genuine and cover clients support `--prepare-at-cut` with
prearmed notification. The cover client also uses `--local-receipt-cut`.
Both clients arm two absolute monotonic timers before starting their network
worker. The first wake opportunity fixes eligibility against the public
cutoff. The genuine client takes the serialized record snapshot. The cover
client sends its local receipt ticket privately and accepts a joint bit no
larger than that ticket. Both await the previously drawn notification target
before sending the bit. A late receipt or late record cannot reopen the epoch.

The queue proof characterizes exactly when staging the private exchange
changes a queue history under the same bit and adaptive queue driver. There
must be a send opportunity at or after the target while the sender is live,
the queue has room and the protected reply is still missing or invalid.
An interruption before such an opportunity contributes zero to this queue
comparison. A validated reply before the target eliminates this particular
source of discrepancy on that execution. Actual scheduling after the timer,
different eligibility bits, socket returns and recipient behavior still
enter the full application comparison. The reference starts private delivery
only after its observer receives the addressed positive notification.
[Queue proof](checkpoint_queue.rs) · [Uniform-target bound](checkpoint_padding.rs)

The native checks examine the cutoff comparisons, the two timer waits,
the one-byte send and both transport workers' short-transfer cursors for
the pinned binaries. The replay additionally checks fresh signed offers,
timer enrollment and observed notification order. Its preparation margin
is a lower bound from a host observation of the client already waiting on
the notification timer. It is specific to that run.
[Notification checks](check_cover_transport.py) · [Cursor checks](check_cover_cursors.py)

With a 183-second cutoff both observers had forwarded zero response bytes,
both bits were zero and neither addressed recipient obtained an answer.
The genuine snapshot was complete at least 93.425 ms before its target and
the cover reply was validated at least 90.628 ms before its target. The
public observations still arrived 1.408 ms and 0.444 ms after their
respective targets. At 210 seconds both bits were one and both recipients decoded the genuine
boundary-input answer `2 +`. The genuine and cover preparation margins were
at least 32.439 ms and 44.967 ms. Arrival lags were 1.472 ms and 1.399 ms.
The signed offers had different lengths (4,668 and 4,670 bytes). All
post-offer frame widths and forwarding returns matched on this pair.
[183-second pair](cut-query-183-fixture/comparison.json) · [210-second pair](cut-query-210-fixture/comparison.json)

The more general `joint_admission` theorem allows both the eligible bit
and the actual sender-entry time to differ. For the complete queue-state
prefix, the first difference is exactly a reached send on which the two
admissions differ. An admission is either absent or carries the sender's
bit. A full queue, a stopped sender, or a stop before any send can therefore
hide even different eligibility decisions from this channel. The finite
coupling bound charges the mass of executions with at least one such event,
once per execution. It assumes a common initial queue and adaptive driver.
A host clock or a separate public cutoff output must be accounted for
where it is observed. [Exact queue criterion and finite test bound](checkpoint_queue.rs)

The timing assumptions matter even if the target stays hidden. In
`dispatch_countermodel` both arms use exactly the same target in the same
public window. Both preparations can finish on time with the same bit.
If one arm observes the notification after a fixed lag and the other
after that lag plus one window width, the two arrival windows are
disjoint. A test of arrival against one public timestamp has advantage 1
for these laws, for any distribution of the shared target. This is a
counterexample to inferring a better bound from the receipt rule and
timer padding alone. Whether such lag laws describe a deployment is a
separate question. [Machine-checked timing example](checkpoint_padding.rs)

### Public cutoff disclosure and later queue admission

If the public view includes eligibility at the cutoff, a stopped run
can distinguish a reached zero from an unreached cutoff before any datagram
is sent. The `disclosed_queue` theorem includes that observation and all
later queue states. It computes the genuine bit from the strict commit
deadline and the cover bit from both the local receipt and protected record
deadlines. Once the public bit agrees, the driver may choose its queue
actions, capacity and stopping horizon using that bit. The two views differ
exactly when the cutoff disclosures differ or a reached opportunity admits
one live sender before the other. Counting the union charges an execution
once even if the later queue also differs. For complete observations the
bound also charges disagreement in the remaining transcript, including
actual timing and recipient probes. Its numerical value needs a coupling
with the original marginals. [Composed proof](checkpoint_queue.rs)

### Supplying the bounded private input to the reference

The addressed reference accepts a file containing up to 64 bytes of UTF-8,
including an empty file. During the experiment the protected producer reads
the file and passes its exact bytes to the pinned Qwen reference on standard
input. The cover worker continues to send `hello`. The original boundary
fixture remains the default. The observer harness and its private diagnostics
are trusted for these development experiments.

For a custom input, pass `--private-prompt FILE` alongside
`--addressed-reference BINARY` to the session launcher. Replay the capture
with `--private-prompt FILE --reference-binary BINARY --require-addressed-reference`.
Replay checks the executable and weight hashes, recomputes the padded record
from the supplied input, and checks the private recipient's exact bytes.
Two different prompts can produce the same record. A paired comparison
also checks exact equality of the supplied inputs across its two arms.
The reference capture contains private audit data. The published example
uses the synthetic prompt `Привет!` and produced `Прив`.
[Private input replay](private-input-cover-fixture/replay.json)

### Exact record agreement after successful bounded generation

The ordinary protected reference uses greedy Qwen generation. The service
uses a fixed number of rounds. For the same weights and valid request, the
two produce identical 16-byte records on an uncancelled successful ordinary
completion with room for two tokens, under the verified native arithmetic
and decoder contracts. This includes a first-token EOS and a zero second
word. The ordinary generation loop now proves that every score vector
actually used to choose a token was finite. A caller need not assume finite
scores on every Qwen input or on dummy rounds. The proof composes that
contract with reply encoding and uniqueness of the fixed-work service
record. A process that fails before producing a record still needs its
own account in the readiness law.
[Generator contract](../../src/generation_verified.rs) · [Record equality](queue_publication.rs)

In fresh 210-second runs both paths published one for the 13-byte synthetic
input and both addressed recipients obtained `Прив`. All 22 forwarding
calls matched in demand and count. The genuine and cover notifications
arrived 1.082 ms and 0.426 ms after their respective targets.
[Paired signed-session replay](private-input-cover-fixture/comparison.json)

### Genuine record on every ordinary return for an admitted request

Given a valid wire request encoded from the client's input, the protected
reference can prepare the same token prefix directly from the input bytes.
The preparation contract now identifies both success and error in the
formatter, UTF-8 check and tokenizer model. Once the client has successfully
encoded the request, a second preparation on those bytes cannot reject it
or change its used tokens. The [bounded admission proof](#admission-for-every-valid-bounded-prompt)
also covers the first preparation for every valid bounded input.

With the same weights, valid decoder, room for two tokens, correctly sized
logit buffer and the native arithmetic contract, every ordinary return of
the checked reference produces a service-valid 16-byte record. Successful
choices use finite logits. A numerical failure identifies an actually
reached non-finite score vector, before any earlier EOS. The reference
emits the service's padded rejection in this case. Cancellation also
produces a padded failure. These cases need no assumption that Qwen logits
are always finite. A process stop or an error loading the weights can
still prevent record creation.
[Input and decoder composition](queue_publication.rs) · [Generation contract](../../src/generation_verified.rs)

For the public cutoff and a single addressed record poll, a discrepancy
in record content can count only when both positive releases are granted
to the owner. With the same valid request and weights, the records differ
there exactly when cancellation decisions differ and the two records are
not both padded failures. On matching cancellation decisions the content
contribution is zero. Differences in reaching the cutoff, eligibility,
actual dispatch and subsequent recipient I/O remain separate obligations.
[Addressed port theorem](queue_publication.rs)

The pinned private executable is tested with the published Qwen weights, a
separate synthetic BF16 model containing a NaN, and a missing weight file.
The three outcomes are a private answer, a 16-byte padded rejection and a
process failure with no record. Run `check_private_record.py BINARY WEIGHTS`.
A fresh 210-second cover run with the revised error handling delivered
`Прив` on the published 13-byte input. Its replay is pinned to its recorded
executable digest. The final build after strengthening the prompt contract
was checked independently on all three outcomes.
[Executable control](check_private_record.py) · [Paired replay](ordinary-record-cover-fixture/comparison.json)

### One public dispatch opportunity

Add `--public-dispatcher` to the genuine and local-receipt cover
`--prepare-at-cut` profiles. Both prearm a second absolute monotonic timer
for exactly 100 ms after the public receipt cutoff. This interval is a
prototype latency choice. Eligibility still uses the original strict
cutoff for both the matching receipt and the genuine padded record. A
trusted coordinator freezes that decision and stores the resulting byte
once if preparation finishes before the publication target. At the target
a dedicated client thread tries the latch once. With a readable latch it
issues one nonblocking one-byte Unix datagram send, including for bit zero.
A missing or busy latch or a full queue withholds the notification and the
private answer for that epoch. The receiver can distinguish absence from
a zero byte. Thread creation, the latch write and subsequent private
delivery still run on shared resources.

[Native dispatcher](checkpoint_dispatcher.rs) ·
[Machine-code checks for both clients](check_public_dispatcher.py) ·
[Native branch and queue controls](dispatcher_controls.rs)

In [the Verus model](public_dispatcher.rs), fix the initial FIFO, public
driver and stopped prefix. The projected views differ exactly when the
cutoff disclosures differ, or when a send opportunity can observe unequal
latch availability. For distinct drivers, `exact_dispatch` compares the
actual events in each arm. With a common initial FIFO and space at each
actual enqueue, its stopped views differ exactly when the arms disagree on
the cutoff disclosure, the observed wake, the issued syscall (including its timestamps and outcome), or the remaining host and
recipient view. Capacity can differ between arms. Any independently visible
capacity, latch access or private-thread activity belongs in that remaining
view. A busy latch in one arm and a stop before send in the other can
produce identical dispatch observations. The previous shared-driver
comparison could charge this case. For a coupling with the original
marginals, the probability of the union bounds distinguishing advantage.
The stopped-prefix proof accounts for a packet
already in the queue when the sender has yet to return from its syscall.
Actual wake and send timing, concurrent receiver activity, shared resources
and visible private setup still need a joint law. The verified
`scheduler_witness` gives two admissible point-mass laws with the same
positive bit, timely latch, accepted packet and final FIFO. Send entry
differs by one clock tick. An observer of exact send-entry time has
advantage 1 in that model. This is a worst-case result over the stated
assumptions. It does not measure deployed advantage.

Two independent Nitro launches used the 210 s cutoff and the private input
`Привет!`. The cover worker sent `hello`. Both addressed recipients got
`Прив` and both observers saw one byte with value 1. The respective receiver
timestamps were 1,234,322 ns and 1,403,327 ns after the fixed target. The
169,005 ns difference is a single pair of observations. Signed offers also
differed by one byte before the fixed-width application frames.
[Paired replay](dispatcher-cover-run-fixture/comparison.json) ·
[Genuine trace](dispatcher-real-run-fixture/dispatcher.trace) ·
[Cover trace](dispatcher-cover-run-fixture/dispatcher.trace)

In a third genuine Nitro launch the receiver filled its queue with 513
datagrams and held them until the client exited. The dispatcher attempted
one byte, got `EAGAIN`, and exited. The receiver drained every filler and
found no notification. The client withheld the private answer. The run
records the public result as absent and leaves the attempted bit unknown.
[Pressure replay](dispatcher-real-pressure-fixture/replay.json) ·
[Sender trace](dispatcher-real-pressure-fixture/dispatcher.trace)

The paired dispatch traces establish that each successful send entered
between timer expiry and receipt of its byte. Relative to each arm's own
target, the cover-minus-genuine send-entry difference therefore lies in
[−1,234,322, +1,403,327] ns. Every tick in that interval is consistent
with those two causal inequalities, including zero. The observed
169,005 ns receiver difference alone cannot identify sender skew.
[Replayed interval](dispatcher-cover-run-fixture/comparison.json) ·
[Integer interval proof](public_dispatcher.rs)

### Service admission for every successful bounded client encoding

For any UTF-8 user input for which the 64-byte client preparation returns
success, the encoded 1,052-byte body satisfies the service's entire
`valid_request` predicate. The fixed chat template is nonempty even for
an empty user string. Successful Unicode normalization preserves that
property. The byte and merge tables and the added-token search give an
in-vocabulary ID at every occupied slot. The client writes the verified
count, query tag, and zeroes in the unused slots. The proof checker runs
the verified table predicate over the compiled inference export.

This discharges the service-admission premise of the genuine-record theorem
when the authenticated body comes from this client. Client encoding errors
retain their existing error behavior. Decoder setup, cancellation decisions,
and the joint timing and delivery laws remain separate conditions on the
application proof. [Tokenizer proof](prompt_admission.rs) ·
[Client request and private reference](queue_publication.rs) ·
[Composed verification and mutation check](check_addressed_delivery.py)

### Private delivery after dispatcher completion

The enrolled genuine client joins the dispatcher and request worker before
decoding and writing an answer. Previously the cover reference could start
private delivery as soon as it dequeued a positive byte. A receiver can
dequeue a datagram before the sending syscall returns. The dispatcher cover
reference now checks that the positive byte arrived at or after the fixed
release target, waits for its enrolled child to
exit successfully and checks protected authorization before sending the
16-byte record. The child succeeds only after a positive dispatch and both
joins. This adds supervisor and process-exit latency to private delivery.
The public protocol still emits at most the original one byte. A foreign
byte alone cannot substitute for the enrolled child's success.

For a stopped prefix with two genuine records from the same request and
weights, the proof composes the dispatcher with completed addressed text
delivery. If both recipients receive text, the bytes agree even with
independent cancellation decisions. A successful empty answer counts as
present. Each arm can have its own private progress; the cover also needs
a positive observation. If send is pending after enqueue, both completed
deliveries are absent. For a coupling of the original finite execution
laws the union of dispatch/remaining-view disagreement and asymmetric
text delivery bounds every test. The remaining view must include
partial writes, process exits, queue handling, failures and any visible
private timing. The theorem does not supply probabilities for those events.
[Reader](addressed_reference.py) · [Stopped-prefix and counting proofs](queue_publication.rs) ·
[Native child control](check_joined_delivery.py)

A fresh Nitro launch with a 210 s cutoff exercised the successful child-exit
gate. The public cover request was `hello`; the addressed recipient decoded
`Прив` for the private input `Привет!`. The supervisor observed child
success 3,799,242 ns after receiving the positive byte. Its private record
send returned 46,673 ns after that observation. These are host-clock
observations for one run. Replay with `--require-joined-delivery` checks
the order and recomputes the private record with the pinned Qwen reference.
[Joined positive replay](dispatcher-cover-joined-fixture/replay.json)

### When a fixed record produces private text

For every 16-byte body the verified client reader returns a byte count
exactly when both the wire parser and the tokenizer accept. On success
the model gives the exact bytes, including an empty sequence. This closes
the converse previously missing from the private text delivery proof.
The checkpoint still accepts a canonical padded failure as an eligible
record. A positive checkpoint can thus accompany a private decoding refusal.
[Wire contract](../../src/v3_wire.rs) · [Rendering and delivery proofs](queue_publication.rs)

The distinction matters for the enrolled Qwen model. Both single-token EOS
records return empty text with success. Model IDs extend through 151,935;
the tokenizer table ends at 151,668. A two-token reply with first ID
151,669 and second ID zero passes the wire parser, then the tokenizer
refuses it. These record-level checks make no claim about how often the
model selects such IDs. New private-input captures record whether text
was present separately from the output bytes. The field stays in the
private evidence. The original one-bit public interface is unchanged.

With the pinned dispatcher client and private reference, the optional
`--native-parsers DISPATCHER_CLIENT Z3` check verifies both compiled wire
parsers on all 128 input bits. The reader control passes EOS, a padded
failure, and a tokenizer refusal through the private datagram consumer.
The Qwen fixture also exercises successful nonempty text and an ordinary
numerical failure. [Native and recipient checks](check_private_record.py)

### Ordered private reads after dispatcher release

The transport-boundary verification composes the exact private text reader
with the trusted client's authorization and stdout writer. On an ordinary
return from the writer, refusal changes neither accepted bytes nor flush
count. A successful write sequence or a failed flush leaves the entire
answer accepted. Write-zero and write errors leave a strict prefix and do
not flush. A successful empty answer still reaches the flush.

For a single addressed byte stream read in order from the start, the
stopped trace retains each returned chunk, including a prefix ending
inside a UTF-8 character. For two genuine records from the same request,
after accounting for the dispatcher, completed private delivery and the
remaining host view, the only further discrepancy is unequal cumulative
byte positions at some read. This holds across independent cancellation
decisions and unequal numbers of reads. If every positive read in both
arms takes the smaller of its common demand and the remaining answer,
only the number of completed positive reads needs comparison for the
payload. Under a coupling of the original laws the probability of the
union of discrepancies bounds every test. The model assumes the stream
has no foreign bytes and permits separate read schedules. Pipe ownership,
pending kernel operations, EOF, errors, flushes and clock observations
must be matched or accounted for in the remaining view.
[Stream proof](dispatcher_stream.rs) · [Native writer contract](../../tee/boundary/src/stdout.rs)

The optional `--private-read-chunks` observer reads one byte, then up to
three bytes, then up to 1,024 per call through EOF. In the genuine trial
it reads the enrolled client's stdout. In the cover trial it reads the
protected Qwen reference's stdout after the addressed record is received.
These calls are private fixture observations. Each replay checks byte
content, demand, order, EOF and clock bounds.

For matching positive chunks, the paired replay computes the public stop
times at which the two recorded payload prefixes differ. Times are measured
from each arm's own fixed target. For corresponding read observations at
offsets a and b, the interval includes min(a,b) and excludes max(a,b).
The replay takes the union across positive reads. EOF has a separate clock
and contributes no payload bytes. The before/after brackets on each OS read
also give lower and upper bounds for stops distinguished by the actual
returns. These intervals describe the recorded executions; an adaptive host
can also observe the clock values themselves.

The native checks bind the decoded buffer and its length to the output
call in the pinned genuine dispatcher and in the reference's private
`open` command. They check the genuine writer's pointer and remaining
length on each positive short-write retry. [Binary handoff checks](check_dispatcher_output.py)

Two fresh 210 s Nitro trials produced the same eight-byte private answer,
`Прив`, for `Привет!`. Both readers returned 1, 3, and 4 bytes, then EOF.
The first read stopped inside the first UTF-8 character. Relative to each
public dispatch target, the genuine first positive read was observed at
3,529,305 ns and the cover last positive read at 14,359,143 ns. Comparing
the two recorded payload prefixes gives one half-open disagreement interval
between those offsets, spanning 10,829,838 ticks. Allowing the OS returns
anywhere within their measured brackets guarantees disagreement from
3,529,305 through 14,325,780 ns and permits it from 3,468,005 through
14,359,142 ns. Outside that latter interval the ordered payload prefixes
agree for this pair. Other observations can still distinguish them.
[Paired stream replay](dispatcher-cover-read-chunks-fixture/comparison.json)

### Starting the protected reader before the cutoff

The dispatcher cover fixture starts the pinned private `open` process with
an empty input pipe before starting its producer and observer threads.
It supplies the 16-byte record only after positive notification, joined
client success and the addressed datagram check. A decoder left waiting
on a missed release is killed and reaped on fixture teardown. The
published byte and the native client binaries are unchanged. Starting
the private process earlier can itself be visible to the host.

For matching positive read chunks, fix the genuine read times and the
cover's addressed record handoff at time g on the normalized target clock.
If the genuine first read precedes g, every stop from that first read up
to g sees different payload prefixes. With only the handoff constraint,
the bound is sharp: replacing each genuine read time t by max(t,g) on the
cover side attains that interval exactly in the discrete-time model.
Multiple observations may share a tick in this optimum. It does not assume
that a real decoder can finish immediately. In the original signed pair
this gives a floor of 2,787,486 ns; another 7,881,578 ns elapsed from
receipt of the cover record to its first text read.
[Handoff theorem](dispatcher_stream.rs) · [Original paired replay](dispatcher-cover-read-chunks-fixture/comparison.json)

For a live trace, `prestarted_decoder.py RUN --witness-pid HOST_PID` verifies
the pinned reader process and its run mount and samples its first pending
stdin read. After the run, `prestarted_decoder.py RUN` extracts its enrolled
stdin/stdout syscall rows. Copy both private decoder evidence files with the
session. Replay checks that the observation preceded the cutoff, the read
returned 16 bytes, and subsequent stdout writes account for the decoded
answer. This uses trusted host observations alongside the signed enclave
offer. [Wait and replay checks](prestarted_decoder.py)

The early-reader cover run observed the decoder waiting 164.446 s before
the cutoff. Its first stdin read returned one 16-byte record. It wrote
eight answer bytes, and the recipient read the same 1, 3 and 4 bytes as
in the archived genuine run. Both checkpoint bits were one. Use
`--require-prestarted-decoder` on cover replay to require the independent
wait evidence. [Cover replay](dispatcher-cover-early-reader-fixture/replay.json)

Relative to the dispatch target, the cover recipient received the record
at 3.889 ms and observed the first answer byte at 7.639 ms. The genuine
first byte returned at 3.529 ms. The handoff alone forces 0.359 ms of
payload disagreement in this pair. Using all three observed return times
gives 4.271 ms, compared with 10.830 ms using the previous cover run.
Both comparisons reuse the same genuine trace. These samples measure the
stopping times at which the returned prefixes differ. Inferring an
advantage from their duration requires a law for the observer's stopping
time and a bound across executions.
[Early-reader comparison](dispatcher-cover-early-reader-fixture/comparison.json)

#### Stopping with a public and private observation

For each positive pair, compare a snapshot at the same time relative to
the dispatch target. The snapshot records how many of five forwarding
phases have completed their final send, whether the observer has received
the notification, and which private read has returned, including EOF.
Both runs must have matching private chunks, answer and notification bit.
A mismatch in any component suffices. Taking the union of their half-open
intervals counts simultaneous differences once. The formal statement
uses a common nonnegative clock, which can be shifted to the dispatch
target for reporting. [Snapshot and retained timestamp proofs](dispatcher_stream.rs)

The combined snapshot differs over 66.397 ms in the early-reader pair,
including 61.475 ms of pre-target public forwarding differences. The
earlier pair differs over 22.562 ms in total. The two cover launches share
a genuine baseline. A smaller private payload gap in these samples
therefore coexists with a larger gap in the combined snapshot.
[Early-reader comparison](dispatcher-cover-early-reader-fixture/comparison.json) ·
[Earlier comparison](dispatcher-cover-read-chunks-fixture/comparison.json)

A host that retains timestamps has a different observation. Once the
first of two unequal labelled completion times is visible, its retained
record differs at every later stop in this pair. The first such event
among the measured labels is the challenge send, 14.244 ms after the
genuine public clock starts. These differences are between independent
launches. Bounding an observer's advantage requires comparing the
distributions of retained histories under genuine and cover execution,
including any history that determines the observer's stopping time.

#### Starting protected computation after public request forwarding

In the synchronous startup fixture the dispatcher cover starts the private
decoder, record producer and consumer from the callback after the relay's final successful send of the
encrypted request. A failed send exits the forwarder before the callback.
The producer therefore cannot contend for CPU or memory while that relay
forwards the challenge, offer or request. The client, relay, receipt
observer and public timers still operate during this interval. The native control-flow check on both pinned client binaries verifies that
the authentication success branch precedes request preparation. The
genuine client then prepares the actual prompt and the cover client
prepares the public prompt. Equal
early timing distributions remain an obligation for these components.

For synchronous startup, replay checks the callback and decoder startup against the final request
send and first response receive in the validated TCP call trace. It
also checks that the decoder
started before the record was prepared. Use
`--require-request-gated-decoder` to require these checks on a cover
session. The original public cutoff still applies when starting protected
work later. [Forwarding gate](../padded-client-successor/dev_session.py) ·
[Private startup and replay](addressed_reference.py)

In a non-debug Nitro run, the decoder started 10.455 ms after request
forwarding. The record was ready 197.485 s before cutoff. Both checkpoint
bits were one and the addressed reader got the same eight bytes as the
archived genuine run. Replaying a copy with the startup callback moved
one second earlier rejected it. [Request-gated replay](dispatcher-cover-request-start-fixture/replay.json)

The selected forwarding-phase, notification and private-read snapshots
differed for 13.786 ms in this pair, versus 66.397 ms for the preceding
cover run against the same genuine trace. The relay itself took 11.998 ms
to enter its first response receive after forwarding the request, versus
0.056 ms in the genuine run and 0.046 ms in the preceding cover run.
Synchronous startup lies inside that observable interval. The phase
snapshot omits individual receive entries, so its shorter mismatch window
does not imply a smaller full-history distance.
[Paired comparison](dispatcher-cover-request-start-fixture/comparison.json) ·
[Relay call timestamps](dispatcher-cover-request-start-fixture/socket-returns.json)

#### Letting the relay read while the protected decoder starts

The dispatcher cover enrolls a worker before forwarding. The relay
signals it after the complete encrypted request send. The worker checks
the decoder executable, starts the process, and then starts protected
record preparation and consumption. The relay can begin its response
read while the worker is stalled. A regression test holds the executable
check until the relay has forwarded every frame, and also exercises a
failed request send and teardown with the worker still waiting.
[Implementation](addressed_reference.py) · [Stalled-worker test](check_joined_delivery.py)

Use the request-send return as time zero in each run. Let G be the
genuine response-read entry, S the cover callback timestamp immediately
before signalling, and D the cover timestamp immediately after starting
the decoder. In the synchronous design, every stop from G up to D
(exclusive) sees different read-entry bits when G precedes D. With
independent startup, the signalling constraint alone forces only the
interval from G up to S, and a model entry at max(G,S) attains it.
The actual signal duration, worker wake, scheduling and contention
can increase the measured gap. If the host can identify and retain a
cover-only wake, its observation differs at every stop after that wake
in the pair. The native test measures user-space events on a trusted
monotonic clock. Kernel scheduling timestamps have a separate observation
law. [Stopped-view theorems](dispatcher_stream.rs)

The comparator reports the response-read entry both relative to the
preceding request send and relative to the public dispatch target.
Only the latter enters the union with other target-relative snapshot
differences. The synchronous pair's request-relative read-entry gap was
11.941 ms. Including the read entry on the dispatch clock raised its
combined snapshot disagreement from 13.786 ms to 25.784 ms.
[Synchronous comparison](dispatcher-cover-request-start-fixture/comparison.json)

In the asynchronous Nitro fixture the public relay reached its response
read 88,244 ns after its request send returned. The protected worker
recorded its return from waiting at 178,256 ns, and decoder startup
completed at 11,374,814 ns. The genuine baseline reached the read at
56,371 ns, giving a request-relative difference of 31,873 ns. Both
checkpoint bits were one and the addressed answer was the same eight
bytes. Replay with `--require-async-startup` requires the wake ordering.
[Asynchronous replay](dispatcher-cover-async-start-fixture/replay.json)

Including the response-read entry in the target-relative public and
private snapshot gives 11.530 ms of disagreement in this pair. The
synchronous pair gave 25.784 ms against the same genuine baseline.
The combined duration excludes the protected worker wake. Replay reports
that wake separately because the captures do not establish what a
deployment host can observe about this trusted worker or the corresponding
genuine work. [Asynchronous comparison](dispatcher-cover-async-start-fixture/comparison.json)

#### Enrolling the same request wake on the genuine relay

Both dispatcher relays now enroll one waiting thread and signal it once
after the complete encrypted request send. Both use the same function
to record the return from waiting. The genuine worker then finishes.
The cover worker continues with the protected decoder. Teardown before
a successful send wakes the thread for cleanup without recording a
request event. This changes the trusted genuine relay, so an older
genuine capture cannot establish that this event was observed in both
runs. [Shared implementation](checkpoint_observer.py) ·
[Forwarding and teardown tests](check_joined_delivery.py)

For a common sequence of forwarding, teardown and worker scheduling
steps, Verus proves equality of the modeled wake state, including its
timestamp, at every prefix. The scheduler may stop indefinitely.
A successful cover continuation starts on the step that first records
the wake. This model takes scheduling times as inputs. When they differ,
the two wake-seen bits differ between the earlier and later wait returns.
After both have returned, retaining their unequal timestamps can still
distinguish their histories. The proof carries the other observations
through this comparison. [Wake model and stopped-history theorem](dispatcher_stream.rs)

Replay checks the genuine signal between the last request send and first
response read entry, and the genuine wait return between that signal and
the observer's final EOF probe. Cover replay checks the same lower bound
and also orders the wait return before decoder startup. Paired comparison
with `--require-paired-request-wake` includes both wait returns on the
dispatch clock. It reports their offsets from the request send separately.
These trusted instrumentation timestamps are collected in user space.
[Replay](replay_session.py) · [Paired comparison](compare_cover_transport.py)

In separate non-debug Nitro launches the genuine and cover wait returns
occurred 165,680 ns and 154,149 ns after their respective request sends.
On the shared dispatch-relative clock, including the wake in the selected
snapshot added 75,789 ns beyond the other events. Both runs observed
a positive byte and an early wake. In the asynchronous profile where
record preparation requires the wake, a positive completed send without
a pre-cutoff wake has zero probability on the cover side. The corresponding
genuine event probability would be a lower bound on distinguishing
advantage if the host observes the labelled wait times. The proof does
not assign that probability from these two runs.
[Paired wake replay](dispatcher-cover-common-wake-fixture/comparison.json)

#### Preallocated Qwen worker on a separate physical core

The optional Linux dispatcher profile starts one private Qwen process for
the epoch before the public launcher runs. It loads the pinned BF16 model,
constructs the decoder, allocates its KV cache and logits, and calls
`mlockall(MCL_CURRENT)` before signalling readiness. The supervisor checks
the live page-lock count, CPU affinity and cgroup limits. Initialization
failure prevents admission. The worker has a read-only root filesystem,
no network, a 2 GiB memory limit and no swap allowance. The relay and its
collector exclude all hardware threads of the selected core. This reserves
the core relative to those processes. Other host tasks can still use it.
[Worker](../../examples/v3_private_record.rs) · [Supervisor](standby_worker.py)

The request callback issues a one-byte nonblocking grant after the last
encrypted request send. Only then does the worker read the private input.
A waiting protected receiver registers the resulting 16-byte record.
The relay proceeds to the response read without waiting for model setup,
inference, record receipt or worker termination. The supervisor returns
a complete record before checking worker exit. The public collector
probes EOF before joining private result collection. Cleanup and error
reporting are owned by the outer supervisor. The private recipient still
requires the existing receipt, cutoff bit and successful dispatcher
completion. The change adds no private-completion notification to the
dispatcher. The grant and its operating-system effects are observable.
[Request and release path](addressed_reference.py) · [Cleanup and grant tests](check_joined_delivery.py)

On the enrolled Linux toolchain, build the private development example
with `cargo build --locked --offline --release --features v3-oblivious --example v3_private_record`.
Pass its binary to `session.py launch --standby-worker` alongside the
existing addressed-reference binary and private prompt. The supervisor
owns the model and input mounts in the worker container. The TCP/VSOCK
relay has no private input argument. The trusted development controller
still handles the padded record and the private recipient. Replay requires
the private test input, the pinned reference binary and
`--require-standby-worker`. The supervisor and kernel observations are
trusted development evidence alongside the signed Nitro offer. The
separate worker is outside the measured enclave.

The Verus projection theorem allows arbitrary private worker steps or a
permanent worker stop. At every finite prefix the resulting relay state
is the one obtained by processing just its public tape, provided worker
steps affect only private state and both arms realize the same public
transition inputs. The tape includes permitted clock samples, I/O outcomes
and releases. A cache delay, scheduling change or failure that changes that
tape must still enter the deployment bound. Shared last-level cache, NUMA
placement, memory bandwidth and host authority over containers matter for
this fixture. CPU affinity and locked pages do not establish the required
independence. [Relay projection proof](dispatcher_stream.rs)

In the reserved-worker run, the process had 1,261,359,104 bytes locked
15.148 s before the public clock started. CPU 0 ran the worker. Both
the VSOCK relay and the collector excluded CPUs 0 and 32, the two
hardware threads of that core. All 60 allowed relay CPUs shared its
last-level cache and NUMA node. The callback sampled the grant 51,376 ns
after the last request send returned. The relay sampled its response
read 80,612 ns later. The protected record arrived 9.257 s after the
grant, and the outer supervisor finished 667 ms after public EOF.
[Worker and relay replay](dispatcher-cover-reserved-worker-fixture/replay.json) ·
[Machine topology](dispatcher-cover-reserved-worker-fixture/worker-topology.json)

Both checkpoint bits were one and the private answer matched the eight
bytes of the earlier genuine common-wake fixture. That baseline used
its original placement. This pair checks ordering and application output.
It supplies no population estimate for the effects of shared cache or
memory bandwidth. [Paired comparison](dispatcher-cover-reserved-worker-fixture/comparison.json)

The standby launcher now uses the detected CPU topology to select the
worker core and relay affinity. It prefers relay CPUs outside both the
worker's last-level cache and its NUMA node. When that combination is
unavailable it prefers a separate cache, then a separate node, then a
separate physical core. Within each choice it keeps the largest available
relay CPU set. A single-node or single-cache host can still run the
original core-separated profile.

For a deployment requiring both CPU-domain separations, pass
`--require-disjoint-domains` to both launch and replay. Launch rejects
an unsuitable machine before reserving the worker and checks the live
relay affinity and collector cgroup during a successful run. Replay
requires topology observations for the worker and each assigned relay
CPU. The qualification covers sampled CPU placement. Memory page
placement, shared I/O, host scheduling and elapsed-time independence
remain separate obligations. On the fixture host all 60 eligible relay
CPUs shared the worker's L3 and NUMA node, so strict launch and replay
both rejected. Tests also exercise split domains, partial SMT affinity
and conflicting topology records. [Placement checks](check_standby_domains.py)

#### Worker memory placement before admission

The standby supervisor now sets the worker container's memory-node mask
before it loads the model. It prefers the CPU's NUMA node among the
launcher's allowed memory nodes. After the worker signals readiness and
before the public clock starts, the supervisor checks two cgroup files.
`cpuset.mems.effective` must contain just the selected node.
`memory.numa_stat` must report at least the size of the weights plus the
planned decoder workspace in anonymous bytes on that node and zero
anonymous bytes on every other reported node. The existing page-lock
check still applies. Replay with `--require-local-worker-memory` also
requires the selected memory node to match the observed worker CPU
node. Combine it with `--require-disjoint-domains` to require both the
worker memory observation and the relay CPU-domain separation.

This observation covers aggregate anonymous charges at readiness. It
does not identify individual model pages, constrain relay memory traffic
or bound contention during inference. The worker is outside the measured
enclave, and the host supervisor supplies these observations.

In the local-memory fixture the supervisor observed 1,253,474,304
anonymous bytes on node 0 before admission. The worker was ready 15.318 s
before the public clock started. Relative to the public work grant, the
relay entered the response read after 74.224 µs and the private record
arrived after 9.263 s. The supervisor finished 629 ms after public EOF.
The 60 eligible relay CPUs shared node 0 and the worker's last-level
cache. These timings describe this one successful epoch.
[Session replay](dispatcher-cover-resident-worker-fixture/replay.json) ·
[Worker observation](dispatcher-cover-resident-worker-fixture/isolated-worker.json)

#### Qualifying CPU placement before the public clock starts

The launcher checks the enrolled relay's CPU affinity after it begins
listening and before it starts the collector. The collector reads its own
effective cgroup CPU mask before starting the capture. A mismatch aborts
admission. The supervisor samples worker and relay CPU topology before
launch, after reserving the worker. This removes the Docker inspection,
relay lookup and CPU topology scan previously triggered by arrival of
the private record. The record handoff and worker exit still have
observable timing on this development host.

Replay with `--require-preadmission-placement` checks the enclave CID,
the two CPU masks and the sampled topology, and requires the last sample
to precede the public clock. Older fixtures with samples taken after the
grant continue to replay under their original profile. Sampled placement
can change later if the deployment allows CPU or cgroup reconfiguration.

In the enrolled Qwen run, the last placement sample preceded the public
clock by 15.916 ms. The relay entered its read 74.957 µs after the grant,
and the private record arrived 9.275 s after the grant.
[Admission and delivery replay](dispatcher-cover-admission-placement-fixture/replay.json)

#### Relay bound from the two stopped trace distributions

For the modeled relay, exact agreement of paired tapes is sufficient,
but a bound can also be stated directly on the two original distributions.
Suppose the real and cover stopped laws have respectively `m` and `n`
equally weighted rows (repetition can represent rational weights).
Each row includes its own private initial state and finite interleaving.
For any yes/no test of the resulting relay state, count acceptance
separately on the two arms. Verus proves that if every test on the public
tapes has acceptance-probability gap at most `B/(m*n)`, then the relay
test has gap at most that same value. The proof constructs the tape test
by replaying the deterministic public transition and applying the relay
test. It requires neither equal row counts nor a pairing of executions.

For an adaptive observer, its retained history, stopping decision,
timestamps and visible I/O must be represented in the tape and state.
Observations of the host or private recipient outside this model still
need their own justification. Empirical fixture frequencies do not supply
a worst-case bound on these original laws. [Verus theorem](dispatcher_stream.rs)

#### Holding the worker reservation through public EOF

The retained standby executable flushes its one genuine padded record,
then waits for a one-byte retirement command before returning from
`standby`. The weights, decoder cache and logits stay in that stack
frame's ownership during the wait. The supervisor creates a separate FIFO
outside the collector's mount. After the session launcher returns, it
checks that the worker is still in its cgroup and retains at least its
initial locked-byte count. It then writes the retirement command and
checks worker exit. An aborted launch uses forced cleanup. Earlier
fixtures still use the original worker digest and exit behavior.
[Worker](../../examples/v3_private_record.rs) · [Supervisor](standby_worker.py)

For a live x86-64 capture, `retirement_wait.py RUN WORKER_PID OBSERVER_PID`
checks the enrolled worker's executable, the observer's result mount,
their shared grant FIFO and the worker's pending one-byte kernel read
from the distinct retirement FIFO. Run it while the worker is waiting,
with permission to inspect both processes. Replay with
`--require-retirement-wait` requires that witness between record arrival
and public EOF, as well as the supervisor's locked-memory sample and
release signal after EOF. The host supplies these observations.

For ordinary gated exits, the earliest point at which the worker can
consume the retirement command is the later of read entry and signal.
Once both candidate workers have reached their retirement reads, their
different record-completion times drop out of the exit timestamp under
a common signal time and common remaining delay. Verus proves equality
at every stopped prefix under those conditions, including a permanent
stall. If either worker arrives late, the exact stopped timestamp
disagreement begins at the earlier of the two distinct exits. Forced
stops, host-visible record handoff, resource contention, and differences
in signal time or teardown delay still enter the deployment argument.
The outer launcher can include private joins after EOF, so this protocol
establishes a lower bound on release time. [Retirement proof](dispatcher_stream.rs)

The distributional theorem also covers workers that reach the read late
or never reach it. For each original stopped execution, compute a
reference exit timestamp using its signal time plus its remaining
teardown delay, observed at the same stop. An absent signal or infinite
delay gives an absent reference exit. Its timestamp differs from the
gated exit exactly when the reference exit was already visible at the
stop and the worker was absent or late at the signal. This comparison
uses the row's actual signal, delay and stop. It makes no independence
assumption about them.

For any test of the stopped exit timestamp, let ε bound the test gap on
the reference timestamps. If the probability of the preceding mismatch
event is p in the real law and q in the cover law, the test gap on the
gated exits is at most ε + p + q (capped at 1). Verus checks the count
inequalities for finite, rationally weighted laws with unequal numbers
of rows. The reference timestamps are mathematical quantities; using
them in a simulator still requires a law it can implement from its
permitted inputs. [Stopped exit and marginal bound](dispatcher_stream.rs)

At any stop strictly before public EOF, an ordinary exit gated by a
signal at or after EOF is absent in both arms. The distinguishing
advantage of that exit observation alone is exactly zero on these
paths, even with unrelated private progress and kernel delays. This
also holds if the signal never comes. It leaves other observations
before EOF, and failure paths that bypass the gate, in scope.

In the non-debug retirement-gate capture, the relay entered its read
85.168 µs after granting work. The private record arrived 9.157 s after
the grant. A live kernel sample observed the retirement read 182.232 s
before public EOF, with 1,261,502,464 bytes locked. The supervisor
observed the same locked-byte count and issued its command 729.886 ms
after EOF. It finished cleanup 944.014 ms after EOF.
[Replay](dispatcher-cover-retirement-gate-fixture/replay.json) ·
[Kernel wait sample](dispatcher-cover-retirement-gate-fixture/retirement-wait.json)

#### Sending the retirement command at public EOF

With `session.py launch --eof-retirement`, the honest development collector
preopens a nonblocking FIFO and writes the fixed byte 2 after its public
TCP EOF read returns. On the cover arm this happens before entering the
private close-thread join. A successful write grants the retained worker
permission to exit. The collector proceeds to its joins without waiting
for worker exit, memory release or acknowledgment. The supervisor still
checks the worker's ultimate exit status and cleans up an aborted epoch.
The previous supervisor-owned retirement profile remains available. In
the EOF profile, enforcing the earliest authorized write relies on the
collector following the protocol; the worker checks the command byte.

The genuine dispatcher collector performs the same write after its EOF
read and before joining its trace watcher. The current genuine profile
starts a public one-byte reader on the reserved core before admission.
The launcher witnesses its pending kernel read and CPU affinity, checks
the received byte and records the read return. The earlier genuine
profile left the byte queued until teardown. On the genuine arm the
existing private stdout collection still precedes EOF. A successful write has the
same public demand and count in both profiles. Blocking, errors, host
scheduling and receiver wakeups can differ. A failed write rejects the
capture. An error after the write can still leave a queued command.

For independent observation, run `eof_retirement_trace.py RUN
--witness-pid COLLECTOR_PID` while the port is open, then
`eof_retirement_trace.py RUN` after the collector exits. The witness
checks the result mount, collector command, FIFO inode and descriptor
flags. The archived syscall trace requires one successful one-byte write
followed by close on that descriptor after the witness. Replay with
`--require-eof-retirement` also checks the public EOF return bracket and
the recorded start of the subsequent join. Combine it with
`--require-retirement-wait` on the cover arm to require the independent
kernel observation of the waiting Qwen process.

For a successful write and an already waiting worker, the accepted byte
can become visible anywhere in the measured write interval. Given a
fixed remaining exit delay, the earliest and latest modeled exits are
the endpoints shifted by that delay. Verus shows that two such exit
intervals alone guarantee the same retained timestamp at a stop exactly
when both intervals are still in the future or both consist of the same
single timestamp. A measured write duration does not supply a bound on
the kernel's remaining delay. [Proof](dispatcher_stream.rs)


Both launchers now apply the same CPU selection rule and check the
listening relay's affinity and collector's effective CPU mask before the
public clock starts. For a paired replay, pass
`--require-matching-relay-cpus --require-paired-retirement-wait
--require-eof-retirement` to `compare_cover_transport.py`. The comparison
requires the same relay CPUs, reserved physical core and reader CPU. It
checks a waiting reader in each arm and reports the two write brackets
relative to each arm's observed public EOF return. The genuine reader
waits before admission. The earlier retained cover worker reaches its read
after producing its private record. The start of the wait, process
identity, memory traffic and exit behavior remain separate observations.

#### Prearming the protected retirement read

The newer enrolled `v3_private_record` build starts a dedicated retirement
reader before it locks its mappings and signals readiness. The supervisor
observes the reader's one-byte kernel read on the mounted retirement FIFO
and verifies its CPU affinity before launching the public relay. The work
grant still goes to the inference thread. After flushing the genuine
record, that thread joins the retirement reader before dropping its model
and workspace. A queued retirement command cannot by itself bypass
inference or record publication. The older binary still replays under its
original digest.

This ordering matters if the observer can identify the retirement read.
In the earlier asymmetric profile every admitted genuine reader had
entered that read by the public clock start. The older cover worker
could enter it only after its subsequent work grant. Verus proves that
this particular observable would have advantage 1 on such laws. With
both reads armed before admission, the predicate “has entered the
designated read” is true in both arms at every stop on or after the
public clock start, giving that predicate advantage 0. Exact read-entry
times, thread identity, returns and joins can still differ.

Replay can require both before-clock observations with
`compare_cover_transport.py --require-prearmed-retirement`. An
independent post-record observation checks that the cover reader is
still on the same FIFO. On the enrolled x86-64 host it can also observe
the inference thread waiting on a futex with the reader's namespace TID.
For ordinary completion, the modeled exit time is the later of the
owner reaching its join and the reader completing, plus the remaining
teardown delay. An unfinished owner or reader gives no ordinary exit.
[Worker and observer](retirement_wait.py) · [Stopped-execution proofs](dispatcher_stream.rs)

The paired report includes two clocks for interpreting the measurements.
The write bracket relative to the observer's final EOF sample is
`[write_begin − eof_end, write_end − eof_end]`. Relative to the actual
EOF syscall return, the conservative acceptance bracket is
`[write_begin − eof_end, write_end − eof_begin]`. The latter includes
both syscall widths. Neither bracket measures the remaining worker
teardown delay or bounds a deployment probability.

In the paired non-debug runs, the genuine and cover retirement reads were
witnessed 15.307 s and 15.205 s before their public clocks. Both collectors
accepted one retirement byte and both addressed outputs were `Прив`.
The acceptance intervals relative to the actual EOF return were
14.397–116.085 µs on the genuine run and 188.585–685.873 µs on the cover
run. These disjoint sample intervals leave the timing law open.
[Prearmed paired replay](dispatcher-cover-prearmed-retirement-fixture/comparison.json)

#### Fixed cleanup opportunity after public EOF

Launch with `--scheduled-retirement --standby-worker WORKER` to reserve
one prearmed Qwen process in either dispatcher arm. The addressed cover
worker receives the normal work grant. The genuine fixture reserves the
same worker and, in the original scheduled-retirement captures, leaves
its work grant pending while the genuine service
answers the client. Both collectors announce their observed public EOF
timestamp through a preopened nonblocking FIFO before their subsequent
joins. Both supervisors compute the same target on the monotonic clock,
**public EOF + 100 ms**. The offset is a public development policy choice.
The added EOF announcement and any delays it causes belong to the host
view.

At the first scheduling opportunity at or after the target and receipt
of the EOF anchor, the supervisor issues one SIGKILL through a process
handle obtained when the reserved container was admitted. It invokes
the same command regardless of private readiness, progress or completion.
The worker's ordinary retirement FIFO remains outside the collector
mount with no ordinary release command. Thus the normal post-record join
holds the model and workspace until the hard retirement. The supervisor
checks the container's exit status and separately observes its process
handle becoming readable. A current replay can also require a kernel
locked-byte sample at or after the target with `--require-cleanup-residency`.
An abort after a queued EOF still honors the target. Without a public
EOF, emergency fixture teardown is outside this scheduled path.

If the signal ends incomplete work, a private absence marker can close
collection for a missed cutoff. It cannot authorize delivery or stand
in for a genuine padded reply. Replay checks the missing record against
the zero cutoff bit, the retirement command, and the private collection
timestamps. Positive receipts keep the original genuine-record checks.
The CPU and memory stay occupied through the target, and a late request
can lose its answer.

The enrolled host tracer sees the return of `pidfd_send_signal` on the
supervisor thread. Its successful-return observer delivers the **same
acceptance event at the same observation time** to the public host
history and the simulator's cleanup-request state. The simulator receives
the event kind and public observation time. Private progress, page counts,
join state, and actual exit are absent from this projection. A pending
or failed command does not become an acceptance. Verus proves that at
every stopped prefix this projection is reconstructible from the host
history and preserves every finite-law observer test. This zero
incremental disclosure relies on that event already being host-visible.
The new physical signal, EOF announcement, tracing costs and their
timestamps still require comparison across deployments.

Replay with `--require-scheduled-retirement` checks the public anchor,
fixed target, one traced acceptance, its simulator projection and a
separate exit observation. The exit observation can precede the tracer's
observation of acceptance. When a non-readable pidfd probe precedes the
command, replay also brackets actual process exit relative to that
public acceptance. A successful signal does not establish the instant
at which the kernel reclaimed the last page or removed the cgroup.
[Supervisor and simulator](scheduled_retirement.py) ·
[Source checks and interruption controls](check_scheduled_retirement.py) ·
[Stopped-prefix proof](dispatcher_stream.rs)

In the paired 210-second captures both clients received the genuine
answer `Прив` with checkpoint bit 1. The genuine idle reservation
retained 1,263,624,192 locked bytes at the cleanup opportunity. The pre-call
clock readings followed the respective targets by 0.678 ms and 0.239 ms. Process
exit was observed 62.791 ms and 93.434 ms after public acceptance,
respectively. The positive cover capture predates the at-target memory
sample. These are individual observations. They supply no worst-case
deadline or distributional timing bound.
[Two-arm replay with cleanup and private delivery](dispatcher-cover-scheduled-retirement-fixture/comparison.json)

The last clock sample before the syscall lower-bounds kernel acceptance.
The earlier of the tracer's observation and the caller's post-success
sample upper-bounds it. Relative to each public target, acceptance was
in [0.678301, 0.886828] ms for the genuine run and [0.238905, 0.548211]
ms for cover. The intervals are disjoint in these two captures, even
allowing for observation delay. This does not estimate the probability
of a difference on a fresh run. A host that sees whether the *designated
reservation* was granted work also has a direct test on these profiles:
on successful admitted requests the genuine reservation stays idle and
the addressed cover reservation receives its grant. A proof against that
observer needs matching grants or a deployment that hides the distinction.

In a third live capture the test harness stopped the granted Qwen
reservation 207.042 s before cutoff. Its cover transport completed the
local receipt. The addressed record was absent, the checkpoint bit was
zero, and the private client received no text. The supervisor observed
the worker still stopped with 1,263,632,384 locked bytes at the cleanup
opportunity and issued the same termination command. The syscall
acceptance interval was [1.807, 2.032] ms after the public target (rounded
outward). Relative to the public observer's acceptance, the live pidfd
probe and subsequent readable pidfd bracket process exit in
[−0.685, 90.609] ms. The intervention exercises the unfinished-work path.
Its checkpoint outcome cannot estimate an ordinary run's miss rate.
[Interrupted Qwen replay](dispatcher-cover-scheduled-held-fixture/replay.json)

#### Matching the reservation grant

In the current scheduled profile the genuine collector opens the reserved
worker's grant FIFO before handling the request. When the relay finishes
forwarding the public request, each arm wakes its request thread and
writes the same one-byte grant to its reservation. Partial forwarding
issues no grant. The genuine worker computes on the fixed public input
`hello`; its padded result goes to the reserved FIFO and is ignored by
the genuine client. The enclave continues to answer the genuine request.
Both arms keep their reservations until the scheduled cleanup command.

For runs reaching the subsequent response read, the predicate “the
reservation has received a grant” is true in both arms. A stop between the
request return and response read can still separate the grant times.
The paired replay option `--require-matched-grants` brackets kernel
acceptance by each pre-write sample and next read entry. Verus checks
which stops necessarily match or necessarily differ given those brackets.
A host that records a timestamp can retain that difference at later stops.
The proof also leaves record consumption, scheduler delays and cache and
memory effects in the host view.

The phase order alone determines the grant bit exactly before request
completion and after response-read entry. Between them, Verus constructs
two prefixes with identical public phases and opposite grant bits. For a
coupled pair, any test of the public history augmented with this bit is
bounded by the probability of either a public-history difference or a
stop in that unresolved phase. An adaptive observer can select such a
stop even when the interval is short.

The new genuine run and the archived addressed cover run both returned
`Прив` at the 210-second checkpoint. Relative to the relay's clock sample
after the final request send, the grant intervals were [357.948, 438.820] µs
for genuine and [57.564, 144.660] µs for cover. Moving the origin back to
the kernel return widens the upper bounds by the widths of the final send
brackets. The kernel-relative intervals were [357.948, 1437.548] µs and
[57.564, 238.045] µs. They establish a difference in the grant bits
throughout [238.045, 357.948) µs. At 300 µs, cover had certainly received
its grant and genuine had yet to receive it. At 200 µs, the cover outcome
is unresolved on the kernel-relative clock. The genuine reservation
produced its padded cover record about 7.596 seconds after the pre-write
clock sample and retained 1,263,628,288 locked bytes at cleanup.
[Positive paired replay](dispatcher-real-scheduled-shadow-fixture/comparison.json) ·
[Genuine reservation and client output](dispatcher-real-scheduled-shadow-fixture/replay.json)

#### Grant acceptance before startup wake

For a reserved request, both callbacks now write the one-byte grant and
sample its successful return before signaling the startup thread. If the
write fails, the callback raises and the startup continuation never runs,
including during cleanup. A stop that has already seen the startup wake
therefore implies grant acceptance even if the relay has yet to enter
the response read. Before the wake or the response read, a stop after
request forwarding can still observe either grant state. The proof
retains both original observation bits in the host history.
The paired replay option `--require-grant-before-wake` requires both
return samples and checks their order. It uses the observed write return
to tighten the upper endpoint of each grant interval.

#### Host-selected grant, delay or stop

New scheduled reservations enroll the relay's public decision and one
nonblocking grant write by default (`--public-grant grant`). The host may
defer that decision by a public interval using `--grant-delay-ms` or
terminate at the decision using `--public-grant stop`. A stop ends the
observed prefix before the write. A failed write records its observed
error and keeps the startup continuation asleep. Normal application
replay still requires a completed epoch. The relay archives a terminal
decision in `session/public-grant.json`; the standalone `public_grant.py`
checker also accepts an event count for inspecting a shorter prefix.

One append makes each command or observed outcome available to the host
recorder and its simulator view. A pending syscall contributes no return.
The callback records successful return before allowing startup. The model
allows an adaptive host policy with a common random tape. With identical
public history the decision is identical pointwise, including after a delay.
Forwarding the observable outcome has zero incremental advantage at each
stop. Kernel acceptance before that observation, write failures, actual
wake, scheduler delays, and effects after a stop remain in the underlying
experiment. The fixture CLI runs a selected delay and terminal action;
the policy theorem quantifies over functions of the public history.
[Public grant driver and prefix replay](public_grant.py) · [Verus proof](dispatcher_stream.rs)

The fixed-round reservation build uses the same 1,052-byte token envelope
and `v3_wire::evaluate` as the bounded enclave service. Its trusted input
owner encodes the bounded prompt before worker admission and mounts the
envelope outside the relay's mount. After the grant, the worker reads that
fixed width and the evaluator runs all 262 rounds on ordinary completion,
including for a malformed token envelope. The 16-byte padded record
retains the genuine result. The verifier ties this schedule to the pinned
worker executable. Pre-admission tokenization, host access to the
development mounts, truncation at a public stop, and physical timing are
separate obligations. The variable-round reference still serves as the
independent answer check.

The pinned Linux GNU reservation executable has SHA-256
`50c7ad69292c2c23c41c1264d0031f7e0286b0a2c25bf3a26f6a18a80bbc17c3`.
Build with `cargo build --locked --offline --release --features v3-oblivious --example v3_private_record`
after sourcing `scripts/env.sh`. Its standby path calls the fixed evaluator;
the separate `prepare` command uses the ordinary reference generator.
The GNU reservation and the staged musl service have different linked
arithmetic implementations. In particular, the staged service uses its
integer divider. Their common source-level round count does not establish
identical hardware traces.

The [linked worker check](check_fixed_worker.py) resolves the reserved
path's fixed-width read, evaluator and decoder-step call in the pinned GNU
ELF. It checks the round counter, its 262 limit, and the loop's control
transfers. It covers the number of step calls on ordinary completion;
the instructions and memory accesses inside each step require separate
analysis.

For repeated adaptive delays, Verus follows the host policy one decision
at a time. The two stopped command histories differ exactly when a
selected action has different observable effects on their common prefix.
An unchosen grant outcome contributes zero. An actual timestamp or cost
of observing a stop can still differ and is included through the stop.
For a finite coupling of the original runs, any test's advantage is at
most the probability of such a reached difference. No independence
assumption on delay choices, scheduler state or host randomness is used.
The coupling must still preserve each original run's law.

With a selected 10 ms delay and terminal grant on both arms, both
checkpoints released `Прив`. Relative to the final request-send kernel
return, grant acceptance fell within [10.351437, 11.843121] ms for genuine
and [10.329739, 10.987036] ms for cover. Those intervals overlap. The
genuine reservation published its fixed-width record 144.935 s after
its pre-write grant sample; cover took 144.020 s. Both retained
1,263,636,480 locked bytes at cleanup. The two public tapes replay through
the grant command with the outcome pending, then through observed
acceptance. Their timing evidence describes these runs.
[Fixed-round pair](dispatcher-real-public-grant-fixed-fixture/comparison.json) ·
[Genuine host action history](dispatcher-real-public-grant-fixed-fixture/public-grant.json) ·
[Addressed host action history](dispatcher-cover-public-grant-fixed-fixture/public-grant.json)

A separate live epoch selected a 10 ms delay followed by stop. Its grant
tape ends at that public stop. The observer captured the challenge, signed
offer, first and second flights, and request. The launcher terminated this
prefix and cleaned up the enclave before any response or receipt was
captured. The signed offer can be reverified at the recorded end of the
launch with `public_grant.py public-grant.json --verify-stopped-epoch VERIFIER`.
The grant tape is the local relay's evidence. The enclave signature covers
the offer. [Stopped epoch replay](dispatcher-real-public-grant-stop-fixture/replay.json)

On the pinned reservation ELF, the codec checker follows the actual
instruction path with the request words, token IDs and validity bits
treated as private. Request decoding takes 5,774 instructions and 524
non-stack data accesses, including all 261 input slots and 261 output
stores. Reply encoding takes 23 instructions and eight non-stack data
accesses. Both paths use public effective addresses for all input values,
given the same public buffer and stack bases on ordinary entry. These
counts also pass the original fixed-array service check. The deployed
borrowed-slice service uses different codec instructions.

Run `check_fixed_worker.py WORKER --service SERVICE` with the split-deadline
Nitro service to compare the two linked binaries directly. The checker
matched 387 bytes of embedding-scan code, 1,029 bytes of matrix-vector
code and 468 bytes of outer generation-loop code. The compared spans
exclude the external memset and decoder-step calls and panic paths.
Instruction identity in those spans supports transferring their
architectural analysis where the same public entry invariants hold.
It leaves the worker's remaining callees and physical timing open.

The worker check also follows 521 reachable instruction sites inside
`decoder_attention::run` through ordinary return or entry to a bounds
error. Tensor contents and SIMD values may vary. With common public
arguments, descriptor metadata, buffer and stack layout, each branch
decision and effective address in this scope is independent of those
private values. Both private-pointer controls are rejected. The check
assumes valid disjoint storage, ordinary ABI returns and masked FP
exceptions. It verifies the import of GNU libc memset and common call
arguments; its implementation and the panic runtime remain outside
this check.

The linked exponential executes 149 instructions per call. Square root
executes 898, including two public loops with 23 and 24 branch visits.
Comparison with the pinned split-deadline service matches every instruction
site in both routines, the referenced constant bytes, and the correspondence
between their constant addresses. This is architectural evidence. The
worker's attention function still performs hardware division on private
values, so the service's integer-divider timing argument cannot transfer.

### Integer division in the reserved worker

The musl reservation uses the service's fixed-work integer implementation
of binary32 division. Two clean staged builds reproduced SHA-256
`9d58042bf3ed5755538ad7a34338f3ce937d7bb2c883e84453e63b28211b33ca`.
The launcher accepts that executable for the public-grant worker. Paired
replay can require it in both reservations with `--require-integer-divider`.

From the repository root, with a fresh `STAGE` and the pinned toolchain:

```sh
source scripts/env.sh
d=proof/v3-oblivious-inference
python3 -B "$d/stage.py" "$STAGE" --integer-divider
cp Cargo.lock "$STAGE/Cargo.lock"
(cd "$STAGE" && cargo build --locked --offline --release --features v3-oblivious --target x86_64-unknown-linux-musl --example v3_private_record)
python3 -B "$d/check_integer_worker.py" "$INTEGER_SERVICE" "$STAGE/target/x86_64-unknown-linux-musl/release/examples/v3_private_record" "$Z3"
```

The comparison uses the earlier audited integer service (SHA-256
`5e5fbbc341cd1df71aacb02b27dc39f86ab9159ba26a47dc68a3df124d597c5e`).
All 15 common inference symbols match across 3,541 distinct instruction
sites, including decoder step, normalization, attention, generation, and
the integer divider. The checker resolves their static references under
a single one-to-one correspondence of 61 address pairs. It accounts for
the build-specific crate identifier and source path prefix in panic
metadata. Runtime handling of a panic and the distinct diagnostic strings
are outside the equivalence. The linked memcpy and memset code also
matches. The checker resolves the standby reader and evaluator calls,
replays the wire codecs, scans the worker for hardware floating-point
division, and checks the divider's result and architectural schedule on
arbitrary binary32 operands. [Native worker replay](check_integer_worker.py)

These checks cover the ordinary inference arithmetic in the worker.
The deployment bound still requires a joint bound for reached differences
in time, failures, resource observations, and partial I/O through the host's
chosen stop. The development supervisor can access the mounted input.
A deployment claiming secrecy against that supervisor needs a protected
input and execution boundary.

The borrowed-records worker also matches the **split-deadline service used
by the dispatcher**. Two builds reproduced SHA-256
`2a6605c4c06f2ee6533ffc2ec5c06f29896278928b9b7d2da0e90543aaf1a182`.
Use `--integer-divider --borrowed-records --timed-response` when staging
the worker. Pass `--dispatch-service` and the pinned split-deadline service
to the same checker. It matches all 15 service inference symbols, including
the deployed cache append, decoder step, normalization, generation and
borrowed wire codecs. There are 4,011 distinct instruction sites and 70
static address pairs. It also checks that the worker passes a 1,052-byte
request and a 16-byte destination to its evaluator. Reservation replay
identifies this build with `dispatch_service_kernels`. The enclosing I/O,
cancellation callback, addresses at runtime and physical timing still have
their own proof obligations.

In a signed Nitro pair using the first integer worker (`9d58042b…`), the
host selected a 10 ms delay and grant. Both arms recorded acceptance before
startup wake. The shadow worker produced its record 152.669 s after the
pre-write sample, and the addressed worker took 150.779 s. Both readiness
bits were one at 210 s, and both addressed answers were `Прив`. The public
notification was observed 1.502 ms after its target in the genuine run and
0.731 ms after its target in cover. The recorded forwarding demands and
byte counts matched. These are observations of two executions. [Paired
replay](dispatcher-real-public-grant-integer-fixture/comparison.json)

Two further launches used the borrowed-records worker (`2a6605c4…`) and
selected a public stop after a 10 ms delay. Both observed histories end
after delay and stop, before a grant write. Both captured the signed offer
and complete request, and both launchers cleaned up the enclave. These
stopped epochs exercise setup and public control. The 15-symbol comparison
provides the inference evidence for this build. [Genuine stopped
prefix](dispatcher-real-dispatch-worker-stop-fixture/replay.json) ·
[Cover stopped prefix](dispatcher-cover-dispatch-worker-stop-fixture/replay.json)

### Trusted-client datagram admission

A separate Linux worker profile accepts **one private datagram** on a
connected, unnamed Unix socketpair. The input owner and the worker run on
the trusted client machine. The socket carries the entire 1,052-byte token
envelope. The worker has no prompt mount or grant descriptor. It loads the
model and workspace, locks its current mappings, reports startup on the
private socket, and waits. A single successful send supplies both the
request and permission to evaluate. The sender can use the existing
public grant policy with `PublicGrant.admit(port, envelope)`. Delay and
stop precede the write, and socket backpressure can yield an observed
error. The grant tape contains the decision and its observed outcome.

The worker receives up to 1,053 bytes so longer datagrams cannot pass as
complete requests. Only a returned length of 1,052 reaches the evaluator.
An exact-width invalid envelope goes through the evaluator's padded
failure path. A short or oversized message ends the epoch's opportunity.
The worker attempts one private 16-byte record send and keeps the
reservation until the supervisor retires it. The socket is internal to the
protected functionality; the record still requires the addressed receipt,
cutoff, and successful dispatch before any external recipient delivery.
[Worker](../../examples/v3_mailbox_worker.rs) · [Admission sender](public_grant.py)

Verus verifies that evaluation can start at most once over any finite
history. Its entire input is the first datagram published before retirement.
This holds even if a later sender attempts to replace or extend the request.
For a fixed-width sender, authorization at every stop can be
reconstructed from successful publication and retirement, even if the
private worker never runs. When these events are already public, appending
authorization to that public history gives zero incremental distinguishing
advantage. If the host only observes the send command and its later return,
two prefixes before that return can have the same observations while only
one worker has entered evaluation. This is a transport boundary condition
even with atomic datagrams. [Stopped-prefix proof](mailbox_admission.rs)

Two clean borrowed-records builds reproduced worker SHA-256
`d043dad09967b47d67e27208e7c25cd2f775610040c0790bc0c81765c4e0ca0e`.
The checker compares all 15 inference symbols with the split-deadline service
across 4,011 distinct instruction sites and 70 static address pairs. It
checks the compiled receive width, the exact-length branch dominating the
single evaluator call, the reply send width, and the retention loop. A
mutated branch bypassing the length check fails verification.
[Native and local socket replay](check_mailbox_worker.py)

```sh
source scripts/env.sh
d=proof/v3-oblivious-inference
python3 -B "$d/stage.py" "$STAGE" --integer-divider --borrowed-records --timed-response
cp Cargo.lock "$STAGE/Cargo.lock"
(cd "$STAGE" && cargo build --locked --offline --release --features v3-oblivious --target x86_64-unknown-linux-musl --example v3_mailbox_worker --example v3_private_record)
examples="$STAGE/target/x86_64-unknown-linux-musl/release/examples"
for mode in grant stop short oversize invalid; do
  python3 -B "$d/check_mailbox_worker.py" "$examples/v3_mailbox_worker" "$DISPATCH_SERVICE" --exercise "$mode" --weights "$WEIGHTS" --encoder "$examples/v3_private_record"
done
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating "$d/mailbox_admission.rs"
```

The local exercise uses a single owner and an unnamed socketpair. The
owner processes the 16-byte record privately; its test retirement kills
the reserved worker. The signed dispatcher pair above uses the older
host-mounted worker. Integrating the mailbox into a split deployment
requires putting both socket ends and the record latch on the trusted
machine, binding publication to the public epoch, and applying retirement
there on the public schedule. Client-side contention and effects visible
over the network still count toward the stopped application view.

The live local socket controls exercised all five modes with the pinned
Qwen weights. For `Привет!` the private record decoded to `Прив`. An
all-zero 1,052-byte envelope went through evaluation and returned a
16-byte padded failure with count zero. A stop sent no request. Short
and oversized packets produced no immediate record, and all five workers
were alive when the test owner retired them. The exact-width and retention
properties also have the linked control-flow check above. These runs used
one machine; they measure neither a protected remote deployment nor a
worst-case timing distribution.

### Mailbox admission in the addressed dispatcher client

The split client profile now ties the private worker and the receipt ticket
to one client invocation. On the trusted Linux machine the owner creates
two fresh socketpairs. One connects only to the reserved worker, the other
to the pinned cover client. On the latter socket the client writes one
local admission cue after its authenticated, padded request write succeeds.
The trusted owner then encodes the genuine prompt and publishes its envelope
on the worker socket. The TCP relay receives the ordinary encrypted cover
request. The cue identifies local request-write completion. A remote relay
may accept or forward those bytes at a different time.

The pinned client uses that same owner socket to supply its existing local
receipt ticket at cutoff. The owner registers a complete padded record
only on a strictly earlier clock sample. It freezes the conjunction of
that record and the ticket once, and returns the one-bit result. It passes
the record to the private decoder only after a positive latch and successful
client exit. A separate supervisor thread accepts the public retirement
command even while the owner is reading private input, waiting for the
client, or writing private output. A private failure after admission waits
for retirement during cleanup. Socket loss, setup failure, read timing,
late registration, and actual exit still matter to the experiment.
[Trusted owner](trusted_mailbox_epoch.py) · [Admission check](check_trusted_mailbox_epoch.py)

To build, add `--mailbox-admission` to the existing full public-dispatcher
cover staging flags. The development client SHA-256 is
`939f093029e2a1bfb41913672aa92750fd2229dfcf20d1df557666d756a502da`.
The enrolled split-deadline service, mailbox worker, policy and private
decoder retain their existing pins. The machine-code checker resolves the
cue byte, the cloned stdin descriptor, the write helper and the preceding
request-frame success edge. The owner runs with a public notification
socket already bound, and a per-epoch inherited descriptor carrying the
supervisor's retirement command (one byte of value 2). The genuine bounded
prompt comes from private stdin, and stdout is the addressed private sink.

```sh
d=proof/v3-oblivious-inference
python3 -B "$d/trusted_mailbox_epoch.py" "$CLIENT" "$POLICY" "$WORKER" "$WEIGHTS" "$ENCODER" "$NOTIFICATION_SOCKET" "$RELAY_ADDRESS" --seconds 210 --retire-fd "$RETIRE_FD"
python3 -B "$d/check_trusted_mailbox_epoch.py" "$CLIENT"
```

For a profile where the remote host chooses whether to grant work, pass
`--grant-fd` in addition to the retirement descriptor. Each descriptor must
belong to this particular epoch. A byte of value 1 grants work; zero or EOF
withholds permission. The trusted owner waits for both the local authenticated
cue and the host decision in either order. A private encoder then reads the
bounded prompt. Its process exit is polled alongside the client receipt
socket, so a blocked private stdin can still result in a final cutoff miss.
An encoder failure or failed mailbox send leaves the private slot empty.
The delay between observing the two cues and actual publication still
needs a deployment timing bound.

For the host-granted variant, Verus composes the owner's two-cue rule with
the datagram proof over every finite prefix. If the worker enters evaluation,
the client sent its request and the host's first decision granted work.
The worker consumes exactly the first packet published before its exit.
Given a registered record satisfying the evaluator's contract for that input,
a private result requires strict pre-cutoff registration, the local receipt
ticket, and successful joined dispatch. Worker exit can precede cutoff when
the trusted owner already holds the record. This proof concerns record
identity and authorization. It assumes the instance owns the corresponding
client, mailbox and control descriptors. Actual arrival times, failed
handoffs and partial output still belong in the stopped-view comparison.
[Owner and release theorem](mailbox_owner.rs)

In the live local-admission fixture with a separate public collector
process, the trusted client observed its write completion 53.883 ms before
the collector sampled completion of onward request forwarding. The
registered record survived public retirement and its private answer was
`Прив` after the 210-second cutoff. The collector handled framed ciphertext,
the public receipt and the retirement command. Both processes ran on the
same development machine. [Public transport](dispatcher-mailbox-local-admission-fixture/transport.json)
· [Trusted owner evidence](dispatcher-mailbox-local-admission-fixture/owner.json)

Pass `--z3 "$Z3"` to the split client checker to replay the linked write
loops. With the enrolled 1,052-byte plaintext profile and the TCP adapter's
count/error contract, Z3 verifies the cursor for the four-byte frame header
and the 1,081-byte encrypted body across arbitrary short writes and
interruptions. A zero-progress write or terminal error takes the failure
exit. The admission cue requires the success return from this frame writer.
These checks concern bytes accepted by the local TCP stack; onward relay
forwarding and the separate host grant have their own observations.

In the host-granted live fixture, the local client finished its request
write 40.387 ms before the independent collector finished forwarding the
request. The collector then granted work. The owner observed both cues
before publishing the private work, and registered the record 58.533 s
before the 210 s cutoff. The recipient obtained `Прив` after dispatch
completed. Replay this fixture with `--require-host-grant` to check the
collector and owner evidence together. The native Z3 check also covers
the receipt's four-byte header and 32-byte digest transfer. These
single-machine observations establish the event order for this run.
[Public transport](dispatcher-mailbox-host-grant-fixture/transport.json) ·
[Trusted owner evidence](dispatcher-mailbox-host-grant-fixture/owner.json)

After the worker's startup acknowledgment the owner switches its mailbox
to nonblocking mode. Python's positive startup socket timeout otherwise
polls for writability even on a send with `MSG_DONTWAIT`. The integrated
checker fills the worker's receive queue before both authorization cues,
keeps it full, and observes `EAGAIN` followed by a zero cutoff reply.
This removes the startup timeout from this failure path. Scheduler delay
and the probability of queue saturation remain outside this check.

New relay captures also archive `relay-grant.json`, sampled at the public
control pipe. The relay records its command before writing and exposes
the kernel return to the simulator when it observes that return. The
trusted owner's later private mailbox publication is a distinct operation.
The checker exercises successful relay acceptance and a closed reader
(`EPIPE`). The older host-granted Qwen fixture predates this relay log.

### Host stop before the mailbox grant

At the forwarded request the fixture relay can take a host policy over the
ordered public frame bytes and forwarding timestamps. It may grant, delay,
or stop. A stop ends forwarding at the request, writes no grant, and closes
the dedicated control channels when the collector exits. The owner can
still have a local authenticated request cue. With no positive decision,
Verus proves at every finite prefix that the owner makes zero publication
attempts and the worker has zero evaluation entries. The owner starts
watching for a response only after successful datagram publication. Its
readiness bit can never be positive and addressed delivery stays empty
for any candidate contents, cutoff, ticket or join result. This leaves the timing of the stopped prefix, the
public notification and process cleanup to be matched.
[Owner proof](mailbox_owner.rs)

In the signed mailbox run with a 10 ms host delay, the owner observed the
local cue, received no positive grant, never requested private input, and
emitted a zero notification at its dispatch opportunity. The five frames
through the request were forwarded. The native relay exited successfully;
its launcher observed exit 181.064 s after the public stop. The socket
collector and the native TCP/vsock relay are separate processes. Replay
with `--require-host-stop`. [Public stop](dispatcher-mailbox-host-stop-fixture/relay-grant.json)
· [Owner and latch](dispatcher-mailbox-host-stop-fixture/owner.json)
· [Relay wait and cleanup](dispatcher-mailbox-host-stop-fixture/result.json)

A launcher can give this collector the process handle for its own one-epoch
native relay using `--relay-pidfd`. On an explicit public stop the collector
signals that handle once, before waiting for any protected result. In a
second signed run with the same 10 ms stop policy, the signal returned
13.08 µs after issue. The launcher's independent pidfd observer saw relay
exit 0.582 ms after the stop. The trusted supervisor observed the private
worker's exit 89.364 ms after the stop when its control channel closed.
The client still published its zero notification at the checkpoint dispatch
opportunity. Both exit statuses were SIGKILL. Replay with
`--require-relay-stop`, which also checks the signed five-frame prefix,
the distinct process observations, absence of private input and restoration
of the enclave allocation. The ordinary-run exit timestamp above came from
the launcher's wait. These are individual observations with different
observation methods. They provide no worst-case latency guarantee.
[Signal issue and return](dispatcher-mailbox-relay-stop-fixture/transport.json)
· [Independent exit observation](dispatcher-mailbox-relay-stop-fixture/result.json)
· [Worker exit and client dispatch](dispatcher-mailbox-relay-stop-fixture/owner.json)


The mailbox event-loop check queues a valid-width candidate in three
cases: grant refusal, stalled encoding, and failed publication to a full
worker queue. Even a positive ticket gives a zero cutoff reply in each.
Restoring the unconditional response watch fails this control. For a
successful publication, a response already queued when the watch is
installed remains readable. Authenticity after publication still depends
on the dedicated socket and enrolled worker. In the pinned worker the
native control-flow check verifies the one-byte startup send and that the
16-byte response send requires a return from evaluation, using its output
buffer. [Worker check](check_mailbox_worker.py) ·
[Owner event-loop check](check_trusted_mailbox_epoch.py)

The mailbox owner proof now computes joined release from the latched bit
and the owner's actual registered record. For any prefix before the first
valid query and any suffix after it, a successful join releases exactly
the candidate present at that query if its local ticket was positive.
A failed join yields no record. Later candidates, repeated queries and
worker exit cannot change that choice. Sample times in the model are
nanoseconds relative to the public deadline. A candidate must have the
16-byte V3A1 format and a strictly negative sample time. A query can
first latch at time zero. Accepting a candidate exactly at zero fails
the deadline proof. The runtime rejects an invalid query by raising an
error; the model permits further events while preserving the latch.
This is a safety result for the record selected at join. Actual query,
join and recipient I/O times remain part of the execution-law obligation.
[First checkpoint and joined release](mailbox_owner.rs)

### Selection after client exit at a stopped mailbox epoch

Given the cutoff disclosure and the corresponding dispatcher's join result
at the same observation, a simulator can compute eligibility for record
selection. It needs neither the request nor the private registration time.
The join result is an input to this conditional statement. The control
pipe's grant acceptance does not supply it.

The owner consumes its slot after the join. The proof constructs two finite
prefixes with identical readiness and join observations. Exactly one has
consumed the eligible record. For any coupling matching those observations,
the probability of disagreement on whether a record was selected equals
the probability that the record was eligible and exactly one owner has
consumed its slot at the chosen stops. Ineligible epochs contribute zero.
This concerns the owner's internal selection. To turn a selection mismatch
into a distinguishing observation requires a visible consequence, such as
a different recipient read. Processing the record, writing partial bytes
and observing flush or failure have separate outcomes.
[Stopped selection and reachable pending interval](mailbox_owner.rs)

The CLI writes the remaining suffix of the addressed answer after each
positive short write, retries interrupted writes, and flushes after all
bytes have been accepted. For an empty answer it still flushes. A zero
or missing write count and a failed flush cannot report successful
delivery. The event-loop checker exercises these cases, including splits
inside UTF-8 code points. [CLI](trusted_mailbox_epoch.py) ·
[Recipient checks](check_trusted_mailbox_epoch.py)

Replay the signed positive run with `--require-host-grant --require-take`.
The trusted owner sampled the completed take 3.575 µs after its joined
client sample. Decoding and returning from the fixture's in-memory answer
callback took another 1.478 ms. The callback received `Прив`. These clock
differences describe one run and include observation overhead. The fixture
does not time CLI stdout, recipient reads or flush. [Owner samples](dispatcher-mailbox-joined-take-fixture/owner.json)
· [Independent transport](dispatcher-mailbox-joined-take-fixture/transport.json)

### Mailbox recipient pipe at an adaptive stop

The mailbox CLI uses an unbuffered stdout descriptor. On an ordinary
Linux byte-stream pipe the 1,024-byte decoder output capacity fits in
PIPE_BUF, so a nonempty bounded answer is appended atomically. Blocking
and failure are still possible. A reader may consume part of the append
before the writer observes its return. The isolated kernel checks cover
all lengths from zero through 1,024, partial consumption, count queries,
hangup with buffered bytes, EOF and refusal on a full nonblocking pipe.
[Linux pipe semantics](https://man7.org/linux/man-pages/man7/pipe.7.html)
· [CLI and kernel checks](check_trusted_mailbox_epoch.py)

The Verus result compares two initially empty, single-answer recipient
pipes with the same genuine text and ordinary nonblocking reads. At a
common cursor a byte-count query distinguishes different unread lengths.
A readiness query can also distinguish last-writer closure. A positive
read distinguishes publication skew only while unread text remains, and
distinguishes closure with empty buffers. A zero-length read adds no
distinction. The theorem covers policies choosing each probe or stopping
from the previous replies. The transcripts differ exactly when a probe
samples one of those differences. Internal slot consumption alone adds
no term for these replies. Conditional on a coupling, the probability
of such a sampled difference bounds the advantage from these reply
values. Timing, other errors, other observers and their joint law still
require separate accounting. [Composition with mailbox eligibility](mailbox_pipe.rs)

The adaptive reader can now decide from the entire sequence of observed
metadata and recipient returns. Each row can carry a timestamp or other
host-visible events, including a sample while a call is pending. Ordinary
short reads advance the shared cursor by the returned byte count. An
interrupted or failed read advances it by zero. Linux EAGAIN has the same
reply whether supplied as errno 11 or derived from an empty open pipe.
Different transfer limits can still yield the same reply if the entire
remaining suffix fits. Metadata must include every distinction visible
to the chosen observer, and the finite fuel must cover its stopping rule.

For a finite weighted coupling with the original marginals, let M be its
positive total mass and D the mass of pairs whose reader samples a first
difference. Verus proves that every test of the stopped row transcript
has advantage at most D/M. This accounts for correlated timing, errors
and bytes in one event, without an independence assumption. The bound is
sharp over the modeled laws: for arbitrary shared and skewed masses, two
pending observations with the same empty pipe and one differing timestamp
give a test of advantage exactly skewed/(shared + skewed), for a positive
denominator. This construction assigns abstract clock values. The
physical deployment still needs evidence for its own joint law and D.
[Weighted bound and timing witness](mailbox_pipe.rs)

### Exact distance from independent mailbox execution laws

For one bounded request and a fixed reader strategy, supply each arm's
finite law over its own initial state and tapes. The arms may have different
numbers of tapes, weights and totals. Run the strategy to its stop in each
arm and bin the results by the **entire observed view**, including the
reader's known initial context and its own random coins. For real and ideal
probabilities P(v) and Q(v) in each bin, the optimal terminal test has
advantage exactly 1 − Σᵥ min(P(v), Q(v)). This computes the distance without
selecting a coupling. Any certified lower masses can replace P and Q inside
the overlap sum to obtain an upper bound. Missing bins can contribute zero.
The proof handles unequal positive arm totals explicitly.

Keeping the reader's own coin in the view matters. In the verified
two-outcome example, a fair coin equals the returned metadata bit in one
world and equals its complement in the other. Every test that sees only
the returned history has advantage zero. Testing equality with the known
coin has advantage one. Each probe remains pending in both worlds.

Run `python3 -B proof/v3-oblivious-inference/check_addressed_delivery.py`
with the repository Verus environment. This verifies the mailbox transcript
together with the V3 history aggregation and finite-law distance theorems.
Applying the result to the deployment requires certified mass for the
original observations under every permitted strategy. Fixture frequencies
alone do not certify those masses. [Independent-law theorem and partial certificate](mailbox_laws.rs)

### Worst adaptive reader for finite mailbox laws

Given both original finite tape laws, a finite probe menu at each public
history, and a probe budget, the verified backward calculation finds the
largest distinguishing advantage over **all** reader policies for that
game. At a prefix with real and ideal masses L and R, stopping can score
L or R according to the decision. Probing scores the sum of the optimal
continuation scores over the distinct visible replies. Take the largest
of these choices. With equal positive root mass M, the exact advantage
is (root score − M)/M. Different integer tape totals can first be put over
a common denominator. The maximizing policy depends only on the public
history and remaining budget.

The branch construction replays each tape against the actual probe and
visible history, combines identical replies across and within arms, and
conserves each arm's mass separately. The proof compares the calculated
score with actual acceptances on the supplied tapes, including policies
that stop early. The mailbox specialization feeds timestamps, pending
calls, short reads and failures into the same reply tree and advances
the cursor by the bytes actually returned. [Optimal policy](mailbox_policy.rs)
· [Tape accounting and attained advantage](mailbox_policy_law.rs)

For a randomized reader with the same coin distribution in both worlds,
fixing a coin tape leaves the system randomness in each conditional law.
The exact distance with the coin revealed is the weighted mean of the
conditional distances. A uniform bound for deterministic coin fixings
therefore covers randomized readers. Any violation yields a positive-weight
coin fixing violating the same bound. Applying the backward calculation to
each coin fixing requires the actual conditional tape laws, including any
correlation with known context. Neither finite probe menus nor branch
weights have been certified for the entire deployed host interface.
[Randomized reader reduction](mailbox_laws.rs)

### Partial-law certificate for every adaptive mailbox reader

It suffices to certify portions of the two action-aware tape distributions.
Use a common mass unit and let M be the full positive mass of each arm.
Let L and R be the certified masses; these can differ. Compute the optimal
classification score S on the certified tapes using the same public probe
menu and budget as the target game. Every legal reader then has advantage
at most **1 − (L + R − S)/M** on the full laws. The proof permits arbitrary
responses from the uncertified tapes, including on paths absent from the
certified portions. The term L + R − S is the smallest misclassification
mass on the certified runs. Adding genuine mass to either certificate
can only improve or preserve this guarantee, even if the optimal probing
policy changes.

In a verified two-reply example, the certified real counts are (6, 2)
and the certified ideal counts are (2, 3). With total mass 10 per arm,
the certificate gives overlap of at least 4/10 and advantage at most
6/10 for any positive finite probe budget. One completion puts the
remaining 2 real counts on the first reply and the remaining 5 ideal
counts on the second. A one-probe reader then attains 6/10. These counts
illustrate the theorem. A deployment certificate still requires justified
lower masses on original action-aware behavior for all covered histories.
[Partial-law bound, monotonicity and sharp example](mailbox_policy_law.rs)

### Comparing public EOF with the same relay observer

The genuine dispatcher and trusted-mailbox cover fixtures use the same
seven-frame relay collector, a 210-second cutoff, and a public grant
with zero requested delay. In each run the collector timestamps the
return of its own EOF read after forwarding the receipt. The genuine
worker's pinned executable loads the TCP descriptor and calls libc
`close` immediately after the protocol request returns normally. There
is no intervening checkpoint wait on that instruction path. The host
can still delay either the close or the observation of EOF.

Replay both signed offers and check the archived timing observations with

```sh
cd proof/v3-oblivious-inference
python3 -B check_trusted_mailbox_epoch.py "$mailbox_client" \
  --require-host-grant --require-take --fixture dispatcher-mailbox-joined-take-fixture \
  --real-peer dispatcher-mailbox-real-peer-fixture --verifier "$offer_verifier" \
  --genuine-client "$genuine_dispatch_client"
```

The verifier authenticates the enclave offers against the pinned policy.
Host timestamps come from the collector's monotonic clock. The genuine
harness drains the grant and retirement pipes and verifies their bytes.
The cover owner uses those signals to control its private worker. This
difference matters for comparisons involving contention or worker exit.
The launch harness's generic `prompt` field is a legacy default. The genuine
[capture program](capture_mailbox_real.py) supplies `Привет!` to the pinned
client. The cover session sends `hello` on its public path and uses
`Привет!` on its private path.

| Collector observation | Genuine | Mailbox cover |
| --- | ---: | ---: |
| Signed offer body (bytes) | 4,671 | 4,672 |
| Forwarded request to forwarded response (s) | 180.997979389 | 180.998131088 |
| Forwarded receipt to observed EOF (µs) | 5.654 | 5.389 |
| Observed EOF relative to cutoff (s) | −26.344942512 | −27.894793517 |

Both addressed clients released `Прив`. The older genuine public-grant
fixture observed EOF 104.261 ms after its cutoff under a different
collector and a 10 ms grant delay. The new genuine epoch supplies a
counterexample to the claim that genuine EOF must follow cutoff. Each
column describes one successful execution. Neither the common ordering
nor the differences in offer width and timing establish a probability
for a host observation across executions.
[Genuine relay observations](dispatcher-mailbox-real-peer-fixture/transport.json)
· [Cover relay observations](dispatcher-mailbox-joined-take-fixture/transport.json)

### Genuine and cover runs with a prestarted mailbox worker

The genuine capture accepts `--shadow-assets WORKER WEIGHTS ENCODER`. A
separate trusted owner waits for the pinned worker's startup datagram before
starting the public clock. After the collector grants work, the owner encodes
the fixed public prompt `hello` and publishes its 1,052-byte request with the
same mailbox operation as the cover owner. Each supervisor uses the same
retirement routine to kill and reap its own worker on the collector's command.
The genuine client's answer still comes from the signed service's response to
`Привет!`. The shadow record has no path to that client's output or readiness
latch. The cover owner uses its private record for both.

The native worker check follows the startup byte back through the branch
requiring a successful Linux `mlockall(MCL_CURRENT)`, including the linked
syscall wrapper and its error return. It also checks that when the reply
send and disposal of its result return normally, the wrapper loops on
`park`. This gives the two workers the same startup prerequisite and
ordinary post-reply retention behavior. The check does not give a time
for entering the wait or for kernel reclamation after a kill.
[Worker binary check](check_mailbox_worker.py) · [Genuine shadow owner](mailbox_shadow.py)

With a zero `RLIMIT_MEMLOCK` in a separate local launch, the pinned worker
exited with status 1 after an EPERM return and its startup socket had no
datagram. This control ran on the same machine during the genuine timing
run. The timing observations therefore include other host activity.

Replay the preceding comparison command with
`--real-peer dispatcher-mailbox-real-shadow-fixture --require-shadow`
in place of its original `--real-peer` argument. Both supervisors observed a
record and later reaped their worker with SIGKILL status. From the relay's
grant-write sample to the owner's record sample took 149.729 s in the genuine
shadow and 150.773 s in the cover. From the retirement-write sample to the
supervisor's observation of exit took 91.498 ms and 94.123 ms, respectively.
These intervals include scheduling and observation delay. The cover also waits
for the local authenticated request cue before it encodes private input. The
genuine shadow acts directly on the relay grant. The two captures establish
the shared worker lifecycle on these histories. They supply no probability
bound on its timing or on other histories.
[Genuine worker samples](dispatcher-mailbox-real-shadow-fixture/shadow.json) ·
[Cover owner samples](dispatcher-mailbox-joined-take-fixture/owner.json)

### When the local request guard matters

In the owner model, removing only the local request guard preserves every
owner-state prefix exactly when the trace has no encoder event during this
interval: the first host decision granted work, the trusted client has yet to
report request completion, the owner has made no attempt, and the cutoff
bit is still unset. The theorem permits a grant to arrive first if the local
cue arrives before an encoder event. Conversely, a grant followed by a
successful exact-width encoder event and a receive, with no local cue,
gives one evaluation in the relaxed owner and zero in the current owner.
This compares the two state machines on common event sequences. A physical
comparison must also account for when each implementation starts the encoder.
[Verified guard criterion and witness](mailbox_owner.rs)

The genuine shadow now monitors the reserved worker's pidfd while waiting
for the grant and for a response. An exited worker with an empty response
queue ends the record wait. A previously queued complete record remains
available even when exit is already observable. This removes the former
215-second socket timeout on a missed reply. It assumes a dedicated mailbox
with one worker writer and one owner reader. It places no bound on when the
supervisor runs or the kernel reports exit. In local controls with the pinned
worker, retirement completed with no record while the grant was pending,
following refusal, and after an accepted publication interrupted before
reply. The signed positive fixture predates this wait change.
[Genuine owner](mailbox_shadow.py) · [Exit and queued-record checks](check_trusted_mailbox_epoch.py)

### Retirement during private prompt preparation

The cover owner watches the reserved worker's pidfd alongside the encoder
and client. Worker exit in the same readiness batch as encoder completion
takes priority over publication. Queued replies to earlier publications
can still register until cutoff. The genuine shadow also monitors worker
and encoder exit together and cancels a pending encoder on worker exit.
Physical exit can still race a publication before the owner observes it.

Verus proves two cases for every subsequent owner-event sequence. If the
owner observes exit before any successful publication, its slot stays empty
and it cannot release, even on a positive receipt ticket. If it has already
published, suppressing future encoder events preserves the entire original
owner state at every subsequent modeled stop. Independently, after actual
worker exit, arbitrary mailbox events preserve its evaluated inputs and
entry count. These are ordering properties with no scheduler latency bound.
[Owner proofs](mailbox_owner.rs) · [Worker proof](mailbox_admission.rs)

The linked genuine client also checks prompt preparation before entering
the checkpoint request routine. Its preparation calls the bounded reader
on a duplicate of stdin. While that read is pending, the routine cannot
issue the application request. The mailbox cover client prepares its
transport request from the fixed string `hello`; its private encoder
starts only after the local request cue and host grant. Thus a host or
environment holding the genuine input pipe open has an observable ordering
difference if it can inspect the request prefix at that stop. If cover
sends with probability p by that stop, the request-presence test has gap p
against a genuine run whose private read stays pending. This conclusion
applies to that input schedule. One execution supplies no deployment value
for p. Correcting this requires binding the cover send to the addressed
private preparation outcome after authentication, while retaining the later
grant for inference. The inherited V2 prompt-completion release already
distinguishes acceptance at that cut.
[Genuine native check](check_trusted_mailbox_epoch.py) · [Client staging](stage.py)

A non-debug Nitro run held the cover owner's private input pipe open and
empty through dispatch. The relay forwarded the request 1.115 s after
clock start and observed its matching receipt. Worker and encoder exit
were both observed about 27.695 s before cutoff. At cutoff the local
receipt ticket was 1, readiness was 0, and the client emitted `00` with
no addressed delivery. Replay with `--require-stalled-encoder --fixture
dispatcher-mailbox-encoder-retired-fixture` and the pinned offer verifier.
Attestation authenticates the service offer. Timestamps and process exit
samples are local observer evidence.
[Owner samples](dispatcher-mailbox-encoder-retired-fixture/owner.json) ·
[Relay samples](dispatcher-mailbox-encoder-retired-fixture/transport.json)

### Cover request gated by private prompt preparation

Add `--prepared-mailbox` to the mailbox-admission staging flags to build the
gated client. Its SHA-256 is
`392425ca68c75cb01065161bc04a4dad741b24d83abfd40d9dad4ce32402f68c`.
The trusted owner's CLI selects this protocol from the client digest.
After authentication, the client writes `P` to its fresh local owner socket
and waits for one byte. The owner reads the real prompt with the pinned
encoder. It returns 1 only for a successful exact-width V3 request envelope
and saves that envelope for this invocation. A rejecting return sends 0.
An input read still pending supplies neither decision. The client checks
the decision before encoding `hello`, then checks preparation and the
existing release wait before starting the network request. For a rejected
prompt the checkpoint routine is never entered.

Only the public cover envelope goes over the service connection. The owner
publishes the saved private envelope to the worker on the later local
request cue and public host grant, subject to the cutoff and worker-exit
checks. The early local reply uses the inherited prompt-preparation
outcome. The public checkpoint still discloses one readiness bit.
The native checker follows the authentication edge, local query, exact
one-byte decision, fixed request encoder, checkpoint entry and local
admission cue. The owner theorem proves for every finite modeled prefix
that a sent request requires an accepted preparation and every worker
evaluation consumes that same accepted envelope under a positive grant.
Encoder timing, callback and network failures, and the full joint
observation law still require comparison between deployments.
[Client staging](stage.py) · [Trusted owner](trusted_mailbox_epoch.py) ·
[Prepared-owner theorem](mailbox_owner.rs)

Two non-debug Nitro epochs held the private input pipe open and empty for
three seconds after the authenticated query. With `Привет!`, the collector
forwarded the cover request 49.168 ms after the owner's acceptance sample,
and the addressed recipient received `Прив`. With the single invalid UTF-8
byte 0xff, the collector recorded the four handshake frames followed by
clean EOF. There was no request, grant, checkpoint notification or answer.
Both launches restored the huge-page pool. Replay authenticates the signed
service offers at the recorded launch times; owner and collector times are
local observations. These single runs do not establish timing distributions.

```sh
cd proof/v3-oblivious-inference
for outcome in accepted rejected; do
  python3 -B check_trusted_mailbox_epoch.py "$prepared_client" \
    --fixture "dispatcher-mailbox-prepared-${outcome}-fixture" --verifier "$offer_verifier"
done
```

[Accepted epoch](dispatcher-mailbox-prepared-accepted-fixture/owner.json) ·
[Rejected public prefix](dispatcher-mailbox-prepared-rejected-fixture/transport.json)

### Equality of the private preparation decision and worker input

For an ordinary completed read of the same bytes, the prepared-mailbox
owner's four-byte tag test gives exactly the genuine client's preparation
decision. This holds for all byte strings reaching preparation, including
invalid UTF-8 and the 65th byte that fills the overflow buffer. A refused
input leaves the encoder's whole 1,052-byte output zero. On acceptance,
independent preparations agree on the tag, token count, every token and
all unused bytes. Under the existing dedicated-endpoint assumption, any
worker evaluation at any finite owner prefix consumes exactly the genuine
client's request plaintext for that input. Earlier stops may have no
evaluation. The cover service continues to receive the public cover prompt.

The proof uses the verified V3 preparation and wire-encoding contracts
and the library UTF-8 boundary. The native checker checks the genuine
client's reader-return and success branches and the pinned encoder's
`encode-input` dispatch, 65-byte reader setup, buffer initialization,
calls, branch targets and fixed-width writer. The two programs use
different standard-library I/O helpers. Agreement on completed input
leaves open whether reads complete, fail, or deliver the same bytes at
the same stopped observation, and how much host-visible time they take.

The producer verification script includes this proof with the staged
inference export. To exercise both pinned executable checks, supply
`--genuine-client "$genuine_client" --encoder "$private_encoder"` to the
prepared-client replay above. Fresh verification passed 442 inference
obligations and 49 in the preparation proof and its dependencies. Changing
the last encoded byte to 1 on the successful path failed the byte contract.
[Preparation proof](prepared_input.rs) · [Verification entry point](verify_producer.sh)

### Private input consumption across short reads

The prepared owner now launches `mailbox-encode` beside the enrolled cover
client. Build both bins from the `--prepared-mailbox` stage by passing
`--bin nitro-client --bin mailbox-encode` to its client build. The helper
SHA-256 is `ab9decec6ea73ee59df438390dd33d21a188fe3a000de2165ea0749dc943e436`.
Its generated source uses the genuine client's unbuffered descriptor,
bounded reader and prompt preparation before cover-specific substitutions.
The original private tool still decodes the addressed answer. Its old
`encode-input` operation consumed 1,024 bytes from a prefilled pipe in a
local control even though preparation saw only 65.

With the new helper, independent short-read sizes and interruptions on the
same ordered stream give identical bytes whenever both bounded reads
complete normally. Each prefix contains at most the first 65 bytes, with
the last slot detecting overflow. The proof allows reads to remain pending
and distinguishes a read failure from ordinary completion. A verdict
implied by completed bytes still takes time to prepare and communicate.

In separate non-debug Nitro epochs, the genuine client and the updated
cover owner each consumed 65 bytes of the same 1,024-byte test pattern,
leaving its exact 959-byte suffix available on the input descriptor. In
both runs the relay observed the four handshake frames and EOF, with no
application request or checkpoint notification. The genuine comparison
exercised the client directly and the cover used its reserved worker.
Pipe contents and process observations are local evidence. Attestation
authenticates the service offers. These captures provide no probability
for timing or resource effects.

```sh
cd proof/v3-oblivious-inference
python3 -B check_prompt_reader.py "$prepared_client_dir/mailbox-encode" \
  --pair dispatcher-mailbox-overflow-reject-fixture dispatcher-mailbox-overflow-genuine-fixture "$offer_verifier"
```

[Stream-prefix and independent-read proofs](prepared_input.rs) ·
[Genuine input observations](dispatcher-mailbox-overflow-genuine-fixture/owner.json) ·
[Cover input observations](dispatcher-mailbox-overflow-reject-fixture/owner.json)

### Prompt reports at an observer-selected stop

Fix the input and host strategy. For each distinct public history through
the stop (including any observable timing), group executions by whether
the observer has seen no prompt report, rejection, or acceptance. This
compares the history with and without that report. It applies when the
profile exposes that observation. A terminal private read may still have
no visible report.

For finite rational execution laws, use one common denominator for the
two arms. In each history let the three signed counts be genuine mass
minus cover mass in those units. Let P be the sum of positive counts
and N the magnitude of the sum of negative counts. Revealing the report
increases total variation by exactly the sum of min(P,N) across histories
divided by the denominator. A test that selects the positive cells attains
the refined score. If both arms assign an invalid input's history equal
mass and report truthfully, the contribution simplifies to the absolute
difference in their no-report masses. This accounts for late reports and
read errors without comparing individual syscall timings. Correlations
with earlier observations matter even when overall rejection rates agree.

The arithmetic theorem takes these joint masses as inputs. The read theorem
justifies excluding acceptance for invalid input under the modeled reporting
rule. Applying the result to deployment requires the observer's reporting
semantics and the joint laws for each allowed host strategy.
[Stopped-report theorems](prepared_input.rs)

### Relay observation with overflow input ready before startup

The prepared client's one-byte prompt reply travels on an AF_UNIX socket
pair between the trusted owner and its client. The fixture relay has the
network connections and the public command descriptors. On this rejection
path it observes the fourth handshake frame and then EOF. Its capture
contains no prompt-decision timestamp. The owner's timestamp samples the
clock after its local send returns. An observer with access to the owner's
machine has a different view.

Two non-debug Nitro runs preloaded identical pipes before starting either
client. Each writer placed four repetitions of bytes 0 through 255 in the
pipe and closed it. Both clients rejected after consuming 65 bytes, left
the same 959-byte suffix, and produced no request, notification, or answer.
From the final handshake forward return to observed EOF, the relay measured
1,000,663,440 ns for cover and 1,000,715,866 ns for genuine. The cover
owner sampled rejection 998,780,446 ns before the relay sampled EOF. In
the staged client the release wait precedes propagation of a preparation
error. These local clock samples quantify that interval for this run only.
Earlier handshake times also differed, so the EOF comparison alone cannot
establish a bound on complete stopped histories.

Replay both signed offers and the input checks with
`check_prompt_reader.py READER --preloaded-pair dispatcher-mailbox-preloaded-cover-fixture dispatcher-mailbox-preloaded-genuine-fixture VERIFIER`.
[Cover owner](dispatcher-mailbox-preloaded-cover-fixture/owner.json) ·
[Cover relay](dispatcher-mailbox-preloaded-cover-fixture/transport.json) ·
[Genuine relay](dispatcher-mailbox-preloaded-genuine-fixture/transport.json)

### Client deadline on prompt rejection

In both pinned clients the normal prompt-error branch follows a successful
absolute wait. The native checks bind the monotonic clock call, increment
of the seconds field with the nanoseconds preserved, and absolute sleep
with the saved target. An interrupted sleep retries that same target. The
control-flow check follows the successful arm and wait to the branch that
inspects the saved preparation result. Thus, on this path, propagating
the rejection cannot cause EOF before the client's clock sample plus one
second under the Linux clock contract. Clock errors, process termination,
and independent transport closure can take other paths.

Two further non-debug Nitro runs used preloaded overflow pipes and traced
only the client's clock sleep with strace. Each trace records one successful
sleep. The relay saw EOF 642,844 ns after the cover target and 1,019,486 ns
after the genuine target. The cover owner recorded its private rejection
998,055,113 ns before its target. The observed residual includes wakeup,
client cleanup and relay observation, and tracing can affect it. Targets
depend on the time each client finishes authentication. A common duration
alone establishes neither matched targets nor matched residuals.

Replay with `check_prompt_reader.py READER --traced-wait-pair dispatcher-mailbox-wait-cover-fixture dispatcher-mailbox-wait-genuine-fixture VERIFIER`.
Attestation verifies the offers. Syscall and relay timestamps are local
measurements on the common host clock.
[Cover sleep](dispatcher-mailbox-wait-cover-fixture/wait.trace) ·
[Genuine sleep](dispatcher-mailbox-wait-genuine-fixture/wait.trace) ·
[Native checks](check_trusted_mailbox_epoch.py)

### Overflow rejection with both workers reserved before authentication

The earlier traced rejection pair started the genuine client directly.
The cover owner waited for its Qwen worker to report ready first. For
the paired reservation capture, the genuine side uses its existing
mailbox shadow and waits for the same worker startup reply before client
launch. Both sides preload the same overflow pipe, use the same relay
collector and service policy, and retain the worker until public retirement.
Replay checks four handshake frames, no request or positive grant, 959
unread bytes on each side, and observed worker exits after retirement.

| Relay interval | Cover | Genuine |
| --- | ---: | ---: |
| Challenge forwarded to offer forwarded | 52.970246 ms | 52.970083 ms |
| First handshake flight forwarded to second forwarded | 41.134313 ms | 1.264767 ms |
| Second flight forwarded to EOF | 1,000.697166 ms | 1,000.662642 ms |

For comparison, the earlier traced pair recorded challenge-to-offer
intervals of 54.557 and 1,559.445 ms. The new pair ran genuine first
and did not trace the client. These comparisons do not isolate the
effect of startup. The later handshake interval also illustrates why
matching one pair of offer times cannot establish a joint timing law.

To capture either arm against a running development relay, invoke
`capture_reserved_rejection.py PORT FOLDER CLIENT POLICY WORKER WEIGHTS ENCODER`.
The client digest selects the arm. For archived evidence run
`check_prompt_reader.py READER --reserved-pair dispatcher-mailbox-reserved-reject-cover-fixture dispatcher-mailbox-reserved-reject-genuine-fixture VERIFIER`.
[Cover relay](dispatcher-mailbox-reserved-reject-cover-fixture/transport.json) ·
[Genuine relay](dispatcher-mailbox-reserved-reject-genuine-fixture/transport.json) ·
[Genuine supervisor](dispatcher-mailbox-reserved-reject-genuine-fixture/shadow.json)

### One client executable through authentication

The shared dispatcher profile uses the same Linux client binary and network
handshake in both experiments. Both roles arm the same monotonic release clock
on the successful authentication path. Only then does the client look up
`V3_TRUSTED_CLIENT_ROLE` in its trusted process environment. The owner sets
`cover` for a prepared mailbox epoch. The genuine launcher sets `genuine`.
An absent or unrecognized value fails before application request processing.
The covered path retains its private preparation socket and sends its fixed
cover request. The genuine path retains its private prompt and addressed decoder.

The pinned ELF checker resolves the role key and its lookup target, checks the
role comparisons, and follows native branches from successful authentication
and release-clock setup to the role lookup and request calls. The shared code
removes a difference in the implementation of the handshake itself. The two
executions can still receive different random values, service responses, I/O
returns and scheduling, and can have different initial process and resource
state. The role setting belongs on the trusted client machine.

Stage into two fresh paths with
`stage_shared_client.py SHARED_SOURCE GENUINE_SCRATCH` and use the static Linux
client build for `nitro-client` and `mailbox-encode` in the shared source.
The client SHA-256 is
`b45c78bf797ab9210364fc6b80ffe594764fc0780af4a500f4cd3226ecd0116d`.
The helper retains the prepared input reader digest.

The paired preloaded rejection runs used the same ELF and the same worker-ready
rule. Both signed offers verified, both clients rejected before a request, and
both reservations lasted until retirement. Replay with
`check_shared_client.py CLIENT --pair dispatcher-shared-reject-cover-fixture dispatcher-shared-reject-genuine-fixture VERIFIER`.
[Native role gate](check_shared_client.py) ·
[Cover owner](dispatcher-shared-reject-cover-fixture/owner.json) ·
[Genuine owner](dispatcher-shared-reject-genuine-fixture/owner.json)

The shared ELF passes the captured seconds and nanoseconds to each role.
The compiler emits three sleep call sites per role. The checker verifies
the clock targets, the success branches, and that every modeled native
path to the saved verdict check or checkpoint entry has crossed one of
those success branches. A syscall error can terminate the client earlier.
For the successful waits this preserves the one-second rejection floor
relative to the client's own clock sample. A clean static build reproduced
both client and private reader digests, and all nine client unit tests passed.

Two accepted non-debug epochs took the shared binary through their complete
role-specific paths. On private input `Привет!` both recipients received
`Прив` and both public dispatchers emitted `01`. The cover fixture held its
input pipe for three seconds after the private preparation query. The genuine
fixture supplied its input at launch. Replay checks the signed offers, frame
order, accepted public grants, record registration, receipt, scheduled
retirement, observed worker exit and addressed results. This pair exercises
functionality with different input schedules. It does not estimate a timing
law for matched schedules. Replay with
`check_shared_client.py CLIENT --accepted-pair dispatcher-shared-accepted-cover-fixture dispatcher-shared-accepted-genuine-fixture VERIFIER`.
[Cover outcome](dispatcher-shared-accepted-cover-fixture/owner.json) ·
[Genuine outcome](dispatcher-shared-accepted-genuine-fixture/summary.json)

### Shared cover admission after private preparation

On ordinary returns in the pinned shared client, the cover role can enter
its request checkpoint only after writing `P` on its local owner descriptor,
reading exactly one byte, and finding its value equal to 1. The native checker
also locates the five-byte public string `hello` and its request encoder
after that decision. To check the compiled error paths, it removes the
positive comparison outcome and explores the remaining control flow. It
tracks the non-null error pointer across ABI-preserving calls and checks
the boxed refusal's return. The checkpoint is unreachable on this graph.
This includes a zero or other non-1 response and ordinary I/O failures.
A read still awaiting its byte has not crossed the decision.

In the checkpoint worker, the local admission cue `A` requires the TCP
request frame writer to have returned success. With the enrolled 1,052-byte
request limit, the native cursor proof covers the four-byte length header
and all 1,081 encrypted body bytes, including short writes and interruptions.
This orders the local cue against completed client writes. A relay read,
the host grant, and the actual worker wake each have separate timing.
Run the shared client checker with `--z3 PATH_TO_Z3` to include both cursor
proofs. [Preparation and admission checks](check_shared_preparation.py) ·
[Shared client checker](check_shared_client.py)

### Shared response receipt at the cutoff

Both roles in the shared client call the same native response reader.
For the enrolled 16-byte response capacity, the checked cursor consumes
50 wire bytes. On the successful opening path the client hashes the 46
bytes after the length header and writes a framed SHA-256 receipt. The
writer must report completion of the four-byte header and the 32-byte
digest before the reader constructs the delivered result. The cursor
checks cover short returns, interruption, zero progress and failure,
assuming ordinary bounded TCP read/write counts.

Each role checks the delivered result in its response adapter. A worker
can register its response only if its monotonic clock sample is strictly
before its deadline. The genuine role also checks completion status,
16-byte width, and record eligibility. Z3 verifies the native record
predicate for all four input words, including the padded error case.
The cover worker records successful cover transport. After the cutoff
wait, its client takes the local slot and sends the owner a one-byte
receipt ticket. It can pass the owner's returned bit to the dispatcher
only when the bit is at most that ticket. The genuine role derives its
bit from the occupied qualifying slot.

These checks establish local prerequisites on ordinary executions of
the pinned ELF. The strict comparison applies to the worker clock sample.
The kernel, relay, and peer may observe different completion times, and
the dispatcher can still miss publication. Run `check_shared_client.py
CLIENT --z3 Z3` for the response and receipt cursors and the record predicate.
[Native receipt and cutoff checks](check_shared_receipt.py)

### Shared dispatcher timer and send

In the pinned shared client, both checkpoint routines guard the addition
of 100,000,000 ns to the cutoff, arm the later timer and the cutoff timer,
and require both arms to succeed before entering the thread scope. Both
use absolute monotonic one-shot timers. The dispatch callback requests
an eight-byte expiration count and requires a successful read of one
expiration before attempting to acquire the latch.

The checker compares all 166 native instruction sites across the two
callback wrappers, dispatch bodies and wait helpers, accounting for local
code addresses and two copies of the same error string. Each dispatch
invocation can attempt at most one nonblocking one-byte send from the
occupied latch. The callback comparison concerns program instructions.
Clock and lock outcomes, host-visible addresses, kernel scheduling, socket
acceptance and the time the relay sees the byte remain in the host view
where observable. Run `check_shared_client.py CLIENT` for these checks.
[Native timer and dispatch checks](check_shared_dispatch.py)

### Mailbox retirement during relay shutdown

The transport collector starts a retirement thread before reading application
frames. On public EOF it passes the observed monotonic timestamp to that
thread, before closing the frame log or shutting down the relay socket. The
thread waits until EOF + 100 ms and attempts one retirement command write.
Both mailbox roles use this collector. A capture that stops before public
EOF leaves this timer unarmed.

The relay retirement control feeds four handshake frames through the capture
entry point, then holds socket shutdown open until the command is readable.
It also forces shutdown to fail immediately after EOF. Both runs check the
command byte and the lower endpoint on its issue time. A third run supplies
a partial next header and verifies that the EOF timer stays unarmed. These
are transport controls. OS scheduling, command acceptance, and worker exit
still contribute to the joint observation law.
[Collector](capture_mailbox_transport.py) · [Regression controls](check_trusted_mailbox_epoch.py)

### Public return of the mailbox retirement write

The mailbox collector now records the result of its one-byte retirement
pipe write in the public transport history. The simulator's cleanup
trigger is a projection of that same entry. An accepted byte contributes
one trigger with the collector's observation timestamp. A pending write,
a zero-byte return, and an errno contribute none. The public history
retains failures. This projection is available inside the collector as
soon as the entry is published. The fixture file is saved at teardown.

A pipe control lets the supervisor consume the byte while holding the
collector ahead of return publication. The simulator still sees no
trigger at that prefix. A closed-reader control checks the public EPIPE
outcome. Neither the receiver wake nor worker exit supplies the timestamp.

Two fresh non-debug Nitro rejection epochs used the shared client and a
reserved Qwen worker. The collector observed acceptance 157,508 ns after
the public target in cover and 188,502 ns after it in genuine. The
supervisor observed worker exit 85,121,547 ns and 85,878,196 ns later,
respectively. These are individual observations on a preloaded overflow
input. They supply no uniform timing or success-probability bound.

Run `check_shared_client.py CLIENT --pair dispatcher-retirement-return-cover-fixture dispatcher-retirement-return-genuine-fixture VERIFIER --require-retirement-return`.
The flag requires a successful return in both independent collector logs.
[Cover transport](dispatcher-retirement-return-cover-fixture/transport.json) ·
[Genuine transport](dispatcher-retirement-return-genuine-fixture/transport.json)

### Supervisor confirmation after the public retirement return

At the public EOF retirement opportunity the enrolled collector writes a
request byte (03), records its successful write return in the host view,
and then writes a fixed confirmation (02) on the same dedicated pipe.
Both supervisors wait for the confirmation before signaling the worker on
normal retirement. This prevents an early reader of the request byte from
terminating the worker while the simulator still has a pending command.
The simulator takes its trigger from the first write's public return.
Confirmation issue, return and failure are additional transport outcomes.
Loss of the channel invokes forced cleanup and can still terminate the
worker before a successful return is observed. Legacy single-byte senders
retain their previous protocol.

Verus proves that at every finite prefix in the ordered, single-writer
pipe model, the first transition to normal authorization has a preceding
prefix containing the public return. Removing the sender's return guard
fails verification. A Linux control holds return publication after the
supervisor reads 03 and checks that the worker is still alive. A second
control closes the channel after 03 and checks the forced-cleanup path.
The theorem concerns authorization order. Calibrating host-visible
write outcomes, scheduling, worker exit and control loss still requires
deployment evidence. [Prefix proof](mailbox_retirement.rs)

Two non-debug Nitro rejection runs exercised the shared client with the
revised collector. Replay with `check_shared_client.py CLIENT --pair dispatcher-confirm-retirement-cover-fixture dispatcher-confirm-retirement-genuine-fixture VERIFIER --require-confirmed-retirement`.
The checker requires both collector write returns and compares confirmation
issue against each supervisor's normal signal path. [Cover collector](dispatcher-confirm-retirement-cover-fixture/transport.json) · [Genuine supervisor](dispatcher-confirm-retirement-genuine-fixture/shadow.json)

The shared cover client and the genuine fixture's shadow supervisor require
the contiguous byte sequence `03 02` for normal retirement. A lone `02`
or an intervening unrelated byte leaves the worker reserved while the pipe
remains open. Legacy single-byte callers use the compatibility mode. For
every finite byte sequence, Verus proves that the strict parser authorizes
exactly when that sequence contains the adjacent pair. With the enrolled
collector as sole writer, the earlier public-return ordering then applies.
A writer controlling both bytes could produce the pair independently, so
the byte rule itself establishes no writer identity. A Linux control sends
out-of-order bytes, waits until the supervisor has processed them, checks the
worker is alive, and then completes retirement with the valid pair.

### Confirmed retirement after an accepted Qwen request

Two fresh non-debug Nitro epochs took the shared ELF through the accepted
request, matched response receipt, positive dispatch, addressed answer and
confirmed retirement. For `Привет!` both recipients received `Прив`.
The cover fixture held its prompt for three seconds after preparation began.
The genuine fixture supplied its input at launch. The supervisor observed
worker exit 88.655 ms after public retirement acceptance in cover and
75.529 ms after acceptance in genuine. These runs exercise the protocol
with different input schedules. They do not supply a worst-case delay.

A separate Linux affinity sample in the genuine epoch found 62 eligible
logical CPUs for each of the Qwen worker and the Nitro relay, with all 62
in common. The sample used live pidfds, the worker executable digest and
the relay's enrolled enclave CID. Both reads occurred after request forwarding
and before response forwarding. CPU affinity does not report which CPU ran
a process at each instant. The disjoint-affinity premise of the earlier
standby profile does not hold in this sample.
[Affinity sample](dispatcher-confirm-answer-genuine-fixture/affinity.json)

Replay with `check_shared_client.py CLIENT --accepted-pair dispatcher-confirm-answer-cover-fixture dispatcher-confirm-answer-genuine-fixture VERIFIER --require-confirmed-retirement`.
[Cover retirement](dispatcher-confirm-answer-cover-fixture/transport.json) ·
[Genuine retirement](dispatcher-confirm-answer-genuine-fixture/transport.json)

### Mailbox worker and relay on separate physical cores

The mailbox launcher can reserve one worker CPU and exclude its entire SMT
sibling set from the Nitro relay and transport collector. It applies the
masks before executing those programs. The worker samples its placement
through the supervisor just after the ready message. The launcher checks
the listening relay for the enrolled enclave CID before starting the
capture, and the collector samples its affinity before accepting traffic.
Both shared-client roles use the same topology selector and worker launch
path. Other trusted client helpers inherit the capture mask.

After assigning enclave CPUs, run both wrappers from the same launcher CPU
set. Start `mailbox_placement.py relay -- RELAY ADDRESS CID`, retain its PID,
and wait for the listener. Start `mailbox_placement.py capture RELAY_PID CID
OUT/relay-placement.json -- CAPTURE_COMMAND ...`. The capture command is the
usual mailbox fixture. For an accepted epoch, run `mailbox_placement.py sample
OUT RELAY_PID WORKER_PID` during the request to check the executable hashes
and sample affinity and locked memory through live process handles.

Verus models task creation, successful affinity changes, exit and arbitrary
scheduler selections at any finite prefix. Starting from the enrolled masks,
a worker descendant and a relay or collector descendant cannot be scheduled
on the same physical core while the topology is fixed, the kernel honors
the masks, and no reassignment crosses the reserved core boundary. Removing
the charge for a crossing change fails verification. The theorem covers
these tasks' CPU eligibility. It imposes no bound on LLC or memory contention,
other processes, interrupts, kernel work or elapsed time. The Linux evidence
samples placement at particular points in the epoch.
[Placement theorem](mailbox_placement.rs) · [Launcher and replay](mailbox_placement.py)

Two signed overflow rejection epochs placed the worker on CPU 0 and excluded
CPUs 0 and 32 from the 60-CPU relay mask before authentication. Replay with
`check_shared_client.py CLIENT --pair dispatcher-placed-reject-cover-fixture dispatcher-placed-reject-genuine-fixture VERIFIER --require-confirmed-retirement --require-core-placement`.
[Cover relay](dispatcher-placed-reject-cover-fixture/relay-placement.json) ·
[Genuine worker](dispatcher-placed-reject-genuine-fixture/shadow.json)

### Accepted request with matched input availability and separate cores

The accepted fixture uses `capture_mailbox_real.py PORT FOLDER CLIENT POLICY
--shadow-assets WORKER WEIGHTS ENCODER --preloaded-role ROLE` for each role.
Before starting the reservation or authenticating, it writes the complete
UTF-8 prompt `Привет!` and closes the input pipe. Both shared clients returned
`Прив`, produced matching response receipts, and completed confirmed
retirement. This gives the two roles the same input availability rule.

Independent samples between request and response forwarding found the worker
restricted to CPU 0 and every sampled relay thread restricted to the same 60
eligible CPUs in each run. Linux reported 1,254,785,024 locked worker bytes
in cover and 1,254,780,928 in genuine. Both totals cover the pinned weights
and workspace sizes. Aggregate locked size cannot identify individual pages
or establish memory isolation. A host topology scan found one last-level
cache domain and one NUMA node across all 62 online CPUs. The topology
selector could find no disjoint cache/NUMA placement on this host.
[Cover sample](dispatcher-placed-answer-cover-fixture/active-placement.json) ·
[Genuine sample](dispatcher-placed-answer-genuine-fixture/active-placement.json) ·
[Host topology](dispatcher-placed-answer-genuine-fixture/host-domains.json)

Replay with `check_shared_client.py CLIENT --accepted-pair dispatcher-placed-answer-cover-fixture dispatcher-placed-answer-genuine-fixture VERIFIER --require-core-placement --require-preloaded-answer --require-confirmed-retirement`.
The signed offers bind the enclave service. The CPU, time and memory samples
are separate Linux observations. The two samples occurred at different points
in their request intervals and do not determine a deployment law.

### Public grant while the issuer is descheduled

The shared-client profile retains the public host grant. At an identical
public history, coupling the host's random tape gives the same choice to
grant, delay, or stop. The simulator reads the collector's existing event
sequence. Replaying a prefix takes one snapshot, including when the write
callback is still running. No independent draw for host authorization
enters the bound. The trusted owner still publishes a whole request in one
private datagram after its authorization prerequisites.

A pipe control lets the peer read the actual grant byte and holds the
issuing callback open. At that stop the simulator sees only the command.
After the callback returns, it sees acceptance, and the earlier snapshot
still ends at the command. Kernel delivery can precede this public return.
Visible effects of that delivery, worker wakeup and mailbox contention still
enter the comparison at the time they occur. Run `check_public_grant.py`
to exercise this interval, delayed commands, stops and failed writes.
[Public event projection](public_grant.py) · [Adaptive policy proof](dispatcher_stream.rs)

### Fixed main-stack reservation before mailbox admission

Twelve fresh starts of the original worker with identical arguments and
environment on CPU 0 yielded ten 144 KiB locked main stacks and two
140 KiB stacks. The other mapping groups had identical locked sizes. On
one genuine evaluation the main stack grew from 144 to 152 KiB after
admission. These measurements reproduce a source of one-page variation.
The earlier separated-core runs recorded only total locked bytes.
[Original worker measurements](mailbox-stack-baseline.json)

The optional worker overlay sets both Linux main-stack limits to 512 KiB,
touches down to the bottom page, rereads the mapping, and requires
a successful memory lock before sending its ready byte. The size is an
engineering choice above the observed use. A smaller inherited limit
causes startup refusal. The native ELF checker follows the limit writes,
the touch and mapping checks, the readiness send, and the exact-width
receive before evaluation. It compares 4,011 inference instruction sites
with the pinned service. Two clean staging directories produced worker
SHA-256 `857b65bf22eb8ab36ec2651ab68bde03272fca018ebdf86cef823e6d096cf730`.
[Worker overlay](worker_stack.rs) · [Native checker](check_worker_stack.py)

From readiness, Verus proves that the observed main-stack size at any
modeled stop is 512 KiB if the worker is alive. If both experiments have
already matched liveness, this observation adds zero distinguishing
advantage. This assumes accurate initial mapping information, Linux
enforcement of the growth limit, and no privileged cap increase or
explicit mapping replacement, shrinkage or unlock. A growth fault may
terminate the worker. Liveness, stack addresses, memory traffic and
timing remain observable under the original security game.
[Stopped-stack theorem](mailbox_placement.rs) · [Linux stack growth check](https://codebrowser.dev/linux/linux/mm/vma.c.html) · [Linux resource limits](https://man7.org/linux/man-pages/man2/getrlimit.2.html)

Build the worker using `stage.py DEST --integer-divider --borrowed-records
--timed-response --fixed-worker-stack` and the existing locked musl release
build for example `v3_mailbox_worker` with feature `v3-oblivious`.
Run `check_worker_stack.py WORKER SERVICE --weights WEIGHTS` to check
the native binary, measure twelve starts and exercise an insufficient
limit. Use `mailbox_placement.py sample --fixed-stack` in a live epoch
and `check_shared_client.py --require-fixed-worker-stack` to require this
profile on replay.

All twelve cold starts of the capped ELF reported a 512 KiB locked stack
and 1,255,153,664 total locked bytes. With an inherited 256 KiB limit the
worker exited with the reservation error and sent no readiness byte.

The capped worker ran in two accepted, non-debug Nitro epochs on the same
preloaded private prompt `Привет!`. Both returned `Прив`, produced readiness
1 and completed confirmed retirement. In the genuine experiment the local
worker evaluated the shadow request. In the cover experiment it evaluated
the private request. Both local workers had a 524,288-byte locked main
stack at readiness and during request processing. Both active samples
reported 1,255,153,664 total locked bytes.
[Genuine sample](dispatcher-fixed-stack-answer-genuine-fixture/active-placement.json) · [Cover sample](dispatcher-fixed-stack-answer-cover-fixture/active-placement.json)

The replay brackets the successful kernel grant write between the
collector's pre-write clock sample and the earlier of its observed return
and the supervisor's observed positive read. Relative to request forwarding,
this was 104.603–132.080 µs in the genuine epoch and 44.314–58.084 µs in
the cover epoch. The simulator saw the host's return in each run. These
intervals describe particular executions. A worst-case application bound
needs a joint law for timings, failures, host stops and shared-resource
effects across the permitted inputs.
[Genuine grant](dispatcher-fixed-stack-answer-genuine-fixture/relay-grant.json) · [Cover grant](dispatcher-fixed-stack-answer-cover-fixture/relay-grant.json)

### Confirmed retirement through the reserved worker's pidfd

Both mailbox supervisors use their existing worker pidfd for the normal
SIGKILL after retirement confirmation. Python's previous process-object
kill first polled the child and could return silently for an already
reaped process. The pidfd path issues the syscall once even in that case
and records ESRCH separately. The supervisor records the actual wait
status afterward. Real-process controls exercise both a reaped worker
(ESRCH) and an exited, unreaped worker (signal accepted, wait status zero).
Channel loss retains the existing emergency cleanup rule.
[Supervisor](trusted_mailbox_epoch.py) · [Controls](check_trusted_mailbox_epoch.py)

Verus checks the normal signal count at every finite prefix. A signal
requires prior public acceptance and local confirmation. For two runs with
the same pipe events and supervisor dispatch opportunities, the issue
counts agree even if one kernel return is pending or their outcomes differ.
The premise includes when the supervisor can run. Actual dispatch times,
error returns, process exit, and release of memory still require a joint
law. The supervisor's wait is a private diagnostic. Feeding that time to
the simulator would require a matching observation in the host interface.
[Retirement proof](mailbox_retirement.rs)

Two signed, preloaded overflow epochs exercised the shared client and
the capped Qwen reservation. Both stopped after the handshake with 959
unread bytes, no work grant and no checkpoint notification. External
syscall tracing saw exactly one successful pidfd SIGKILL in each run;
replay binds its issuer thread and target worker to the supervisor log.
Relative to the collector's observed acceptance of the retirement request,
the signal syscall was bracketed by supervisor clock samples at
0.200–0.388 ms in the genuine run and 1.456–1.849 ms in the cover run
(rounded outward). The supervisor observed exit at 89.879 and 92.704 ms,
respectively. These measurements include tracing overhead. Replay with
`check_shared_client.py --pair COVER GENUINE VERIFIER --require-pidfd-signal
--require-fixed-worker-stack` and the pinned client argument.
[Genuine syscall trace](dispatcher-pidfd-reject-genuine-fixture/signal.trace) · [Cover syscall trace](dispatcher-pidfd-reject-cover-fixture/signal.trace)

### Worker signal when the retirement channel closes early

The mailbox supervisor now uses the enrolled pidfd for its first SIGKILL
attempt on control-channel loss as well as on confirmed retirement. EOF
after a lone preparation byte still raises the missing-command error.
The supervisor records the emergency attempt, its return and the eventual
wait separately from a confirmed command. Two traced process controls
observed one successful syscall against a live child after preparation
and one ESRCH against an already reaped child after immediate EOF.
The latter retained its original exit status of zero.

The stopped-prefix proof now includes channel loss before confirmation.
The failed reader stays failed through every suffix, even if later bytes
would form a confirmation. The next supervisor dispatch in either terminal
reader state issues one targeted signal if none has been issued. Matching
pipe and dispatch histories therefore match the count of these first
attempts across pending and completed kernel returns. Other syscall errors
can trigger best-effort recovery; its effects, actual dispatch and exit
timing, and differences in when loss becomes visible remain in the
application bound. The emergency diagnostic stays with the trusted
supervisor. [Proof](mailbox_retirement.rs) · [Process controls](check_trusted_mailbox_epoch.py)

### Recovery after a failed worker signal

A pidfd signal error other than ESRCH triggers one best-effort
`Popen.kill()` call. The trusted supervisor now records the original errno,
entry into recovery, and the recovery return or error. If recovery fails,
its exception reaches the owner with the original signal error as its
cause. A successful recovery still propagates the original failure after
waiting for the worker. Exit time and status require a completed wait.

For every finite modeled prefix, the recovery-call count is exactly one
if a recovery opportunity followed an observed qualifying error and zero
otherwise. Two stopped runs have different counts exactly when this
condition differs. A successful signal, ESRCH and a pending syscall each
yield zero recovery calls until an eligible error exists. This concerns
the supervisor's call count. The process-object call can poll the worker,
skip the numeric-PID signal, or itself fail.

A syscall-injection control forced EPERM on the confirmed pidfd call with
a live child. The same supervisor thread issued one successful numeric-PID
SIGKILL and reaped the child. A separate double-failure control checked
that both errors reached the caller and that no exit observation was
recorded. These controls establish branch behavior; they supply no
deployment probability for an error or its timing.
[Supervisor controls](check_trusted_mailbox_epoch.py) · [Stopped recovery proof](mailbox_retirement.rs)

### Floating-point controls in the capped mailbox worker

The pinned split-deadline service sets MXCSR to `0x1f80` and the x87
control word to `0x037f`. Its compiled session can enter the model protocol
only after successful initialization and a second control readback.
The readback ignores the six sticky SIMD exception flags. The capped
mailbox worker uses the default floating-point environment established
at exec. Its decoded executable contains no MXCSR load or store and no
extended-state save or restore instruction. The four x87 control loads
are in the linked C floating-point formatter. The instructions in the
17 linked inference symbols use SSE for floating-point arithmetic,
comparison and conversion. The checker enumerates their mnemonics.
[Native checker](check_mailbox_float.py) · [Linux exec semantics](https://man7.org/linux/man-pages/man2/execve.2.html)

With MXCSR controls at `0x1f80`, all six SIMD arithmetic exceptions are
masked, rounding is nearest-even, and both flush-to-zero and
denormals-are-zero are off. Exhausting all 64 previous sticky-flag states
and all 64 sets of raised flags verifies that each arithmetic step retains
these controls and raises no unmasked SIMD floating-point exception.
This excludes that source of input-dependent interruption for the checked
instructions under x86 semantics, ordinary execution of the decoded image,
and OS preservation of the thread state. Sticky flags, operand-dependent
latency, external interrupts and memory effects remain outside this result.
[Intel architecture manual, MXCSR](https://cdrdv2-public.intel.com/843827/253665-sdm-vol-1-dec-24.pdf#page=252)

Run `check_mailbox_float.py WORKER SERVICE --exercise WEIGHTS ENCODER`
for the pinned local mailbox fixture. The diagnostic parent reads the
worker's control words via a 32-byte floating-point register header,
discards the exception status, and resumes the child. These diagnostic
stops perturb timing. The worker returned `Прив` for `Привет!` and had
MXCSR controls `0x1f80` and x87 control `0x037f` at readiness, after
admission and after the returned record. A separate launch from a
downward-rounding parent measured the same controls at readiness.

### Integer division operands in the capped mailbox worker

The capped worker's 17 linked inference symbols contain two hardware
integer divide sites, both in the full-table embedding scan. Following the
BF16 descriptor from the bounded decoder entry gives 155,582,464 elements
and an output width of 1,024. The 64-bit divide is unreachable at this
shape. At the 32-bit divide the high dividend word is zero, the low word
is the public element index, and the divisor is 1,024. The quotient fits
in 32 bits and the divisor is nonzero for every admitted token. Thus
neither a private divide operand nor a divide exception arises here.
The native checker resolves the worker's scan and memset callees and
replays the existing Z3 iteration proof against the worker's instructions.
Run `check_mailbox_division.py WORKER Z3`.
[Worker checker](check_mailbox_division.py) · [Iteration induction](embedding_iteration.smt2)

The 262 completed scans execute 40,762,605,568 such divisions. Given a
common initial divider state and a common state transition driven by each
operand tuple, Verus proves the same state and accumulated divide cost at
every equal count of completed divisions. Costs may depend on the entire
preceding divider history. If two stops differ by k completed divides,
a justified per-divide upper bound L on those k steps bounds the additional
modeled cost by kL. This result supplies neither a hardware value for L
nor a bound on partial instruction progress or on interference between
divisions. Equal wall-clock stops can reach different instruction counts.
[Stopped cost theorem](embedding_division.rs)

### Tokenization after a successful normalization

For any valid normalized UTF-8 sequence of length `n`, the deployed token
encoder succeeds when scratch and output each have at least `n` slots.
It emits at most `n` IDs. In [prompt_admission.rs](prompt_admission.rs),
`normalized_tokens_total` proves this by following both added-token and
plain-text paths. Each step consumes a nonempty prefix at a character
boundary, and BPE merges can only shorten a piece's initial byte-token
sequence. The argument includes empty input.

The theorem `encode_after_normalization` also proves that successful
normalization produces valid UTF-8 within the normalization byte capacity.
Consequently, at the common deployed capacity of 261, the full encoder
succeeds exactly when normalization succeeds. The [bounded admission proof](#admission-for-every-valid-bounded-prompt)
establishes the normalization premise for valid bounded templates. The table audit
in [prompt_capacity.py](prompt_capacity.py) supplies the numerical expansion
bound. The encoder result concerns ordinary returns and gives no bound on
the timing of preparation or worker progress.

### UTF-8 capacity through composition

`encode_after_decomposition` in [prompt_admission.rs](prompt_admission.rs)
connects the deployed decomposition result to the full encoder. If
decomposition returns valid scalars whose UTF-8 widths sum to at most the
common buffer capacity, composition, re-encoding and tokenization succeed.
The proof tracks the byte width of the accumulated sequence at every starter
replacement or append. Both algorithmic Hangul cases preserve the bound.
For a table lookup, the proof identifies the returned row and uses its
width inequality. The addressed-delivery checker executes a Verus-verified
predicate over all 940 rows of the linked composition table.

The bounded admission theorem below supplies the decomposition premises
for the 261-slot deployment.

### Admission for every valid bounded prompt

For every valid UTF-8 input of 0 through 64 bytes, including inputs that
contain tokenizer control strings, the compiled profile's preparation
model returns between 1 and 261 in-vocabulary IDs. The corresponding
`client_request` ordinary return carries a valid 1,052-byte wire request.
Longer strings take the length rejection branch. Both client preparation
paths use the same model on a completed private read.

The checker executes verified predicates over all 2,060 linked decomposition
rows, all 940 composition rows, the token ID tables, and the two fixed ASCII
template strings. The proof also handles algorithmic Hangul decomposition and
scalars absent from the decomposition table. Combining-mark insertion keeps
the sum of UTF-8 widths unchanged. Each scalar consumes at least one byte,
so the same budget bounds the scalar scratch at every insertion. The template
uses 69 bytes and the private input contributes at most three times its byte
length. The resulting 261-slot bound holds throughout preparation.

This establishes the admission decision at ordinary return. Read completion,
preparation latency, contention, and interruptions before publication can
still affect the stopped host view.
[Preparation theorem](prompt_admission.rs) · [Wire encoder](queue_publication.rs)

### Stopped prompt reports on bounded valid input

For valid UTF-8 streams of at most 64 bytes, an ordinary read completes
exactly on EOF. Receiving all 64 payload bytes while the pipe stays open
still leaves the read pending. Once the enrolled encoder returns normally,
its verdict on that completed stream is acceptance. A posted read error
or a reported helper failure gives rejection. Until a report is visible,
the observer sees neither verdict. The result allows different legal read
chunks, interrupts and stopping points in each arm.

In a fixed stopped public history of equal mass in both arms, let E be
the genuine minus cover joint mass of posted acceptances following EOF.
Let F be the corresponding difference for posted read or helper failures.
The exact contribution of the three-way report to distinguishing advantage
is the largest of |E|, |F| and |E+F|. The last term accounts for absence.
The proof counts arbitrary finite rational laws using a common denominator.
For unequal history masses the earlier general refinement formula applies.
A private owner decision enters these counts only if visible at the stop.

The pinned helper and actual collector were exercised with a 64-byte
Unicode prompt, an open input pipe, a write-only stdin that fails on
read, and an encoder launch failure. The two failures produced a negative
owner reply and no mailbox request even with a positive grant. These
controls demonstrate possible outcomes. Their deployment probabilities
and correlations with other observations remain open.
[Stopped read and report proof](prepared_input.rs) · [Collector controls](check_trusted_mailbox_epoch.py)

### Native private prompt preparation in both roles

The genuine shared client and the cover's private prompt helper enter
matching compiled `v3_prompt::prepare` implementations. The checker
follows linked inference functions from both call sites and compares all
2,999 decoded instructions in ten functions, including local branch
destinations, instruction widths, references to external symbols or
resolvers, and referenced constants. It checks the complete contents and
use sites of all ten tokenizer tables against the enrolled manifest.
This establishes agreement of those static operations and table offsets
when the two executions follow the same path on the same private input.
The cover also prepares its separate public transport request.

The linked table addresses expose a concrete difference. For the first
character of the fixed template, the decomposition lookup reads four bytes
of each searched key using four byte loads. With page-aligned image bases,
the genuine table starts at offset 61 modulo 64 and the helper table at
offset 1. Keys in rows 128, 64, 32, 16, 8 and 0 span two 64-byte regions
in the genuine image. All keys on that search fit within single regions
in the helper. These are address calculations. Cache misses, elapsed time
and the relay's ability to observe timing require separate evidence.

Run `check_shared_tokenizer.py CLIENT MAILBOX_ENCODE` on the pinned
shared build. Its scope ends at external library calls and resolver
selection. Actual placement, cache state, helper launch, scheduling and
progress through a stopped prefix remain deployment obligations.
[Native tokenizer comparison](check_shared_tokenizer.py)

### Page-aligned private tokenizer tables

The shared-client staging option `--aligned-tables` places each of the ten
tokenizer arrays in a 4,096-byte-aligned Rust object. The ELF checker verifies
the table bytes, nonoverlap and starting addresses in **both** executables.
The 2,999 instructions compared across the private tokenizers still match.
The template's first decomposition lookup now has zero key reads crossing a
64-byte boundary in either role. The previous genuine build had six.

For equal accesses identified by table and byte offset, the layout proof
gives equal offsets within a line and a page, equal low six virtual line
index bits, and the same line and page reuse across any pair of accesses.
It covers every byte of a multibyte access. It assumes page-aligned image
bases and compares accesses within the tokenizer tables. Physical cache
mapping, cache contents, instruction and stack accesses, external routines,
and progress at an observer's stop still affect the timing comparison.

Stage via `stage_shared_client.py SOURCE SCRATCH --aligned-tables` and
check the static Linux binaries with
`check_shared_tokenizer.py CLIENT MAILBOX_ENCODE --aligned-tables`.
Independent clean staging and compilation reproduced both pins. The
aligned inference source verified with 442 obligations and the addressed
delivery composition with 972. The rebuilt helper matched the original
1,052-byte output on the bounded Unicode, empty, control-string, invalid and
overflow cases tested. The prepared owner pairs the aligned client with its
specific helper digest.
[Native checks](check_shared_tokenizer.py) · [Address proof](tokenizer_layout.rs)

### Initial cache state during aligned tokenization

For identical logical line accesses in a set-associative cache with true
least-recently-used replacement, the proof bounds how often initial cache
state can change a hit into a miss between the two arms. With W ways, an
arbitrary pair of initial states contributes at most W hit/miss differences
per set over the entire common access sequence, including any stopped
prefix. If the states already share the first P entries in recency order,
the bound for that set improves to W − P.

A shared access moves the same line to the front. A hit in the shared
prefix preserves its length. An access outside that prefix extends it
until the entire set agrees. The proof also permits a disturbance to
replace the states of one set independently in both arms. Each such event
adds at most W to the budget for subsequent common accesses to that set.
For 64 sets and 12 ways, the bound is 768 + 12D for D disturbances. The
disturbing accesses themselves require separate accounting.

This is a count of differing hit/miss outcomes at equal positions. Applying
it to elapsed time needs a justified cache and indexing policy, a bound
on interference and a cost model. The native alignment proof supplies
common low virtual line-index bits and within-table offsets.
[Cache proof](tokenizer_layout.rs)

### Aligned client through authentication and request release

For both shared builds, the native checker follows successful authentication
and the common monotonic clock arm through the trusted role lookup. In each
role it checks that the saved deadline reaches the absolute wait. The
successful wait dominates both the preparation-verdict branch and entry into
the request checkpoint. An interrupted wait retries the same target. The
alignment change therefore preserves these ordinary-path ordering rules.
Actual wake times and stops before successful return remain observable under
the deployment law.

Use `check_shared_tokenizer.py CLIENT MAILBOX_ENCODE --aligned-tables
--accepted-pair COVER GENUINE VERIFIER` to bind both local executable pins
to the accepted run records and check each signed service offer. The replay
requires separate non-debug enclave launches, preloaded private input, the
public grant and confirmed retirement in both arms, the positive notification,
and matching private answers. Client identities and host times come from the
local captures. The signed offers authenticate the service.

Two fresh epochs used the clean aligned build, the capped Qwen worker and
the preloaded prompt `Привет!`. Both produced the private answer `Прив`
and a positive notification. Each collector saw all seven frames and
confirmed retirement. Both supervisors observed worker exit after the
retirement command, both enclaves were removed, and the hugepage pool
returned to its initial size. The collector's request-to-response intervals
were 180.997893054 seconds genuine and 180.997828240 seconds cover, a
64.814-microsecond difference for this pair. The runs used default host
scheduling and did not capture CPU-affinity evidence.
[Cover capture](dispatcher-aligned-answer-cover-fixture/owner.json) ·
[Genuine capture](dispatcher-aligned-answer-genuine-fixture/summary.json)

### Cache cost through the request wait

The true-LRU hit/miss count can now be carried through the aligned client's
one-second absolute request wait. For a coupled common access trace let M
be the proved mismatch budget. Let L bound the extra elapsed ticks charged
to one mismatched access, and R bound the sum of differential costs left
over at each access and outside the trace. Then B = R + LM bounds the
difference in preparation durations measured from each arm's clock sample.
The proof allows time differences on hits in both arms, misses in both arms,
and disturbances by charging them to R.

If the cover finishes with S ticks left before its target, where S is zero
for a late cover, the genuine arm's eligibility can be later relative to
its own target by at most max(0, B − S). In the opposite direction it can
be earlier by at most the smaller of B and the cover's actual lateness.
Both endpoints are attainable under the duration-gap premise alone. A live
observation of the cover already waiting supplies a lower bound on S. If
that lower bound covers B, both arms are eligible at their own targets.
Their forwarding-time difference then consists exactly of the clock-arm
difference plus the difference between their post-target forwarding delays.

The stopped-time theorem also compares the resulting interval with a cut
at a common public history. A cut before the earliest possible forwarding
time sees no forwarded request. These results cover successful preparation,
wait and forwarding; interruptions or failures that prevent forwarding
need separate mass in the application comparison. The deployment still
needs justified elapsed costs, interference and joint scheduling laws.
[Cost and stopped-forwarding proofs](tokenizer_layout.rs)

### Request cost from miss counters

The counter-based gate theorem permits different cache replacement policies
and different access sequences. Suppose the genuine arm has at most G
charged misses at up to H elapsed ticks each, the cover has at least C
charged misses at a minimum of L ticks each, and all other preparation
costs contribute at most R ticks of signed genuine-minus-cover difference.
The genuine preparation can take at most R + HG − LC ticks longer than
the cover's. A cover that is on time with this much headroom guarantees
both arms meet their own targets. The costs are marginal elapsed costs:
overlapped misses and effects charged elsewhere must be accounted for
consistently.

On the trusted host, Linux performance counters were available for the
pinned original and aligned prompt helpers. We measured each executable
three times on five public inputs, pinning it to CPU 2 and alternating
the order of the two binaries by repetition. Counting begins at exec and
ends at exit; it includes user-mode startup and teardown. All 30 groups
ran without multiplexing and all 15 paired output bodies matched. For
the aligned helper, `hello` used 234,298–243,829 user cycles and reported
2,786–2,809 Linux L1D read misses. Sixteen U+1D160 scalars (64 bytes)
used 3,526,368–3,541,842 cycles and reported 3,160–3,295 misses.

These measurements compare two versions of the private helper. They give
neither an all-input upper count nor a per-miss elapsed-time bound for
the live genuine application and its cover. In particular, the entire
helper's hardware count includes accesses outside the tokenizer tables.
Reproduce with `measure_prompt_counters.py ORIGINAL_HELPER ALIGNED_HELPER
--cpu CPU` on an x86-64 Linux host permitting per-process counters.
[Counter and body observations](dispatcher-prompt-counters.json) ·
[Counter-to-gate theorem](tokenizer_layout.rs)

### Observed headroom before the public request grant

The aligned genuine and cover clients each entered their absolute request
wait in a fresh non-debug Nitro epoch. A trusted observer opened a pidfd,
checked the executable digest, role and epoch deadline, and sampled the
main thread in x86-64 Linux syscall 230 with the absolute monotonic clock
arguments. The thread's syscall trace supplies the target of its single
completed wait. Preparation precedes the wait in the checked executable.
Subtracting the **end** of the sample from the target therefore gives a
lower bound on the remaining headroom. Tracing can change scheduling.
The local clock samples are trusted measurements. The signed offers bind
the service identity in each epoch.

For collection, run the capture under
`strace -ff -qq -e trace=clock_nanosleep -o OUT/request-wait` and run
`request_wait_sample.py MAIN_PID OUT` via Python while the client is
waiting. Keep the matching thread trace and JSON sample with the epoch.
Replay both captures with `check_shared_tokenizer.py CLIENT HELPER
--aligned-tables --accepted-pair COVER GENUINE VERIFIER --sampled-waits`.
Replay checks placement, the grant event sequence as projected to the
simulator, and the order of the sample, target, request forwarding, and
grant. The grant interval runs from the public decision to the recorded
successful write return. It includes issuer scheduling and does not
identify the instant of kernel delivery or worker wake.

| Trusted monotonic observation | Genuine | Cover |
| --- | ---: | ---: |
| First frame forwarded to request clock armed | 1.512283 ms | 1.604931 ms |
| Remaining headroom, lower bound | 999.025392 ms | 994.788615 ms |
| Wait target to request forwarded | 48.513179 ms | 45.814950 ms |
| Grant decision to observed acceptance | 57.533 µs | 270.317 µs |

In both accepted epochs preparation incurred zero lateness relative to
the client's own target. The collector still saw different forwarding
and grant intervals. One observation per role gives no worst-case or
distributional bound for these intervals, for other inputs, or for host
stops during the pending write. All 60 eligible relay CPUs shared the
worker's cache domain and NUMA node.
[Genuine epoch](dispatcher-aligned-wait-genuine-fixture/) · [Cover epoch](dispatcher-aligned-wait-cover-fixture/)

### Partial TCP requests before the public grant

Both worker entry points in the aligned client call their respective
request routine, and both routines call the same native frame writer.
For the enrolled 1,052-byte request it writes a four-byte header and a
1,081-byte encrypted body. Add `--z3 PATH_TO_Z3` to the paired replay
above to verify cursor progression over bounded short writes,
interruptions, zero returns and errors. In the cover routine a successful
writer return dominates the local admission cue. These checks concern
the client's local write results. The collector receives and forwards
the request on separate TCP connections.

Run `python3 check_request_grant_cuts.py COVER GENUINE` with the two
aligned wait fixtures. The control uses each recorded frame sequence
and the actual collector over loopback TCP. At all 1,085 incomplete
request lengths per role, EOF closed the epoch before a grant decision.
The downstream peer received zero request bytes and the grant pipe
remained empty. A separate control held back the last byte while the
connection remained open, observed the collector waiting with 1,080
body bytes, then supplied the last byte. The complete request reached
the peer and the grant callback issued one byte in each role.

These controls cover every truncation offset of the two recorded
requests. A host observing the incoming connection can still see partial
traffic and its timing before grant. The clock and resource effects
during a pending grant remain in the joint advantage bound.
[Collector control](check_request_grant_cuts.py) · [Native call and cue checks](check_shared_preparation.py)

### Sending the authenticated request in one contiguous slice

The shared dispatcher client can use the contiguous frame already prepared
by the verified seal. Stage with `stage_shared_client.py SOURCE SCRATCH
--contiguous-request`. This profile includes the aligned tokenizer tables.
Two clean builds produced the same client and prompt helper. Both roles
now pass the complete 1,085-byte request to one checked TCP write loop.
A full first write removes the obligatory second call between the length
header and ciphertext. A short first write can still expose a header-only
prefix, and the peer can divide or delay delivery independently.

Verus checked 707 obligations in the staged boundary. The new client
method requires a valid authenticated session, preserves the session and
addressed request on success, and returns only after a full write and
flush. Seal failure emits zero bytes. On I/O failure the output is a
prefix of the canonical frame carrying the sealed request. The proof also
checks that plaintext scratch is cleared. Omitting the four-byte header
from the write fails verification. Check the compiled client with
`check_shared_tokenizer.py CLIENT HELPER --contiguous-request --z3 Z3`.
This checks both call sites, the successful-send guard on the cover cue,
and the byte cursor over interrupted, failed and short transfers.
[Verified send](contiguous_request.rs) · [Native cursor checker](check_contiguous_request.py)

At any stopped sequence of common write capacities, the contiguous
writer has submitted at least as many accepted bytes as the split
writer. The exact difference follows from the capacity left unused when
the split writer finishes its header. The model includes zero progress,
interruptions and failures. Common capacities are a comparison premise.
TCP scheduling and independent host observations still need a deployment
bound. [Stopped cursor theorem](request_cursor.rs)

For the receiver, the host can choose its next read size, public event or
stop after seeing each previous chunk. Given the same driver and tape, two
equal-length wires produce different stopped read histories exactly when
their prefixes differ among the bytes the first execution actually read.
For a stop within the four-byte canonical header the byte contribution is
zero for **every** pair of enrolled ciphertexts. If the driver differs
between roles, the finite-coupling bound charges the union of the prefix
difference and a change in the stopped read history from switching drivers
on the second wire. Timestamps and failures must be included in that
driver whenever the host observes them. Security of the exposed ciphertext
and the rest of the host view remain separate obligations.
[Adaptive read proof and finite-law bound](request_cursor.rs)

### Contiguous writes observed in signed Nitro epochs

The trusted host traced `sendto` and `clock_nanosleep` with
`strace -ff -qq -xx -s 1100 -e trace=sendto,clock_nanosleep -o OUT/socket`.
While the client request thread is live, run `request_send_sample.py
sample MAIN_PID OUT` via Python. After capture, copy the thread sample
to the fixture and run `request_send_sample.py extract FIXTURE OUT`.
Replay using the contiguous client checker above with
`--accepted-pair COVER GENUINE VERIFIER`. This verifies the signed public
offer, addressed delivery, worker placement and retirement. The trusted
syscall replay compares the main thread's handshake sends and the request
thread's entire send sequence with the same collector transcript. The
retained genuine thread list comes from the initial live observer output.
A later sample after the sender exited lacked that TID.

| Time from absolute request target to collector's completed forward | Genuine | Cover |
| --- | ---: | ---: |
| Earlier split-write epochs | 48.513179 ms | 45.814950 ms |
| Contiguous-write epochs | 1.965894 ms | 3.640173 ms |

Both contiguous clients sent the exact 1,085 collected request bytes in
one successful syscall. The subsequent receipt still used separate
header and body sends. The syscall records and local clocks are trusted
host evidence. The epochs were independently scheduled and the tracing
configurations differed. The measurements imply neither a latency
guarantee nor a causal estimate of time saved by combining the writes.
[Genuine epoch](dispatcher-contiguous-genuine-fixture/) · [Cover epoch](dispatcher-contiguous-cover-fixture/) · [Trace checker](request_send_sample.py)

### One packet challenge for adaptive request reads

The V3 request test now reads the first public request ciphertext on its
addressed lane from the existing channel game's packet trace. It frames a
present ciphertext with the channel's length encoder and maps an absent
request to the empty stream. One public policy drives every read and stop
from the preceding history. Any auxiliary state used to run that policy or
cast its vote must be available to the packet observer at the corresponding
time. For a computational channel assumption its resource budget must cover
that observer, including the read loop.

For a fixed observer and equal positive arm weight, let ε bound the
absolute difference in its replay vote probabilities in the packet game.
In each arm let δ be the probability of an actual positive vote and replay
negative vote, minus the probability of a replay positive vote and actual
negative vote, using that arm's joint law. The actual genuine-minus-cover
vote difference lies between **δg − δc − ε** and **δg − δc + ε**. This
identity-based bound charges ε once even when read sizes and stops are
adaptive. A deployment bound needs the packet advantage on the actual
public context and a bound on the local vote corrections for every allowed
observer. The proof supplies no numerical value for either.
[Weighted reduction](request_channel.rs)

The executable reduction reader starts with unknown request presence.
When the host already observes a successful TCP return count, the reader
can use that count at the same event. It reconstructs the fixed header,
queries at the first return containing ciphertext, and caches the 1,081-byte
packet for all later reads. It makes zero packet queries at any stop through
four returned bytes and at most one per epoch. An absent request with only
zero-byte events makes zero queries. The counts must belong to that request
on the addressed stream. Matching their timing, association, EOF, failure
and other public effects remains a premise. With only a requested capacity
and unknown presence, the separate capacity-based entry point queries on
the first nonempty read to learn whether any bytes exist.

The producer verification entry point compiles the reader and exercises
all 1,086 stopping offsets in each of the two contiguous Nitro request
fixtures. A loopback TCP control checks actual return bytes against the
reader. Both runs received one header byte, the next three header bytes,
then one ciphertext byte before the remaining body. The query counter
was zero after the first two returns and one from the third return
through EOF. These are local replays of captured requests. An eager query
at the fourth byte failed the Verus postcondition.
[Compiled controls](check_request_channel.rs) · [Verification entry point](verify_producer.sh)

### Reconstructing stopped receipts from the public response

A host can stop after any of the 36 receipt bytes. Given the positive
return counts already observed on the addressed stream, the simulator
can reproduce bytes one through four from the fixed length header. To
return byte five or later, the executable reader needs the matching
50-byte response frame in the public history by that event. It hashes
the 46 ciphertext bytes after the response header once and reuses that
digest for subsequent reads. A missed or malformed response frame
prevents this reconstruction when digest bytes are due.

The Verus proof connects every emitted prefix of the padded client's
receipt to this reconstruction, including a partial receipt write followed
by an error. On histories satisfying the response and count premises,
restoring the omitted receipt bytes preserves the observer's entire
prefix, next action and vote. Receipt values therefore add zero advantage
to the comparison of those histories. Return counts, stream association,
timing and failures remain observations in that comparison.

Both pinned native client paths use the same authenticated response and
receipt routine. The compiled control replays all 37 stopping offsets
against each archived contiguous Nitro receipt and rejects incomplete
response evidence when the first digest byte is due.
[Verus proof and reader](receipt_projection.rs) · [Replay control](check_receipt_projection.rs)

### Response availability at the collector

For the enrolled collector, the simulator can obtain the addressed response
from the collector's own stream before any receipt digest byte can arrive.
The collector reads the header, enforces a 46-byte body, reads that entire
body and then calls `sendall` on the client connection. A verified relay
model permits arbitrary fragmentation, delays and stops. At every prefix,
bytes the client has consumed are bounded by bytes forwarded, and any
positive forward implies the full canonical frame has already been seen.
Consequently, on an ordered, byte-preserving connection, completion of the
client's 50-byte read implies that the collector already has the exact
input to the receipt hash. The proof permits client consumption while the
collector's send syscall is still running.

A loopback control runs the actual collector using each archived contiguous
session's frames. Across the two roles it exercises 100 truncated responses
and 74 receipt stops. At every incomplete response the client receives zero
response bytes. At every receipt stop the full response has already reached
the client. These runs establish ordering for the exercised collector. The
proof assumes the simulator sees the collector's addressed response bytes
at that point. A simulator observing only a delayed or filtered log needs
its own visibility argument. Receipt counts and their timing remain in the
public experiment.
[Collector](capture_mailbox_transport.py) · [Proof](receipt_projection.rs) · [TCP control](check_collector_receipt.py)

### Private prompt preparation has input-dependent page accesses

The two valid single-character prompts `ß` and `Ω` each occupy two UTF-8
bytes. Both fail to find a decomposition row in exactly eleven probes.
Nevertheless, the fourth key comes from page 0 for `ß` and page 2 for
`Ω`, counting 4096-byte pages from the aligned table base. The first
three probes visit pages 6, 3 and 1 in both cases. The native checker
follows the two-byte scalar path into the enrolled decomposition table,
the linked binary search and its four byte loads per key. Among all
two-byte Unicode scalars, 1,508 have an unsuccessful eleven-probe search.
Their ordered key loads occupy eight distinct page sequences. This holds
in the aligned genuine client and the aligned cover helper.

Thus a fixed prompt length, equal lookup count, aligned tables and delay
before release are insufficient to establish an input-independent address
schedule *inside trusted client preparation*. A proof exposing this part
of preparation would need a different lookup implementation or a boundary
that hides the accesses and accounts for their visible effects. An
address-independent replacement must also retrieve the selected row's
payload without a private-index read. The current application observer
does not automatically receive these private page numbers. The result
supplies no numerical host advantage or cross-role timing bound.
[Native checker](check_shared_tokenizer.py) · [Normalization code](../../src/tokenizer_normalization.rs)

### Fixed-address decomposition in the candidate client

Stage the shared client with `--contiguous-request --scan-decomposition` to
install the replacement in the actual prompt normalizer used by the genuine
client and cover encoder. For each scalar it reads the key, length and four
payload words of every one of the 2,060 decomposition rows. It selects the
matching payload in registers, computes the algorithmic Hangul case and
writes four output words. The cost is 49,440 logical table bytes per scalar,
including ASCII, Hangul, misses and the public chat template.

In both rebuilt x86 executables the only conditional branch in the kernel
is the public row countdown. The native checker binds the table pointer to
the enrolled bytes, checks the 24-byte stride, inventories the memory operands
and checks the call site in the normalizer. At common table, stack and
output placement the relative architectural access sequence through each
instruction is independent of the scalar, including the fourth lookup where
the prior implementation diverged. This covers the whole decomposition
kernel on ordinary execution. The caller still iterates over the actual
number of input scalars and emitted parts. Combining-class lookup, canonical
ordering, composition and BPE also remain outside this kernel.

The ordinary Rust control compares both scan implementations to binary
search and Hangul decomposition on every code point through U+10FFFF
and on the inactive-slot sentinel. It checks the returned length and all
four output words. The opt-in indexed scan also has a Verus proof for
every `u32`. Its compile-time table check establishes row order and
valid decomposition widths. All four words matter because the ordered
batch computes a combining class even for an inactive lane. The indexed
scan emits different x86 instructions from the historical kernel.
[Verified scan](verified_decomposition_scan.rs)

The `--verified-canonical-batch` staging option verifies the canonical
client’s own inference crate. The checked path starts with the 136-byte
input buffer, validates the bounded prompt, formats it, runs 133
decomposition scans and visits all 532 candidate lanes for ordering.
A compile-time check of the enrolled Unicode rows proves that a valid
user input of at most 64 bytes fits in 165 decomposed scalars. The
`prepare_padded_read` contract returns the model’s exact token prefix
on success and clears every token slot on rejection. The stock and
historical contiguous builds retain their previous source and pins.
[Canonical staging](stage_shared_client.py) · [Read and normalization contracts](stage_guarded_contracts.py)

The x86-64 checker reads the linked executable and follows the formatter’s
calls to the byte packer and batch scan. The batch makes 133 calls on a
24-byte stride. Each scalar kernel has one public-counter branch, reads
all 2,060 rows from the enrolled read-only table, and stores all four
result words. A completed batch visits 273,980 rows and reads 6,575,520
logical table bytes. The checker recomputes the schema and capacity
inequalities from the exact linked rows. The scan instructions have
SHA-256 `a5d8d00b3fa1d223b70bf6abe0e12325a00badf6d3ef3bae09e6c1edeec44aed`.
This establishes the relative architectural accesses of these two
kernels under common placement. Interrupts, wall-clock timing, other
tokenizer phases and signed Nitro execution require separate evidence.
[Canonical x86 scan checker](check_canonical_x86_scan.py)

| Cross-built candidate | Rust and target | ELF SHA-256 |
| --- | --- | --- |
| `nitro-client`, locked client-feature build | 1.100.1, x86-64 musl | `31a5268a3e8f70478bda450e553669bb3777731db527acc142ba6e50641e47c8` |
| `mailbox-encode`, locked client-feature build | 1.100.1, x86-64 musl | `c7b0da8cfe2275be826b8cc901c97a5737ac172ef5561d036d011a969039fb75` |
| `v3_private_record` | 1.100.0, x86-64 GNU | `e05127aae17361a560094a2c4a22f632314a734b4df4b92be03beb62a56a1145` |
| `v3_private_record` | 1.100.1, x86-64 musl | `a625a1dbc259dc178cb7987b96f8a01ae5a3f3ce22dd5747286888c776b28fc0` |
| `mailbox-encode`, isolated dependency build | 1.100.1, x86-64 musl | `87a091038af085acfb2075164b9f9d0c08779831a20fea2f71970fde434c8fc4` |

All five candidates were compiled from the opt-in staged inference
source on AArch64. The isolated encoder compiled the original
`mailbox-encode.rs` entry point against the service-feature Nitro crate.
Under QEMU, both private record helpers and both mailbox encoders returned
the expected 1,052-byte request for the public `hello` input and an all-zero
1,052-byte record for a single invalid UTF-8 byte. The complete `nitro-client`
and its matching mailbox encoder are static PIEs without a program interpreter
or dynamic library dependency. Their hashes identify local candidates.
The checker needs GNU `nm`, Python with Capstone 5, and unstripped x86 ELF candidates.

Run `python3 check_canonical_client_roles.py CLIENT` from this directory to verify that the locked x86 client reads `V3_TRUSTED_CLIENT_ROLE` after authentication and timer setup, dispatches the exact `genuine` and `cover` values to distinct routines, and calls the canonical token preparation routine on every path to request encoding in each role. Historical archives use a separate set of client and mailbox-encoder hashes. The explicit candidate capture below verifies the new pair at launch. Its signed target runs remain outstanding. [Role checker](check_canonical_client_roles.py)

For the offline owner handoff, generate the separate probe by calling
`candidate_owner_handoff.write_handoff_probe(Path(STAGE)/"tee")` from this
directory. Build `--bin audit-handoff` in that staged workspace with the
candidate's target and features. Run
`python3 check_canonical_owner_preflight.py CLIENT POLICY --owner-only --qemu QEMU --handoff-probe PROBE --handoff-sha256 PROBE_SHA256`
with the selected digest and the candidate's sibling `mailbox-encode`.
Under x86 QEMU, the probe ran the staged cover preparation and checkpoint
dispatcher. Its fixture workers produced credentialed readiness bytes 1
for completion, 0 for admission after cutoff, and 0 for a failed request
without admission. The owner checked ticket identity, timing and stream EOF
in all three cases. The kernel credentials identify the emulator process.
A signed target run must still connect the full client, authenticated
request, computed model record and enrolled supervisor. [Offline preflight](check_canonical_owner_preflight.py)

On a native x86-64 Nitro host, place the pinned `mailbox-encode` beside the
candidate `nitro-client`. Run these captures sequentially from this directory
with the inspected `service.eif` and matching `client-policy.json` in `BUNDLE`.
The cover reference uses the public 64-byte fixture by default. The optional
`--candidate-relay PATH` accepts the relay digest in the historical build
evidence. The observer binds the running client executable, selected role,
pidfd inode and stdin to the private capture record before forwarding. It
seals and hashes the encoder before starting the child. The paired launches use
one public enclave name, independent of the archive directory. Replay compares
the signed host instance, assigned enclave CPUs, memory reservation and capture
settings. An observer who can read the live role label can identify which
of these two Linux capture arms is running. The trusted replay archive
also records the role for later inspection. In the real–ideal theorem a
simulator can reproduce a fixed public label without extra disclosure,
provided it also matches the observable behavior of the inspection.
[Role visibility and the application theorem](isolated-application.md#epoch-supervisor-ownership)

```sh
python3 session.py launch BUNDLE CLIENT GENUINE_RUN --canonical-candidate-role genuine --fixture-case boundary64 --checkpoint-seconds 210 --gate-publication --receipt-gated-output
python3 session.py launch BUNDLE CLIENT COVER_RUN --canonical-candidate-role cover --addressed-reference REFERENCE --checkpoint-seconds 210 --gate-publication --receipt-gated-output
```

Keep the original per-task traces with each launch directory. Replay the pair
with the same binaries and the inspected image. For a private cover prompt,
also supply its private replay inputs as described by the replay command.

```sh
python3 canonical_candidate_replay.py BUNDLE/service.eif VERIFIER CLIENT MAILBOX_ENCODER GENUINE_RUN COVER_RUN --fixture-case boundary64
```


The offline loopback control exercises both compiled role functions over TCP.
Build the separate audit binary in the same canonical staged workspace. The
service feature supplies the Linux clock dependency for the original response
gate. From this directory, run

```sh
python3 check_candidate_loopback.py --stage "$STAGE/tee"
cargo build --manifest-path "$STAGE/tee/Cargo.toml" --locked --offline --release --target "$TARGET" -p confined-nitro --no-default-features --features client,service --bin audit-loopback
python3 check_candidate_loopback.py --probe "$PROBE" --probe-sha256 "$PROBE_SHA256" --encoder "$ENCODER" --reference "$REFERENCE" --weights "$WEIGHTS"
```

On an ARM64 host, add `--qemu PATH` for x86 executables. The checker accepts a
native ARM64 audit build as a host control. It checks fresh Noise sessions
using the repository's software test authority. The service clock gate places
the response target 181 seconds after its final request read. The peer verifies the decrypted
request against the pinned encoder, serves a precomputed checked model reply,
and checks the digest of the exact ciphertext observed on the socket. The
cover owner separately starts private model preparation on its credentialed
request cue. The ordinary check requires both 90-second trials to miss and
both 210-second trials to deliver. With `--observe-cutoff` it also records a
verified 210-second miss. The output identifies the probe and reference hashes.

Add `--service-model` to load and authenticate the complete checkpoint in the
peer. That mode calls the staged service's `protocol::serve_model`, runs its
Qwen producer on the decrypted request, and performs its timed cancellation
poll on the actual TCP socket. Both modes compare the complete authenticated
response body to an independently computed private reference, including when
the client misses its cutoff. They require EOF after the final receipt. To
check that a padded failure is rejected even after a credentialed zero, run
`python3 check_candidate_loopback_mismatch.py PROBE PROBE_SHA256`.
[Loopback checker](check_candidate_loopback.py)

For the independent supervisor, stage with both `--verified-canonical-batch`
and `--independent-service-poll`. Use the enrolled supervised encoder and
add `--service-model --supervised --budget-seconds 210 --observe-cutoff`
to the probe command. The checker accepts the exact private reference or an
authenticated sixteen-zero-byte miss. It rejects a miss that sets readiness.
Add `--serial` to exercise one role at a time on a shared host. For the
controlled miss, use `--hold-result-through-receipt` to keep the evaluator
from starting inference until its client has authenticated the miss.
For hardware runs, pass `--candidate-profile canonical-supervised-v1` to
both launch commands and to replay.
[Supervisor proof and scope](isolated-application.md#independent-service-poll-and-response-selection)

To rebuild the enrolled EIF and client policy from the pinned inputs, run
the following on a build host that can execute the pinned ARM64 builder.
The final argument is a new output directory. The checker verifies the
whole EIF digest, PCRs and client policy before publishing the bundle.

```sh
python3.11 -B build_supervised_eif.py "$SERVICE_ELF" "$WEIGHTS" "$BOOTSTRAP_TXZ" "$EIF_BUILD" "$NEW_BUNDLE"
```

For the service with a public retirement lifetime, add
`--public-lifetime-seconds 300` when staging the independently supervised
service. Pass `--candidate-profile canonical-public-lifetime-300-v1` to the
image reproducer, both capture launches and paired replay. This image starts
its retirement timer in the post-fork parent and can interrupt a session.
[Retirement semantics and Linux controls](isolated-application.md#public-enclave-retirement-lifetime)



```sh
python3 -B proof/v3-oblivious-inference/check_canonical_x86_scan.py "$candidate"
```

The normal binaries use the staged workspace lockfile and the vendored
OpenSSL build. The cross-build used Zig 0.13.0 as the C compiler and
archive tool with the Rust x86-64 musl target installed. A Zig wrapper
mapped Cargo's `--target=x86_64-unknown-linux-musl` argument to
`-target x86_64-linux-musl`. With the matching cross C compiler,
archiver, ranlib and linker configured in the environment, the steps are

```sh
d=proof/v3-oblivious-inference
work=$(mktemp -d)
python3 -B "$d/stage_shared_client.py" "$work/source" "$work/genuine" --verified-canonical-batch
export CARGO_TARGET_DIR="$work/target" SOURCE_DATE_EPOCH=0 OPENSSL_STATIC=1
cargo build --manifest-path "$work/source/tee/Cargo.toml" --locked --offline --release \
  --target x86_64-unknown-linux-musl -p confined-nitro --no-default-features \
  --features client --bin nitro-client --bin mailbox-encode
bin="$CARGO_TARGET_DIR/x86_64-unknown-linux-musl/release"
python3 -B "$d/check_canonical_x86_scan.py" "$bin/nitro-client" "$bin/mailbox-encode"
```

The rebuilt encoder
also produced byte-identical requests to the enrolled helper on ten prompts,
including both page-divergence witnesses, Hangul, combining marks and a
64-byte input. This optional overlay has native checks and exhaustive scalar
evidence. The earlier normalization Verus proof and signed Nitro captures
apply to the preceding builds. Commands for the new checks follow.

```sh
d=proof/v3-oblivious-inference
rustc --edition=2021 -O "$d/check_decomposition_scan.rs" -o /tmp/v3-check-decomposition
/tmp/v3-check-decomposition
python3 -B "$d/check_decomposition_native.py" "$new/nitro-client" "$new/mailbox-encode" "$previous/mailbox-encode"
```

[Kernel](decomposition_scan.rs) · [Staging](stage_shared_client.py) · [Native checker](check_decomposition_native.py)

### Fixed count of decomposition sweeps for bounded prompts

With `stage_shared_client.py --contiguous-request --pad-decomposition`,
both client roles use a 133-slot batch for normalized input preparation.
The fixed chat template and any admitted prompt together occupy at most
133 UTF-8 bytes, hence at most 133 scalars. The caller packs those scalars
into a zero-initialized batch and invokes the same sweep on every slot.
It then passes only active results to canonical ordering. A real NUL
scalar is active and survives even though the dummy scalar is also NUL.
Longer strings in other tokenizer calls retain the scalar-at-a-time path.

Each complete batch reads exactly 133 × 49,440 = 6,575,520 logical table
bytes. Both pinned native loops use one 3,192-byte reservation, advance
24 bytes per slot, invoke the checked scalar kernel and store its returned
length at a fixed slot offset. The only loop decision is the public
countdown. A stop inside the sweep therefore has the same relative
instruction and address prefix at equal architectural progress with common
placement. Host time at that progress still needs a deployment law.

Given correct decomposition of the active scalars, Verus proves that
processing the active prefix agrees with the original decomposition and
canonical ordering recurrence, including scratch-capacity errors. Dummy
contents are unrestricted in that theorem. The encoder matched the enrolled
helper's request bytes in 78 controls, covering all admitted byte lengths,
real NULs, mixed UTF-8 widths, expansion and combining marks. Run the native
checker from the previous section with `--pad-decomposition` and the new
candidate binaries. UTF-8 packing, post-batch ordering, composition and
BPE still require their own address and timing arguments. This build has
local binary evidence and has yet to be enrolled in a signed session.
[Batch](decomposition_batch.rs) · [Semantic proof](decomposition_batch_proof.rs) · [Native checks](check_decomposition_native.py)

### Packing UTF-8 into public byte positions

Stage the contiguous client with `--byte-slots` to enable the padded batch
and replace its scalar-indexed packing loop. The input is valid UTF-8 with
at most 133 template bytes. After copying it into a 136-byte buffer, the
packer examines a four-byte window at each of the 133 positions. A leading
byte gets the decoded scalar. A continuation or a position at or after
the private end gets a sentinel outside Unicode. A real NUL remains active.
Decomposition sweeps every slot, and ordering skips sentinel slots.

Verus checks the executable scalar decoder against the standard library's
UTF-8 model. The sequence theorem proves that consuming the active windows
in order yields exactly the decoded text, for any valid prefix and any
three trailing guard bytes. Both pinned x86 packers process 33 groups of
four positions and one final position. The checker checks the public loop
counter, input offsets, strided output stores and straight-line passage
from pack completion to the batch scan. Relative architectural addresses
inside packing and the subsequent sweeps are independent of contents and
length at equal instruction progress and common placement.

The new encoder matched all 78 bounded request controls from the batch
profile. Run `check_decomposition_native.py CLIENT HELPER PREVIOUS_HELPER
--byte-slots` for the native and request checks. Copying the used input
prefix into the guarded buffer still uses the private length. Input
validation, template construction, post-sweep ordering and later phases
remain outside the fixed-address result. This is a locally built candidate.
[Executable decoder](byte_slots.rs) · [Sequence theorem](decomposition_batch_proof.rs)

### Borrowing the formatted template for byte-position packing

The contiguous client staged with `--borrowed-template` allocates 136
bytes in prompt preparation. The formatter receives only the first 133.
The candidate validates the used prefix of this allocation and passes
the full allocation to the fixed-window packer. This removes the prior
length-dependent copy and its temporary input buffer from the V3 path.
The general tokenizer still accepts ordinary strings through its existing
entry point.

In each rebuilt executable, the formatter, UTF-8 validator and selected
encoder receive the same stack-buffer base. The guarded decomposition
routine saves its input pointer, initializes the 3,192-byte batch with a
fixed-size memset and passes the saved pointer to the packer. The packer
then visits all 133 windows and the scanner runs all 133 sweeps. The native
check follows the non-null template argument through both binaries.

The executable prefix validator and the composition with the actual
formatter were checked in Verus. On success the active windows reconstruct
the reference formatted text for arbitrary guard bytes. A valid formatted
prefix from a user of at most 64 bytes fits and passes this check. The new
encoder matched the enrolled helper on all 78 bounded prompts. Four invalid
UTF-8 or overlength controls also produced the same zero record. Run
`check_decomposition_native.py CLIENT HELPER PREVIOUS_HELPER --borrowed-template`
on the candidate binaries. Template writes, validation, ordering, later
tokenization and host progress still require separate arguments. This
build has local proof and binary evidence.
[Prefix validator](guarded_template.rs) · [Composition proof](decomposition_batch_proof.rs)

### UTF-8 validity from the template constructor

In the contiguous client staged with `--formatted-input`, a private pair of
fields holds the formatted buffer reference and its used length. Its only
constructor takes a Rust string and calls the single-user chat formatter.
Verus proves that construction succeeds exactly for prompts of at most
64 UTF-8 bytes. The used prefix equals the literal prefix, user bytes and
literal suffix in order. UTF-8 validity follows by concatenation. The
verification executable checks validity of both public literals once.
The byte-window theorem then gives the reference decoded text directly
from the constructor's result.

Both pinned native preparation routines pass the formatter's original
pointer and returned length to the guarded encoder with its formatted-input
tag. Between successful formatting and the encoder call the only calls
initialize two fixed-size scratch regions. The encoder passes the tagged
buffer to the same fixed-window packer and decomposition sweeps. This
eliminates a second UTF-8 traversal whose work depended on the formatted
text. The initial user UTF-8 check, the formatter's variable writes and
the later normalized-text validation still execute.

The native checker matched 78 bounded requests to the enrolled helper
and checked unchanged refusal records on four overlength or malformed
inputs. Run the decomposition native checker with `--formatted-input`
on the new binaries. This candidate has local binary evidence.
[Constructor](formatted_template.rs) · [Window theorem and literal check](decomposition_batch_proof.rs)

### Fixed-address placement of the chat suffix

Stage the contiguous client with `--fixed-suffix` to use the formatted-input
path with a new formatter. After the 17-byte prefix and the user's bytes
are in place, the formatter visits each of the 65 possible suffix offsets.
At each offset it reads and writes 52 bytes. A mask selects the new suffix
only when the offset equals the prompt length. This preserves live prompt
bytes during overlapping visits and writes the suffix exactly once in the
logical result. It costs 3,380 logical template bytes read and 3,380 written
per completed suffix sweep. Copying the prompt bytes into place still uses
the private byte count.

The Verus kernel proves the entire buffer update, including preservation
outside the selected range, for any initial contents. The constructor
returns the same used prefix as the reference formatter for every admitted
prompt. The compiled control compares all 65 lengths using nonzero backing
storage and checks the untouched tail, including the guard. An offset shifted
by one byte fails the loop invariant. In both candidate x86 images the
private comparison feeds a register mask. The loop branch depends only on
the public offset. The full instruction checker binds the four constant
loads to the actual suffix and checks every template load and store, including
the final four bytes of each visit. This gives equal relative address traces
at equal progress in this kernel.

Run `check_fixed_suffix.py CLIENT HELPER PREVIOUS_HELPER` on the built
binaries. Its encoder controls cover 78 bounded requests and four refusals.
This candidate has local proof and binary evidence. Initial input handling,
later tokenizer work and the distribution of progress at host stops remain
outside the suffix result.
[Formatter](fixed_suffix.rs) · [Native checker](check_fixed_suffix.py)

### Reading the prompt into the final template allocation

Stage the contiguous client with `--direct-input`. Each private reader
allocates a zeroizing 136-byte template before the first read. It reads into
bytes 17 through 81 inclusive. The first 64 positions fit the user text
and the last is the overlength probe. Bounded EOF returns the owning pointer
and used count. A full 65-byte read refuses immediately. On success the
constructor validates those bytes in place, writes the 17-byte public prefix
and performs the fixed suffix sweep on the same allocation. Both the client
and mailbox helper use this path. Moving the box transfers ownership of the
allocation and the owner drops it on completion or error.

Verus composes the deployed reader wrapper and constructor with the bounded
read contract. At ordinary EOF the UTF-8 decision and formatted content
refer to exactly the bytes received from that source, including an empty
prompt and a 64-byte prompt. Overflow consumes exactly 65 bytes without
EOF. Read errors propagate. Changing the read window to begin one byte
earlier fails verification. The native checks bind validation, prefix stores
and suffix placement to the same buffer base in each pinned binary.
This removes the private-length user copy inside formatting. The reads and
the in-place UTF-8 validation still process the actual private length.

Run `verify_direct_input.sh EXPORTS` with the boundary, inference and std
proof exports, and `check_fixed_suffix.py CLIENT HELPER PREVIOUS_HELPER
--direct-input` on the binaries. The local encoder controls matched
78 valid requests and four refusal records. Pipe controls exercised
pending reads, EOF, overflow and errors. All nine staged client unit
tests passed. These checks cover local software behavior.
[Reader](template_reader.rs) · [Constructor](in_place_format.rs) · [Composition](in_place_read_proof.rs)

### Fixed-address validation of bounded UTF-8

The optional `--fixed-utf8` profile uses the direct-input reader. After
bounded EOF, validation scans positions 63 through 0, reading four
consecutive bytes at each position in the template allocation. Three
guard bytes keep the last read in bounds. The private EOF selects the
terminal state of the recurrence. Bytes beyond EOF cannot complete a
truncated character, even if the buffer there contains valid continuation
bytes. Verus proves the Boolean result equals the standard UTF-8
predicate on exactly the received slice for every length from 0 through 64.

In both pinned x86-64 binaries, the loop has one public countdown branch.
Its data accesses use fixed stack slots and the input base plus public
offsets. The verdict branch follows the last iteration. At equal loop
progress and equal base addresses this gives equal instruction and address
prefixes, including for invalid inputs. Elapsed time, earlier reads and
subsequent paths require separate analysis.

Run `verify_direct_input.sh EXPORTS --fixed-utf8` for the composed proof
and differential controls, and `check_fixed_suffix.py CLIENT HELPER
PREVIOUS_HELPER --fixed-utf8` for the pinned binaries. The differential
controls include every two-byte input, every Unicode scalar ending at
the length limit, and every truncation of those final scalars.
[Validator](fixed_utf8.rs) · [Differential controls](check_fixed_utf8.rs) · [Binary checks](check_fixed_suffix.py)

### Fixed-address combining-class lookup

With `--scan-combining`, the tokenizer visits both children of each
combining-class search node, then selects the result with masks. Starting
from the public interval [0, 810), every lookup visits 810 rows and 811
empty intervals. This count follows by induction: the two child intervals
partition the parent interval apart from its midpoint. The original
binary search could finish after reading a single row.

Verus proves equivalence to the tokenizer's binary search for every
32-bit key and every table of the enrolled size, even with duplicate or
unsorted keys. Exchanging the two subtree results fails verification.
In both pinned binaries, the private comparison sets masks. The two
recursive calls always run on a nonempty interval. Branches and memory
addresses within one lookup depend only on the public bounds and starting
addresses. The caller still invokes the lookup a private number of times,
and canonical ordering still moves characters at private offsets.

Stage with `stage_shared_client.py SOURCE GENUINE --contiguous-request
--scan-combining`. The profile includes fixed UTF-8 validation. The
producer proof script checks the search equivalence. Run
`check_combining_native.py CLIENT HELPER PREVIOUS_HELPER` with the aligned
reference encoder to check both linked traversals, formatting and request
outputs, including descending and equal combining classes.
[Lookup](combining_scan.rs) · [Proof entry](check_combining_scan.rs) · [Binary controls](check_combining_native.py)

For this bounded profile the decomposed character buffer needs at most
**165 slots**, and the maximum is attainable. Each ASCII template byte
yields one scalar. In the enrolled decomposition table a scalar of UTF-8
width (w) yields at most (3w/2) parts. Missing scalars yield one part
and the Hangul rule yields at most three for three bytes. Summing over the
prompt gives at most 96 parts, plus the 69 literal ASCII bytes. A prompt
of 32 copies of U+0390 uses all 64 bytes and yields 96 parts. The binary
control script checks the enrolled table and this witness. This bounds
the character buffer used for ordering. Encoded bytes and token scratch
have separate capacity requirements.

### Fixed-address canonical ordering of the formatted prompt

With `--fixed-order`, canonical ordering consumes four candidate parts
at each of the 133 public template positions. Each of the 532 candidates
gets a combining-class lookup and two sweeps of the 165-record buffer.
The first sweep finds the stable insertion position. The second uses masks
to insert the candidate and shift the suffix. Both sweeps run for inactive
candidates as well. A zero combining class starts a new segment. Equal
classes retain their input order. The final copy visits all 165 records
with the enrolled scratch capacity of 261. The general text encoder still
uses its existing ordering routine.

Verus verifies the executable insertion and its capacity update. A fold
over 532 candidates agrees with successive calls to the tokenizer's
canonical insertion model when their cached classes are correct and the
active parts fit. Those premises are supplied by the combining-class
lookup and the 165-slot bound above. Changing the insertion comparison
to reverse equal classes fails verification. The fold models the driver's
slot and part order. The native checker separately inspects both linked
images, including the two loop back edges, unconditional lookup and
insertion calls, indexed memory operands, and the masked copy. At equal
progress and starting addresses, the ordering loop's instruction and
data-address sequence is independent of the admitted prompt.

Stage with `stage_shared_client.py SOURCE GENUINE --contiguous-request
--fixed-order`. Run `check_fixed_order_native.py CLIENT HELPER
PREVIOUS_HELPER` on the pinned binaries and aligned reference encoder.
Controls include the 165-part maximum, descending and equal classes,
leading combining marks, NUL, malformed UTF-8, and overflow on input.
Subsequent composition consumes the private number of ordered scalars.
The fixed ordering schedule does not establish a wall-clock bound.
[Ordering kernel](fixed_order.rs) · [Batch driver](ordered_batch.rs) · [Fold proof](check_fixed_order.rs) · [Binary checks](check_fixed_order_native.py)

### Fixed-address canonical composition of the ordered prompt

The optional `--fixed-composition` profile composes all 165 positions of
the formatted client's character buffer. Each round reads the scalar at
its public index, looks up its combining class, visits all 940 rows of
the pair-composition table, and sweeps all 165 character destinations.
The current starter value stays in a local variable. Masks apply a merge,
append a scalar or leave the buffer unchanged. A blocked pair, an
algorithmic Hangul match and a position past the end all run the same
schedule. The enrolled 261-word scratch buffer takes this path. Smaller
scratch buffers retain the earlier composition routine.

Verus proves the compiled Rust routine's output prefix and count agree
with the tokenizer's composition model for every input prefix of length
0 through 165 and arbitrary surrounding words. The pair-search proof
covers every pair of 32-bit values and gives the original binary-search
result for any table of the enrolled size. Controls cover all enrolled
pairs, all Hangul joins, leading and blocking marks, and dirty padding.
Permitting an equal preceding combining class to merge fails verification.

Stage with `stage_shared_client.py SOURCE GENUINE --contiguous-request
--fixed-composition`. The producer proof job checks equivalence and runs
the pair controls. Run `check_composition_native.py CLIENT HELPER
PREVIOUS_HELPER` on the two pinned binaries and the aligned reference
encoder. With the enrolled capacity, native bounds checks inside both
sweeps are unreachable on the error edge. At equal progress and equal
base addresses the composition rounds have identical instruction and
data-address sequences across prompts. The composed length still drives
the subsequent UTF-8 byte encoder.
[Pair lookup](composition_scan.rs) · [Bounded composition](fixed_composition.rs) · [Proof and controls](check_fixed_composition.rs) · [Native checks](check_composition_native.py)

### Fixed-address emission of normalized UTF-8

With `--fixed-normalized-bytes`, the formatted client visits all 165
composed character positions. At each position it computes four candidate
UTF-8 bytes and scans all 261 destinations in order. Masks preserve the
old destination value outside the active character. Even after detecting
an invalid scalar or insufficient space, the routine finishes the same
sweeps. It returns the first error in input order. The ordinary encoder
handles other scratch dimensions.

Verus proves equality to the tokenizer's `encode_from` model for all
prefix lengths from 0 through 165, arbitrary 32-bit character words, and
arbitrary original destination bytes. Every successful prefix is valid
UTF-8. The existing admission theorem bounds the normalized output of an
admitted formatted prompt by 261 bytes. Differential controls cover
every Unicode scalar, invalid values, each prefix length, exact capacity,
dirty padding, and error precedence. Allowing one invalid character to
latch a simultaneous capacity error fails verification.

Stage with `stage_shared_client.py SOURCE GENUINE --contiguous-request
--fixed-normalized-bytes`. The producer proof script verifies the source
and runs the scalar and buffer controls. Run `check_normalized_bytes_native.py
CLIENT HELPER PREVIOUS_HELPER` for the pinned binaries and the aligned
reference encoder. The emitted loops read one source word and visit all
261 byte positions per round. Capacity guards use public dimensions,
and the result branch follows the final round. With equal base addresses
and equal progress the loop instruction and data-address sequences agree
across inputs. The downstream checked conversion of the normalized bytes
to a string still processes a private-length prefix, as do later token
segmentation and BPE.
[Byte encoder](fixed_normalized_bytes.rs) · [Verification and controls](check_normalized_bytes.rs) · [Native checks](check_normalized_bytes_native.py)

### Tokenizing the verified normalized byte prefix directly

With `--byte-tokenizer`, successful UTF-8 emission supplies a borrowed
byte slice whose Verus type invariant records that the prefix is valid
UTF-8. Splitting this view requires a proved character boundary. Its scalar
reader decodes the next one to four bytes with the existing byte-slot
decoder. The formatted client can therefore begin tokenization without a
second validation or a copy of the normalized prefix.

Verus checks the view operations, the piece length against the original
Qwen pretokenizer model, and the generated token driver against the original
token-ID and capacity-error model. The driver reuses the enrolled added-token
search and BPE control flow. Its composed entry connects the result of
normalized-byte emission to the token driver, including emitter failure and
the zero output tail on success. Removing the long-s contraction rule fails
the piece-length proof. The public scratch-capacity checks select this path
for the enrolled 261-word and 261-byte buffers.

Stage with `stage_shared_client.py SOURCE GENUINE --contiguous-request
--byte-tokenizer`. Run `bash verify_byte_tokenizer.sh EXPORTS` for the proof
and differential controls. Run `check_byte_tokenizer_native.py CLIENT HELPER
PREVIOUS_HELPER` for the pinned executables and aligned reference encoder.
The success path between the emitter and token driver transfers the pointer
and byte count with zero normalized-payload reads. Linked request controls
include all 26 added tokens embedded in ordinary text. The byte count
still affects progress once segmentation starts. The scalar reader, Unicode
category searches, added-token matching and BPE require further work for a
fixed end-to-end schedule.
[Borrowed view](normalized_view.rs) · [Emitter and token contract](byte_emission.rs) · [Piece rules](byte_pieces.rs) · [Driver generation](stage_byte_tokenizer.py) · [Native checks](check_byte_tokenizer_native.py)

### Precomputing scalar and category records at every normalized byte position

The optional `--cache-categories` profile reads a four-byte window at
each of the 261 positions of the normalized allocation. At the public
end of the allocation, missing window bytes are zero. Each window gets a
scalar, width and three category flags in an eight-byte record. The
classifier visits all 677 letter ranges, 144 number ranges and 10 space
ranges for every window, including positions beyond the private EOF.
That is 216,891 range-row visits per completed fill. The resulting
2,088-byte array is cleared after the token driver returns on either
success or error.

The range traversal evaluates both subtrees and selects the original
binary-search result even for unordered or overlapping table rows. Verus
also checks that the record at the start of every complete scalar agrees
with the tokenizer model and that the guarantee survives taking a substring
at a character boundary. Continuation and padding positions have no
semantic role during tokenization. The piece scanner reads the stored
scalar, width and category flags from the selected position. Its number
and order of cache reads still depend on the text.

Stage with `stage_shared_client.py SOURCE GENUINE --contiguous-request
--cache-categories`. Run `bash verify_byte_tokenizer.sh EXPORTS
--cache-categories` for the composed token-result proof and range-endpoint
controls. Changing the inclusive upper endpoint to an exclusive one fails
verification. Run `check_category_cache_native.py CLIENT HELPER PREVIOUS_HELPER`
with the aligned reference helper. Both linked fills have a fixed
instruction and relative data-address sequence at equal progress,
including the three truncated windows at the end of the allocation.
The controls compare complete request records, including all 26 added
tokens embedded in ordinary text.
[Cache and substring proof](category_cache.rs) · [Endpoint controls](check_byte_tokenizer.rs) · [Native checks](check_category_cache_native.py)

### Fixed cache traversal for one Qwen piece

Stage with `--contiguous-request --fixed-piece`. For every nonempty
character-aligned substring of the bounded normalized allocation, Verus
proves that the piece length agrees with the Qwen segmentation model and
ends at a character boundary. The substring retains the original
261-row allocation. Three full traversals select the first three
characters, including a sentinel for missing characters. Four more
traversals compute the candidate runs for letters, punctuation, line
endings and whitespace. Each invocation visits 1,827 rows. The native
gathers mask the validity test inside the loop so the optimizer cannot
split them into two paths based on the remaining private length in the
two checked builds.

Run `bash verify_byte_tokenizer.sh EXPORTS --fixed-piece` and
`python3 check_fixed_piece_native.py CLIENT HELPER PREVIOUS_HELPER`.
The latter checks both pinned x86-64 images and compares encoded records
with the aligned reference helper. The scan kind is public at each of
the four calls. Private text still controls how often the outer tokenizer
invokes the piece routine, its added-token search and its BPE work.
[Piece proof](fixed_piece.rs) · [Native checks](check_fixed_piece_native.py)

### Fixed traversal for one added-token lookup

Stage the bounded client with `--contiguous-request --fixed-added`. Each lookup
copies the 261-byte allocation into a 262-byte zero-extended window. Nine masked
shifts align the private substring at the beginning. Each stage visits the
same 262 positions for every offset. All 26 public token IDs are checked in
descending order, so the lowest matching ID wins. The comparisons cover all
340 public token bytes and check the following byte for a UTF-8 boundary.
The matcher clears the window on return.

The native value checker tracks each input byte symbolically through the
unrolled SIMD shifts by 1 and 256. It checks both output lanes of every
scalar-loop iteration at the seven intermediate shift distances. For each
offset from 0 through 261 the nine masks compose to the required shift,
including zero extension at the end of the backing. The 26 pinned literal
widths range from 7 through 20. For these widths the native equality
reduction tests all four-byte groups and the scalar remainder, requires
the literal to fit the remaining length, and accepts its end only at the
logical end or before a non-continuation byte. Seven instruction mutations check
the sensitivity of these obligations. The window proof uses the resolved
libc copy contract and nonoverlapping source and destination.
[Window and literal value checks](check_added_recognizer_values.py)

Verus proves the returned ID and length agree with Qwen's added-token search
for every valid bounded substring, including partial matches and the empty
substring. Run `bash verify_byte_tokenizer.sh EXPORTS --fixed-added` and
`python3 check_fixed_added_native.py CLIENT HELPER PREVIOUS_HELPER`.
The native check pins both release images, their table slices, masking and
control transfers. The record controls include all added tokens, near misses
and 64-byte prompts. The outer driver still chooses when to look for a token
and when to switch between added tokens and plain pieces.
[Recognizer proof](fixed_added.rs) · [Native checks](check_fixed_added_native.py)

### Added-token recognition at all byte positions

Stage with `--contiguous-request --added-positions`. After successful bounded
normalization, the client fills 261 marker records in ascending byte order.
Every position runs the same 26-token recognizer, including continuation
bytes and padding. A mask supplies a zero-length candidate where a match is
impossible. This gives 6,786 token comparisons per fill. Each outer tokenizer
iteration reads all 261 markers in reverse to recover the current match and
the nearest later match. The marker fields occupy 4,176 bytes including
alignment on the checked x86-64 builds. The client clears them on both
ordinary success and tokenizer error returns.

Verus proves that the markers agree with Qwen's added-token model and that the
reverse traversal returns the original plain-segment boundary. Run
`bash verify_byte_tokenizer.sh EXPORTS --added-positions` and
`python3 check_fixed_added_native.py --added-positions CLIENT HELPER PREVIOUS_HELPER`.
The controls exercise every physical start offset of a token, including
truncation at the allocation boundary and a token hidden beyond logical EOF.
The binary checks cover the fill, the inner recognizer, the reverse traversal
and the return-path clearing of marker fields. Remaining private decisions
include the number of outer iterations, the number of plain pieces and BPE.
[Marker and traversal proof](added_positions.rs) · [Native checks](check_fixed_added_native.py)

### Public scan of outer tokenizer positions

Stage with `--contiguous-request --segment-schedule`. After normalization
succeeds, a reverse pass over the 261 added-token markers stores the ID,
token length and next plain boundary in an eight-byte entry at each physical
position. Verus proves the boundary at every valid starting character, even
if the outer tokenizer never uses that entry. The tokenizer then reads these
261 entries in ascending order. At a live cursor it performs the requested
token work. After an ordinary tokenizer error it reads the remaining entries
before returning the original error. The schedule occupies 2,088 bytes
and is cleared on both ordinary return paths.

Run `bash verify_byte_tokenizer.sh EXPORTS --segment-schedule` and
`python3 check_fixed_added_native.py --segment-schedule CLIENT HELPER PREVIOUS_HELPER`.
The check covers the reverse pass, the eight-byte indexed read, both error
drain calls, the compiled encoder handoff and schedule cleanup. The sequence
of schedule-table reads is public. Which reads cause output writes, plain
segmentation or BPE calls, and the elapsed time between reads, remain private
execution effects.
[Schedule proof](segment_schedule.rs) · [Native checks](check_fixed_added_native.py)

### Padded BPE rounds within a plain piece

Stage with `--contiguous-request --bpe-tables`. Each input byte visits all
256 byte-token entries. Each adjacent-pair lookup reads all four words of
all 151,387 public merge records. It traverses both children of the original
binary search and masks their answers. This gives the original lookup result
even without a sortedness or uniqueness assumption about the table.

For a nonempty piece of (n) bytes that fits scratch, initialization caches
the (n-1) adjacent-pair answers. Exactly (n-1) reduction rounds follow.
Each round scans 260 candidate slots and looks up two neighbors. A mask keeps
the tokens and cache intact on a round with no merge. The number of full
merge-table traversals is therefore exactly (3(n-1)), including when no
pair matches. Scratch compaction and result copying visit positions bounded
by the supplied buffer capacities. A capacity error preserves the caller's
output. The temporary neighbor cache occupies 2,088 bytes and is cleared
before returning.

Run `bash verify_byte_tokenizer.sh EXPORTS --bpe-tables` and
`python3 check_bpe_tables_native.py CLIENT HELPER PREVIOUS_HELPER`. Verus
proves the BPE result against the existing Qwen model, including rank ties,
output tails and capacity errors. The native checks bind both linked tables,
the recursive traversal, the cached round loop and the request encoder.

Work still depends on the number and sizes of plain pieces. In six timed
helper launches per prompt after warmup, median times for 64 ASCII letters
(all `a`) and 64 ASCII digits (all `1`) were 249.1 ms and 49.8 ms here.
The preceding segment-schedule helper took 8.3 ms on each. These measurements
include process startup and formatting. They give no worst-case host timing
bound.
[Table proof](bpe_tables.rs) · [Neighbor cache proof](bpe_neighbors.rs) · [Native checks](check_bpe_tables_native.py)

### Record-wide BPE table workload

Stage with `--contiguous-request --record-bpe`. The bounded encoder for
composed scalars reads all 256 byte-token entries for each of the
261 physical bytes and prepares all 260 adjacent-pair answers. A piece
starting at a private offset recovers its prepared values with a full row
scan. The substring lemma ties those values to the same initial tokens and
pair answers used by the Qwen BPE model.

One cache and one counter are shared across the record. Each real reduction
round spends one of the 260 counter units. After any ordinary return from
tokenization, including output or scratch capacity errors, the encoder spends
the remainder in the same compiled routine with a logical one-token piece.
Verus proves that each call decrements the counter exactly once and that the
one-token round preserves scratch. The encoder then clears the cache and
prepared rows. Each round looks up both neighbors. If emitting the composed
scalars overflows the byte buffer, an empty logical view goes through the
same workload before the original error is returned. Thus every ordinary
return from this entry point visits 780 complete merge trees in the same order,
for 118,081,860 merge-record visits, regardless of the number of plain pieces.
The claim covers relative architectural table addresses through completion.
An earlier decomposition failure or a host stop can prevent completion.

Run `bash verify_byte_tokenizer.sh EXPORTS --record-bpe` and
`python3 check_bpe_tables_native.py --record-bpe CLIENT HELPER PREVIOUS_HELPER`.
The latter checks both pinned x86-64 images, including the table roots,
round debit, ordinary-return handoff and cleanup loop. Removing the debit
violates the verified step contract. A fresh staged checkout and empty Cargo
target directory reproduced both pinned hashes. To reproduce the build,
stage the shared source with `stage_shared_client.py SOURCE GENUINE
--contiguous-request --record-bpe`. Use the container, mount paths and
Cargo environment from the [static client build](../padded-x86-nitro/build_native_client.sh)
with that source at `/build/source` and add `--bin mailbox-encode` to
the Cargo command. The reference helper is the preceding aligned encoder
pinned by `compare_encoder`.

On this host, six timed launches per 64-byte prompt, after warmup on one
CPU, gave medians of 837.1 ms for repeated `a` and 837.9 ms for repeated
`1` (rounded to 0.1 ms). The preceding per-piece profile took 250.4 ms and
50.2 ms in the same interleaved run. These are local whole-helper samples.
Piece-length calculations, prepared-row gathers, output access, and the
placement of real rounds relative to other operations still depend on
input. Wall-clock and shared-resource observations remain open.
[Record proof](record_bpe.rs) · [Native checks](check_bpe_tables_native.py)

### Reaching the BPE schedule from a bounded formatted prompt

For every valid UTF-8 prompt of at most 64 bytes, Verus proves that
decomposition of the exact chat template succeeds with a capacity of 165
scalars and produces at most 261 decomposed UTF-8 bytes. The proof counts
twice the number of scalars, so an odd-width input never loses half a slot
to rounding. Each of the 69 ASCII template bytes contributes two units.
The prompt contributes at most three units per byte. Ordering preserves
the number of parts, giving a maximum of (138 + 192) / 2 = 165.
The verified row checker establishes the count and byte expansion premises
on the enrolled decomposition table. Missing keys and algorithmic Hangul
are covered separately. Lowering the claimed capacity to 164 fails the
proof. A 64-byte prompt of 32 copies of U+0390 attains the maximum.

The ordering proof consumes four candidates per physical template byte.
Given the decoded scalars' decomposition parts in those groups and their
correct combining classes, it proves that every insertion fits and the
final buffer represents canonical ordered decomposition. No individual
insertion requires a separate capacity premise. The record-profile native
checker now also checks the ordering loops, the ordinary error tag and
the successful handoff from ordering through composition to the BPE
encoder in both pinned images. It compares the maximum-expansion witness
with the aligned encoder. This extends the completed relative BPE-table
address result to valid bounded formatted inputs on that path. For example,
compare the one-byte inputs 0x61 and 0xff at a completed local read. The
latter takes the checked UTF-8 rejection exit before any BPE lookup. The
two completed BPE-address traces have disjoint support, giving distance 1
for this valid-versus-malformed comparison. A real-versus-simulator claim
also depends on the allowed disclosure and observer access. A host stop
can expose progress inside any stage.
[Capacity theorem](prompt_admission.rs) · [Ordering fold](check_fixed_order.rs) · [Binary checks](check_bpe_tables_native.py)

### Padded rejection at the bounded reader

The `--pad-rejections` profile covers every byte string that reaches the
local reader at EOF with length 0 through 64. A full validation pass
selects the original length for valid UTF-8 and zero for malformed UTF-8.
Both outcomes use the same template allocation and call the existing
formatter and encoder once. The second validation in the formatter always
succeeds on the selected prefix. After encoding, the client masks all 261
token IDs. It preserves the encoder result on valid input and clears every
ID and returns the original invalid-token error on malformed input. The
empty cover prompt never becomes a request or an answer for rejected input.

Verus proves selection, successful construction of the selected template,
and the result and ID-mask contracts. Substituting the original length on
rejection fails verification. The admitted-template and record-wide BPE
theorems then give exactly 261 byte-token scans and 780 merge-tree
traversals on each completed invocation. The distinguishing advantage
for the ordered relative BPE-table addresses through completion is zero,
including for the pair 0x61 and 0xff. A read error or a 65th input byte
can still end the read before this entry point.

The genuine client and private owner helper use the padded reader. The
cover client asks the owner to prepare the private input, encodes its
fixed public prompt, then reads the owner's decision. It checks both
results before constructing a cover request. Preparing the public prompt
can overlap private encoding. The relative execution rates, the owner's
decision time, and the observation made by a host stopping either process
remain open.

Stage with `stage_shared_client.py SOURCE GENUINE --contiguous-request
--pad-rejections`. Build both executables as in the record-wide profile.
Run `verify_direct_input.sh EXPORTS --pad-rejections` and
`check_bpe_tables_native.py --pad-rejections CLIENT HELPER PREVIOUS_HELPER`.
The native checker resolves the caller in each role, the validation-to-BPE
path, the masking of all 1,044 ID bytes and the cover decision check.
Two independent clean builds produced byte-identical client and helper
executables. The helper controls compare accepted records and rejected zero envelopes
with the aligned reference, including invalid bytes at either end of a
64-byte prompt.

For six timed helper launches per input after warmup on one CPU, median
times for 0x61 and 0xff were 837.4 ms and 837.9 ms. The preceding record
profile took 838.3 ms and 1.4 ms in the same interleaved run.
These measurements describe local cost. The unconditional advantage upper
bound for the full application remains 1.
[Reader and result mask](rejection_padding.rs) · [Constructor proof](in_place_read_proof.rs) · [Binary checks](check_bpe_tables_native.py)

In a paired non-debug Nitro run, both roles consumed the sole input byte
0xff, verified the signed service offer, reached public EOF after the
handshake, and sent no application request. Neither issued a work grant or
delivered an answer. Both supervisors confirmed retirement and observed
worker exit. From the last handshake frame to EOF, the collector measured
1,000.562 ms on the cover path and 1,000.612 ms on the genuine path. In a
preliminary run that waited for the owner before encoding the public
prompt, those intervals were 1,668.074 ms and 1,000.668 ms. The new order
removes a serial dependency. The two runs do not bound delays under
contention or adaptive suspension. Replay the final captures by adding
`--malformed-pair padded-malformed-cover-fixture padded-malformed-genuine-fixture VERIFIER`
to the native check.
[Cover capture](padded-malformed-cover-fixture/owner.json) · [Genuine capture](padded-malformed-genuine-fixture/owner.json)

### Preparing the genuine reservation's public request before the grant

In the padded-rejection profile, the genuine supervisor prepares its reserved
worker's public `hello` request before it announces readiness. The cover
owner prepares the private worker request before it issues the authenticated
application request. In both cases the host still chooses whether and when to
grant. The simulator sees each public grant event at the host's observation
point. A positive local read authorizes one nonblocking datagram send. The
worker can enter evaluation only by receiving the whole request. A refusal,
control EOF or previously observed worker exit suppresses the send. A full
queue can still reject it after a positive local read.

`verify_producer.sh` builds a Verus-checked recognizer for the canonical
`hello` envelope under the enrolled tokenizer and wire model. It feeds the
supervisor's actual 1,052 bytes to the recognizer and checks mutations in
the tag, count, token and padding. The native padded-rejection check also
compares all 1,052 bytes against the current and preceding enrolled helper.
This removes an encoder process launch and wait between the genuine owner's
grant read and datagram send. The prepared bytes are independent of the
recipient's prompt. Scheduler delay, kernel acceptance, queue contention
and worker wake can still affect the joint stopped history.
[Supervisor](mailbox_shadow.py) · [Canonical-envelope check](prepared_input.rs) ·
[Socket controls](check_trusted_mailbox_epoch.py)

Two accepted non-debug Nitro epochs used the preloaded 13-byte input
`Привет!`, a two-token budget and a 210-second checkpoint. Both returned
`Прив` with notification `01`. Replay validates both signed offers, the
receipt hashes and the owner and collector records. The relay's public
grant record and its simulator prefix agree in each capture.

| Observed interval | Cover | Genuine |
| --- | ---: | ---: |
| Owner reads grant to local mailbox send return | 110.819 µs | 99.005 µs |
| Relay forwards request to forwarding response | 180.997723 s | 180.997722 s |
| Relay issues retirement to supervisor observing exit | 60.091 ms | 97.146 ms |

Each column is one epoch. The first and last rows include local supervisor
samples. They do not identify the instant of kernel publication or exit.
The public request-to-response interval includes the service's public
response timing gate. Its agreement here supplies no worst-case timing law.

From this directory, add
`--accepted-pair padded-accepted-cover-fixture padded-accepted-genuine-fixture VERIFIER`
to `check_bpe_tables_native.py --pad-rejections CLIENT HELPER PREVIOUS_HELPER`.
[Cover grant and delivery](padded-accepted-cover-fixture/owner.json) ·
[Genuine reservation](padded-accepted-genuine-fixture/shadow.json) ·
[Genuine delivery](padded-accepted-genuine-fixture/summary.json)

### Scratch and neighbor-cache addresses inside the BPE merge rounds

For the bounded padded-rejection reader, the real and padding rounds use
the same compiled routine and the same 261-word physical scratch capacity.
Its logical token count, selected merge position, rank and decision to
apply the merge can all differ. The two enrolled x86-64 images execute the
following accesses in order within each round. The counts include each
32-bit load or store to these two arrays once.

| Compiled operation | Neighbor-cache words | Scratch words |
| --- | ---: | ---: |
| Choose a merge | Read 520 | |
| Gather the two neighbors | | Read 261 |
| Update the cache | Read 522 and write 520 | |
| Compact the tokens | | Read 520 and write 260 |

The update first reads row zero. For each of 260 rows it then reads both
words of the next row and writes both words of the current row. Compaction
reads the current and next token and writes the current token in each
iteration. The binary check follows the physical capacity through the
round calls and checks the array operands, cursor assignments and loop
bounds. Four negative controls in each decoded image changed a cache
read index, a cache cursor successor, a scratch read index, or the
physical capacity passed to neighbor selection. The checker rejected all
four changes.

Across 260 completed rounds this gives exactly 676,780 accesses in one
fixed sequence of array identities, relative word indices and directions.
For a host stopping after any of these accesses, the observed sequence is
the prefix of that length. Verus checks both directions of the observation
map even with arbitrary additional observations. Thus the total variation
distance for the stopped sequence *together with* those observations is
exactly the distance for the completed-access count together with those
same observations. At a common count, the address prefix adds zero
advantage. A timer can produce different counts in the two roles.

These statements concern accesses inside the merge rounds. Piece
initialization, result copies, absolute placement, physical memory
traffic and the rest of the execution still contribute to the application
view. Reproduce with the padded native check above and the
`tokenizer_layout.rs` invocation in `verify_producer.sh`.
[Native workspace check](check_bpe_workspace.py) · [Stopped-prefix proof](tokenizer_layout.rs)

### Workspace addresses during BPE initialization

The bounded encoder first fills 261 prepared rows and computes their
adjacent-pair answers. The relative workspace trace of this preparation
has exactly 1,564 accesses for every completed bounded read that reaches
the encoder. It has 261 raw-byte loads, two stores per row, one initial
row load and three row accesses per adjacent pair. A 64-bit load or store
counts as one access with its actual width.

The next stage initializes scratch and neighbor-cache entries for each
plain piece processed by BPE. For each initialized byte, the compiled
gather makes 522 row loads in fixed order. The scratch store and cache
store that follow use the byte's index **within its piece**. That index
restarts at zero for each nonempty piece. Verus proves that two completed
traces agree exactly when their sequences of initialized, nonempty piece
lengths agree. The proof covers the relative workspace operands of the
preparation and piece initialization loops. Table, stack, result-copy and
merge-round accesses are outside this projection.

At a stop, let *n* count accesses in this projection. The first 1,564
accesses are fixed. Of the subsequent 524-access groups, each exposes its
piece-local index on access 523, at the scratch store. Verus proves that
two prefixes agree exactly when their counts and all indices exposed so
far agree. This includes a stop between the scratch and cache stores.
Moving the modeled disclosure to the following cache store fails verification.
Consequently an observer of this projection can see segmentation even at
a common total byte count. Padding only the number of gathers would leave
the destination indices observable.

This is a property of the local encoder. Whether a relay can observe
these addresses or their effects depends on the deployment. No piece
length is part of the permitted V3 disclosure. The full proof must
therefore hide these accesses from the host, bound their observable
effects, or change the destinations to follow a public schedule.
[Native loops](check_bpe_workspace.py) · [Completed and stopped trace proofs](tokenizer_layout.rs)

### Fixed initialization writes across all BPE pieces

Stage the bounded client with `--contiguous-request --fixed-initialization`.
This profile retains padded rejection and the 260 merge rounds. Each plain
byte now gathers its prepared row, reads and writes each scratch position,
and reads and writes each neighbor-cache position. Only the matching
destination changes. Padding selects destination 261, beyond the last
position, and preserves both arrays. A shared counter starts at 261.
Every initialization call spends one unit. On ordinary return from the
piece driver, including a capacity error, the caller spends the remaining
units through the same compiled routine. Valid input, bounded malformed
input and added tokens use the same record budget.

At the enrolled physical scratch capacity of 261 words, the initialization
workspace projection is now fixed:

| Phase | Relative array accesses |
| --- | ---: |
| Prepare the record | 1,564 |
| Gather 261 rows for one byte | 522 |
| Read and write 261 scratch words for one byte | 522 |
| Read and write 261 cache entries for one byte | 522 |
| Whole record, including preparation and all 261 byte calls | **410,290** |

Entries count retired memory operands with their native widths. The cache
sweep uses an eight-byte load and store per entry. The count excludes
stack traffic, scalar counter updates, and table, merge-round and output
operands. In this projection the completed address trace has zero distance
for any two bounded reads that reach the workload and complete. At an
adaptive stop its length determines the entire prefix. Thus, given the
count, the destination addresses add zero advantage. The preceding profile
also revealed the indices within each piece at the same count.

The Verus tokenizer check covers arbitrary supplied scratch and output
capacities and preserves the Qwen token/error contract. The native checker
confirms the strides, load and store widths, loop bounds, shared counter
and use of one initialization routine for live and padding calls in both
release binaries. Removing the counter debit fails the verified postcondition.
Two independent builds reproduced both pinned hashes. The control-flow check requires every ordinary return
from the composed encoder to pass through both padding routines.
Run `bash verify_byte_tokenizer.sh EXPORTS --fixed-initialization` and
`python3 check_bpe_tables_native.py --fixed-initialization CLIENT HELPER PREVIOUS_HELPER`
with the aligned reference helper. Build using the command for the
record-wide BPE profile with the new stage flag.

The piece driver still alternates initialization and merge rounds according
to piece lengths. An observer able to tell which routine is running, or
to stop on time and count its accesses, has a richer view. The same applies
to output copies and shared-resource effects. The full-application advantage
upper bound remains 1. [Verified initializer](bpe_initialization.rs) ·
[Native checks](check_bpe_workspace.py) · [Stopped projection](tokenizer_layout.rs)

Four non-debug Nitro epochs exercised these binaries. Both accepted
`Привет!` epochs delivered `Прив` with notification `01`. The two
signed offers contained 4,670 bytes for cover and 4,671 for genuine.
Request forwarding to response forwarding took 180.997731 s and
180.997716 s, respectively. Both epochs with the single malformed byte
0xff reached EOF after the handshake and sent no application request.
All four runs verified the signed offer and completed retirement. These
samples do not establish a timing or offer-length distribution.

Replay by adding both `--accepted-pair fixed-init-accepted-cover-fixture
fixed-init-accepted-genuine-fixture VERIFIER` and `--malformed-pair
fixed-init-malformed-cover-fixture fixed-init-malformed-genuine-fixture
VERIFIER` to the native check. [Cover delivery](fixed-init-accepted-cover-fixture/owner.json) ·
[Genuine delivery](fixed-init-accepted-genuine-fixture/summary.json) ·
[Cover rejection](fixed-init-malformed-cover-fixture/owner.json) ·
[Genuine rejection](fixed-init-malformed-genuine-fixture/owner.json)

### Paired BPE initialization and merge

The opt-in `--paired-bpe` profile uses one compiled routine for genuine
and padding operations on the 64-byte padded-rejection path. Each call
initializes first and merges second. During initialization a logical length
of one makes the merge preserve the workspace. During a merge an
out-of-range destination makes initialization preserve the workspace.
Each completed read spends 261 initialization credits and 260 merge
credits, including any credits drained after an error. This gives 521
pairs independent of piece boundaries. Verus verifies the pair's token
and cache postconditions. Forcing the merge length to one on every call
fails verification. [Pair implementation](paired_bpe.rs)

The workspace projection labels initialization and merge accesses and uses
relative addresses. Preparation contributes 1,564 accesses. Each pair
adds 1,566 initialization and 2,603 merge accesses, for 2,173,613 total.
Two completed traces in this projection coincide. A stopped trace is the
unique prefix indexed by its access count. Table traversal is audited
separately. The outer driver still has input-dependent call sites and
output copies, and host scheduling determines how far execution has
progressed when an observer stops. Shared-resource effects, transport
outcomes and actual teardown remain in the full application experiment.
[Stopped-prefix theorem](tokenizer_layout.rs) · [Native audit](check_bpe_workspace.py)

Use `bash verify_byte_tokenizer.sh EXPORTS --paired-bpe` for verification
and the reference tokenizer comparisons. Build using the command for the
record-wide BPE profile with the new shared-client stage flag. Run
`check_bpe_tables_native.py --paired-bpe CLIENT ENCODER REFERENCE_ENCODER`
on the resulting pinned binaries. The checks cover both halves of the
pair, the two credit drains and the finalizer on normal returns.
[Native replay driver](check_bpe_tables_native.py)

In the pinned x86-64 binaries, preparation runs 3,897,583,030 architectural
instructions and one pair runs 30,025,167, including called routines.
A completed read therefore executes 19,540,695,037 instructions inside
these bodies. The audit counts decoded instructions along the checked loop
bounds and sums the two child visits at each nonempty merge-table node.
The total excludes call sites outside these bodies and all other code.

The whole encoder has a measurably different count across inputs. Four
exec-to-exit samples per input on logical CPU 62, using a per-thread Linux
user-mode instructions event with equal enabled and running times, gave
these ranges. The two valid prompts have the same public byte length.

| Input | Minimum instructions | Maximum instructions |
| --- | ---: | ---: |
| 64 ASCII letters `a` | 19,639,697,404 | 19,639,697,639 |
| 64 ASCII digits `1` | 19,646,100,226 | 19,646,100,456 |
| One malformed byte `ff` | 19,639,594,558 | 19,639,594,749 |

Run `python3 measure_paired_encoder.py HELPER CORE` on Linux x86-64 with
the hardware instructions event available. A separate four-run timing
comparison gave paired medians of 1.305, 1.306 and 1.305 seconds on these
inputs, respectively. The fixed-initialization medians were 0.836, 0.837
and 0.835 seconds. These local samples give neither a worst-case elapsed
time nor an advantage estimate for the deployed application.
[Counter harness](measure_paired_encoder.py) · [Raw readings](paired-encoder-instructions.jsonl)

For an exact architectural count at ordinary completion, Verus checks both
directions of the reduction. Adding 19,540,695,037 to the outside count
reproduces any whole-count test. Subtracting it from the whole count
reproduces any outside-count test. Both transformations preserve arbitrary
jointly observed host history. Thus this fixed work gives exactly the
same distinguishing advantage for that count as the remaining code alone.
A counter sampled while a call is still running falls outside this theorem.
[Completed counter theorem](tokenizer_layout.rs)

Both accepted non-debug Nitro epochs used the public host grant, verified
the signed offer and receipt, and delivered `Прив` for `Привет!` with
notification `01`. Both offers were 4,671 bytes. From forwarded request
to the observed grant return, the cover run took 46,185 ns and the genuine
run took 53,092 ns. From the retirement write to observed worker exit,
the runs took 70.06 ms and 60.34 ms. These intervals remain observable even
when the grant choice is coupled. Replay using `--accepted-pair
paired-bpe-accepted-cover-fixture paired-bpe-accepted-genuine-fixture VERIFIER`.
[Cover](paired-bpe-accepted-cover-fixture/owner.json) · [Genuine](paired-bpe-accepted-genuine-fixture/summary.json)

Two additional signed epochs supplied one malformed byte, `ff`. Both roles
reached EOF after the handshake, sent no application request, issued no
grant and confirmed retirement. The last handshake frame preceded EOF by
1.304 seconds in cover and 1.308 seconds in genuine. Replay with
`--malformed-pair paired-bpe-malformed-cover-fixture
paired-bpe-malformed-genuine-fixture VERIFIER`.
[Cover](paired-bpe-malformed-cover-fixture/owner.json) · [Genuine](paired-bpe-malformed-genuine-fixture/owner.json)

A per-process entry counter located most of the observed difference in
the Qwen piece-length routine. In each of two runs per input, the complete
encoder called it 8 times for the letters, 71 times for the digits and 7
times for the malformed byte. The response digests matched the
uninstrumented runs. Both pinned binaries execute exactly 97,990
architectural instructions per call, including three gathers and four scans
of 261 rows. Thus the 63 additional calls account for 6,173,370 instructions
of the measured digit-minus-letter gap. Subtracting those calls leaves
229,217 to 229,682 instructions across the recorded extrema. A
record-wide piece budget would address the identified call-count term.
These examples place no worst-case bound on the rest of the encoder.
Run the counter harness with `--piece-calls` on Linux with permission to
open a uprobe on the helper. [Entry counts](paired-encoder-piece-calls.jsonl) ·
[Native instruction audit](check_fixed_piece_native.py)

### Record-wide budget for piece traversal

The `--piece-budget` profile extends paired BPE. It gives the piece-length
routine 261 credits for each composed encoding. Every live call spends
one credit. After the driver returns, including on a capacity error, the
finalizer spends the remainder on the same routine using the original
record's row allocation. The routine can traverse an empty view during
padding. The existing nonempty piece contract and token/error contract
verify. Dropping the debit fails the Verus postcondition.

Each call visits the 261-row allocation seven times in order. The three
gathers and four scans give **476,847 row visits** per completed encoding.
Counting instructions in the two pinned x86-64 binaries gives 97,994 per
call including descendants, or **25,576,434 instructions** in these calls.
The native check locates the shared credit, the ordinary and padding call
sites, and the finalizer on the path to every ordinary return. At a stop
the row projection is determined by its progress. Timing, surrounding
work, and interleaving with BPE are outside that projection.
[Source staging](stage_byte_tokenizer.py) · [Projection](tokenizer_layout.rs) ·
[Native audit and client/encoder pins](check_fixed_piece_native.py)

Two entry-counter runs per input each counted 261 calls for 64 letters,
64 digits and one malformed byte. Four whole-process instruction samples
per input gave the following extrema. Response digests matched the prior
profile in each case.

| Input | Minimum user instructions | Maximum user instructions |
| --- | ---: | ---: |
| 64 ASCII letters `a` | 20,650,023,452 | 20,650,023,660 |
| 64 ASCII digits `1` | 20,650,254,004 | 20,650,254,235 |
| One malformed byte `ff` | 20,650,018,069 | 20,650,018,242 |

The measured digit-minus-letter difference fell from about 6.40 million
to 230,344–230,783 instructions. The new binary's total instruction count
increased on all three inputs. Padding just this one routine leaves the
outer driver and other compiler-generated code in the observed total.
The remaining sample difference has no worst-case interpretation.
[Whole-process readings](piece-budget-instructions.jsonl) · [Entry counts](piece-budget-calls.jsonl)

Run `verify_byte_tokenizer.sh EXPORTS --piece-budget`. Stage with
`stage_shared_client.py SOURCE GENUINE --contiguous-request --piece-budget`
and use the record-wide BPE build command. Run
`check_fixed_piece_native.py --piece-budget CLIENT ENCODER REFERENCE_ENCODER`.
The same counter harness accepts the pinned encoder for this profile.

#### Output-copy work remaining after piece padding

Both native binaries copy each successful BPE piece through a routine
that scans the available output suffix. For a scan of `r > 0` words
the routine executes exactly `18 + 16r` instructions; an empty scan
executes 8. The audit checks the length clamp and all 262 possible loop
bounds. In a 261-word output buffer, each completed nonempty piece uses
at least one word and a copy that fails capacity ends encoding. For a
sequence of at most 261 such calls with strictly decreasing remaining
suffix lengths, Verus bounds the total at 34,191 word iterations and
551,754 instructions. This is a bound on that routine's work. Its
addresses and progress can still depend on the prompt.
[Suffix bound](tokenizer_layout.rs) · [Native cost check](check_fixed_piece_native.py)

Two counter runs for each fixture gave the following results. All observed
calls had a nonempty suffix. Each row counts one completed pass through the
loop body, which reads both the old output word and the scratch word and
writes the selected output word.

| Input | Output-copy calls | Word iterations |
| --- | ---: | ---: |
| 64 letters | 8 | 2,005 |
| 64 digits | 71 | 15,963 |
| Malformed byte | 7 | 1,787 |

For the two equal-length valid inputs this accounts for 224,462 of the
230,344–230,783 additional instructions. The difference attributed to the
rest of the helper on these samples is 5,882–6,321 instructions. The
driver still selects the output suffix by private token count. Run the
measurement harness separately with `--output-calls`, `--output-nonempty`
and `--output-rows` to reproduce the decomposition.
[Raw copy counters](piece-budget-output-copy.jsonl)

### Fixed output addresses for token copies

The `--full-output` profile stages a full-array writer in the 261-word
scratch and output path. Each emitted BPE token or literal added token
spends one credit. One call reads all 261 scratch words, then reads and
writes all 261 output words. Masks select a scratch token or literal and
a destination. An out-of-range destination preserves the entire output.
A piece exceeding the remaining capacity returns the original capacity
error and preserves earlier output. The finalizer spends unused credits
through the same routine, including after a tokenizer error. The fixed
arrays are copied back and cleared before release. Other buffer capacities
use the previously verified encoder.

The source proof checks the BPE result, both encoding loops, preservation
of emitted prefixes, and all credit debits. The resulting projection has
204,363 typed relative array accesses for a completed encoding. At an
adaptive stop the projection is reproduced by the number of accesses
reached so far. The outer loops still place these transfers between
different pieces and BPE steps according to private input. The theorem
covers only the two arrays during transfer.
[Writer](fixed_token_copy.rs) · [Stopped prefix](tokenizer_layout.rs) ·
[Staged encoder](stage_byte_tokenizer.py)

Use `verify_byte_tokenizer.sh EXPORTS --full-output` and stage the client
with `stage_shared_client.py SOURCE GENUINE --contiguous-request --full-output`.
The producer verifier also compiles the independent writer at optimization
level 3 and checks its x86 body. [Standalone native check](check_fixed_token_copy.py)

In both release binaries the transfer has the exact standalone x86 body.
The two conditional jumps use public loop counters. All three call sites
use that same body for BPE tokens, added tokens and padding. Run
`check_fixed_token_copy.py CLIENT --profile client` and
`check_fixed_token_copy.py ENCODER --profile encoder` to check the pins
and calls. The source check verified 167 obligations and matched the
reference tokens and capacity errors. Both release builds reproduced the
same hashes.

The encoder retired 20,649,011,766–20,649,012,194 user instructions for
64 letters and 20,649,016,011–20,649,016,378 for 64 digits across four
exec-to-exit measurements each. The observed gap fell from roughly 230,000
to **3,817–4,612 instructions**. Two separate entry-counter runs per input
counted 261 transfers for both valid inputs and one malformed byte, with
response digests matching the prior profile. Reproduce the entry count
with `measure_paired_encoder.py ENCODER CORE --transfers`.
[Process measurements](full-output-instructions.jsonl) · [Transfer counts](full-output-transfers.jsonl)

Both malformed Nitro epochs verified their signed offers, sent no application
request or grant and confirmed retirement. [Cover rejection](full-output-malformed-cover-fixture/owner.json) ·
[Genuine rejection](full-output-malformed-genuine-fixture/owner.json)

Both accepted full-output Nitro captures delivered `Прив` for `Привет!`
with notification `01`, a matched receipt, public grant and confirmed
retirement. The signed offers were 4,670 bytes in cover and 4,671 bytes
in genuine. [Cover delivery](full-output-accepted-cover-fixture/owner.json) ·
[Genuine delivery](full-output-accepted-genuine-fixture/summary.json)

For a stop at a known retired instruction inside the fixed transfer, the
Verus model computes the precise number of scratch and output accesses
already retired. The native check exercises every instruction prefix of the
7,056-instruction routine in both release binaries. A stop on time still
requires a law for the instruction position reached.
[Prefix proof](tokenizer_layout.rs) · [Native check](check_fixed_token_copy.py)

### A single merge schedule across piece boundaries

For a record containing at most 261 starting tokens, 260 global rounds
suffice to reproduce the pinned Qwen reduction of every piece, in order.
At each round only pairs within the same piece qualify. Select the
lowest rank over all qualifying pairs, breaking ties by physical order.
Apply that merge, or leave the record untouched when none qualifies.
A live round decreases the total token count by one and preserves every
piece's final Qwen reduction. Empty pieces and singleton added tokens are
unchanged. The proof uses the actual merge table, sentinel rule, leftmost
tie rule and recursive BPE model. It assumes the supplied piece boundaries
are correct.

A flat table can implement selection with one row per starting token. The
last row of each piece and unused rows supply no candidate. Verus proves
that a fixed 261-row scan selects the same group, pair and replacement token
as the global rule. This theorem establishes the shared schedule's semantics.
The full-output client still runs separate piece reductions.
[Record-wide theorem and executable selector](record_piece_merges.rs)

The standalone record reducer now executes those rounds on a fixed array of
261 token/group slots and one lookahead sentinel. It prepares all 261
adjacent-pair cache entries. Each of 260 rounds scans the ranks, compacts
the full array, gathers three neighbors, performs two complete merge-table
lookups, and refreshes the cache in public index order. Only the two edges
next to a merge can have new answers. An idle round still executes them
both. This gives 781 whole merge-table traversals regardless of the piece
layout. No row from the next piece can be merged across its boundary.

Verus checks that the final 262 slots encode the independent Qwen reductions
with their original piece labels and canonical padding. The concrete
table implementation verifies with the same table traversal as the
staged client. Omitting the internal-edge check fails verification.
The executable matched all slots for an empty record, repeated pieces
with empty boundaries, a full 261-byte piece and 261 singletons.
The native audit checks phase order, table-call targets, backedges and
loop bounds in this standalone executable. Run
`bash verify_record_piece_merges.sh EXPORTS`.
[Concrete controls](check_record_piece_merges.rs) · [Native schedule audit](check_record_rounds_native.py)

To replace the deployed per-piece driver, request preparation still needs
to form the initial token/group slots from the actual segmentation, then
serialize the reduced slots with the existing error and capacity behavior.
The signed full-output fixtures exercise the preceding per-piece driver.

The record theorem also defines the partition directly from Qwen's
`added_model`, `next_added` and `piece_model` on normalized bytes. For up
to 261 bytes with sufficient output capacity it proves agreement with
`encode_tokens`, including invalid-boundary errors. The fixed serializer
writes every word and counts occupancy by group label, so a genuine token
ID of zero is retained. Given storage representing that partition,
`encode_partition` returns the exact encoded prefix and zeroes all
unused output words. [Partition and serialization theorem](record_piece_merges.rs)

### Record-wide reduction in the request client

Stage with `stage_shared_client.py SOURCE GENUINE --contiguous-request --record-merges`.
Run `verify_byte_tokenizer.sh EXPORTS --record-merges` to check the integrated
source and compare byte boundaries, piece lengths, tokens and capacity errors
against the string tokenizer. The 261-byte, 261-output request path builds
its labeled slots from the segment schedule and verified Qwen piece lengths,
reduces all pieces together, and writes the full output array. Its contract
identifies the occupied prefix with the Qwen token sequence and requires zero
in every remaining word. Other public buffer capacities use the earlier path.

Packing consumes 261 token-slot store operations and 261 piece-length credits,
including padding. Each store scans the raw buffer, the byte-token table and
the slot array. The packing code can still interleave scans and stores according
to the input. Equal aggregate work does not establish equal observed timing,
memory traces, or progress under an adaptive host stop.
[Integrated segmenter and theorem](record_segmenter.rs)

The two pinned release binaries route the 261-word request through the same
compiled reducer. Its control flow and effective addresses agree across
inputs when execution starts with the same code layout, disjoint workspace
bases, valid capacities and stack layout under the x86-64 calling convention.
The native checker propagates equality through registers, flags and stack
spills, intersects facts at control-flow joins, and checks every reachable
ordinary branch and data address in the reducer and its callees. It treats
token values as private. Two negative controls change a gather address or
loop comparison to depend on a token position. Both fail the audit.

The reducer executes **12,306,838,201 architectural instructions** on an
ordinary completion. This includes 781 whole merge-table traversals. The
261 packing stores add 3,061,008 instructions, and the serializer adds
1,381. At equal instruction progress inside one such invocation, its
instruction and data-address prefix agrees. The caller's arrival time,
calling site, stack placement, interrupts, cache effects and other host
observations remain separate obligations. Run
`python3 check_record_request_native.py CLIENT ENCODER`.
[Native schedule and counts](check_record_request_native.py) ·
[Register and stack analysis](check_record_address_flow.py)

Four whole-process measurements on CPU 62 put the integrated encoder near
12.431 billion retired user instructions per invocation, down from 20.649
billion in the full-output profile. Within each repetition the 64-digit
input retired 2,850–3,084 more instructions than the 64-letter input.
Separate entry probes recorded 260 global rounds and 261 packing stores for
both inputs and malformed UTF-8. These measurements apply to the sampled
runs. [Instruction counts](record-merges-instructions.jsonl) ·
[Round probes](record-merges-global-rounds.jsonl) ·
[Packing probes](record-merges-packed-tokens.jsonl)

### One packing cycle per physical byte

The `--ordered-packing` profile visits positions 0 through 260. At each
position the tokenizer reads the corresponding segment-schedule row, calls
the piece-length kernel, then calls the slot-store kernel. For a multi-byte
added token the first store emits its token ID and the remaining stores
preserve the output. Plain pieces emit one byte token per store. Padding
completes the same three calls in the same order through position 260.

Verus checks this order on the actual calls with an erased cursor. The row
reader accepts step `3*i`, the piece scan takes the next step, and the store
completes the cycle. The request path finishes at step 783 with the same
Qwen partition and zero-padded token array. Swapping the row read and piece
scan in the padding loop fails both preconditions. This proves equality of
the sequence of these kernel events for all bounded inputs and its prefix
at matched event progress. Branches between calls, time spent before a
given event, and observations from other processes still need coverage.

Use `verify_byte_tokenizer.sh EXPORTS --ordered-packing` for verification
and reference-tokenizer regressions. Stage the shared client with
`--contiguous-request --ordered-packing`. [Kernel order and token proof](ordered_record_pack.rs)

Two independently staged builds reproduced the ordered client and encoder
pins. The ELF audit locates the packing call before the global reduction
and serializer and verifies the same ordinary reduction path in both
images. The release encoder matched the reference request corpus.
On CPU 62, per-thread Linux uprobes recorded all 783 kernel entries in
order for letters, digits, an added-token literal, a Cyrillic prompt and
malformed input. The checker rejects lost records, multiplexed counters
and ambiguous timestamps. The measured digit-minus-letter difference
was 2,285–2,640 retired user instructions over four repetitions. These
figures describe the whole encoder process on those inputs.

Run `check_record_request_native.py CLIENT ENCODER --ordered-packing`
and `check_ordered_pack_events.py ENCODER CPU`. The second check uses
Linux perf sampling privileges. [Chronological samples](ordered-pack-events.jsonl) ·
[Sampling code](check_ordered_pack_events.py) · [Process measurements](ordered-pack-instructions.jsonl)

### Keeping every host observation during a reducer stop

For a recognized invocation with an observed common layout, the native
audit determines its instruction and data-address row at each position.
The stopped-view theorem replaces a run of these rows between two
observations with the number of rows in that run. It preserves each
interleaved observation verbatim, including timestamps, scheduler actions,
transport results and the final stop. Reconstruction works for empty
intervals, unequal progress across arms and a stop inside any interval.

For any two finite weighted execution laws satisfying that schedule,
every test on the original view has exactly the same acceptance mass on
each arm as a test on the counts and remaining observations, and conversely.
Thus both views have exactly the same optimal advantage. Counts here describe
facts recoverable from the observed row history. An observer with less access
can be upper-bounded by this richer view. No new progress information is
supplied to the simulator. To instantiate the application bound, the
simulator must still produce the joint law of the *actual counts reached*
and the other observations at every permitted cut.
[Stopped-view equivalence](record_stopped_view.rs)

The online theorem instantiates this reduction in the original joint
application game. At each reached round a host can choose its next action
from the expanded public prefix, while the environment also retains its
addressed replies. Induction over each independently chosen tape covers
early stops, empty intervals and different tape lengths. A compact ideal
simulator can expand each publication from its own cumulative public
progress, the current count and its permitted observations. Its proposal
interface and the functionality's addressed deliveries are preserved.

For an independently defined real world the premise applies only to
machine rows actually reached on its original execution. All other
observations pass through as supplied. Verus proves that erasing the
expanded view recovers the compact game on each arm and that grouping
weighted histories gives the same total variation in both representations.
This is an equivalence of proof obligations. Instantiating the compact
ideal simulator for deployment still requires a legal source for the joint
progress counts and remaining observations. [Adaptive game](record_stopped_game.rs) ·
[Exact variation](record_stopped_distance.rs)

Four non-debug Nitro epochs also exercised the ordered-packing client.
The positive runs returned `Прив` for `Привет!` in both roles. The malformed
runs completed the handshake, sent no application request and retired the
reservation. Each signed offer was verified against the service policy.
The forwarding and syscall times are separate observations from the host.
Replay with `check_record_request_native.py CLIENT ENCODER --ordered-packing --replay OFFER_VERIFIER`.
[Cover delivery](ordered-pack-accepted-cover-fixture/owner.json) ·
[Genuine delivery](ordered-pack-accepted-genuine-fixture/summary.json) ·
[Cover rejection](ordered-pack-malformed-cover-fixture/result.json) ·
[Genuine rejection](ordered-pack-malformed-genuine-fixture/result.json)

The joint-law requirement persists even when individual progress counts have
identical distributions. A verified finite example gives each arm the same
two possible counts at the first public cut, the same two at the second,
and a common final count. Both arms progress monotonically. Their pairs
of counts have disjoint support, giving total variation 1. This establishes
a limitation of separate counter measurements for the full proof. It assigns
no probability law to the pinned deployment.
[Two-cut calculation](record_stopped_distance.rs)

## Online progress at adaptive stops

For one ordinary client preparation, the pinned reducer has
`N = 12,306,838,201` ordinary instructions. A host that makes at most B
ambiguous observations can see at most `C = binom(N+B,B)` distinct
nondecreasing sequences of B cumulative counts at a fixed sequence of
queries. The online simulator partitions its remaining tickets *after* each
public action and base public row become available. This lets it respond to
an adaptive host and keep all tickets consistent with an early stop. The
proof covers the original environment's private addressed returns as well
as the host transcript. [Ticket proof](progress_forecast.rs) ·
[Application game](progress_forecast_game.rs) · [Executable predictor](progress_forecast.py)

Suppose a coupling of the original execution tapes gives probability at
least β to matching every other observation, including timing, failures,
partial I/O and addressed returns, along the real prefix. An independent
uniform ticket gives full-view overlap at least β/C for each such observer.
A uniform β gives advantage at most 1 − β/C. For B=1 the denominator is
12,306,838,202. For B=2 it is 75,729,133,271,256,715,503. Even for a
single possible instruction, monotonicity alone permits B+1 distinct
transition histories. A blind predictor must assign some history probability
at most 1/(B+1).

A public observation known to precede entry or follow completion requires
one possible count and preserves the ticket. The binary checker verifies
that ordinary successful client preparation precedes checkpoint-worker launch
in both request paths. Later observations of that completed invocation cost
zero additional guesses. This conclusion is specific to the client reducer.
A deployment bound requires a count of independently observable unresolved
cuts, a resource-feasible simulator and a bound on β for the original
execution laws. The experiment's step budget can bound explicit probes only
when the observation semantics charge each probe a step. The native check
and successful signed runs do not supply a positive β.
[Checkpoint audit](check_progress_checkpoint.py)

The executable draws one fixed-width unbiased random word. For C>1 it uses
k = ceil(log2 C) + 32 bits and assigns each ticket at least
q = floor(2^k/C) words. The final ticket also receives the surplus. A matching
block of m tickets therefore has probability at least m q / 2^k. For a
single matching ticket the lower bound is at least (1 − 2^-32)/C. For C=1
the predictor uses zero bits. This bounds random-bit consumption independently
of the sampled value. Interpreter, entropy-source and scheduling costs are
separate from this arithmetic guarantee.

## Native packing totals and caller paths

In the ordered client and encoder, a completed ordinary call to the record
packer, including its three kernels and their descendants, retires between
**28,646,082 and 28,673,778 architectural instructions**. Both pinned images
have the same computed support of 27,326 candidate totals. The analysis
allows both outcomes at each conditional branch, so some candidates can be
infeasible on every bounded prompt. It counts instructions from function
entry through its return, including call instructions. Interrupts, other
functions executed by the process, and elapsed cycles require separate
accounting. The signed accepted and malformed fixtures replay on these pins.

The executable audit follows the packer's decoded control flow. A dynamic
program keeps the set of possible remaining instruction counts at each
program counter and position in the source-verified 783-call schedule.
Conditional branches take the union, completed calls consume the matching
event, and ordinary returns require the entire schedule. A caller
instruction shifts the set by one. The three kernel costs use the audited
ordinary loops and their pinned callees. Including the subsequent global
reducer and serializer gives 12,335,485,664 through 12,335,513,360 over
the three invocations combined. Instructions between invocations are outside
this sum. [Native checker](check_pack_totals.py) · [Entry point](check_record_request_native.py)

A second enumeration assigns a ticket to each complete caller instruction
path through the same graph. The upper bound is about 4.18 × 10^145 paths
(484 bits to index them). A ticket fixes every prefix of its path. The
native audit checks that the caller's own data accesses can all be
reconstructed from its instruction path, entry stack pointer and view
descriptor address. This includes the implicit stack accesses in pushes,
pops, calls and return. The callee accesses and actual progress at a timed
observation are separate components. Neither reconstruction uses private
register contents. Static controls change an access to use a private index
and exercise early returns, reordered events and non-contiguous totals.

If the observed counter is the completed packing total, a simulator can
draw once from the 27,326 candidates. It records completion when the
existing simulated public observations establish it and reuses the same
total at every later cut. The original joint game proves equality at
every adaptive stop given the correct ticket and matching residual. With
a uniform ticket this gives overlap at least β/27,326, where β includes
all remaining observations, the public completion predicate and any
interior observations. The fixed-bit sampler retains at least a
1 − 2^-32 fraction of this overlap. A separately calculated positive β
for the permitted deployment is still needed to lower the unconditional
application bound. [Adaptive replay](progress_forecast_game.rs)

## Guessing the bounded prompt once per epoch

One simulator can run deterministic preparation from its own guessed input
through every host stop in an epoch. The application-game lemma allows the
host and environment to adapt after every row. It gives the publisher only
the host action, its own state and the legal base publication. On the ticket
for the actual prompt, equal initial preparation state and a matching public
driver reproduce the same deterministic observations at each stop. The
residual condition also compares every addressed return. An independent
draw costs one prompt guess across the epoch, regardless of the number of
observations. [Stopped joint game and rank uniqueness](prompt_ticket.rs)

Let V(n) count UTF-8 strings of at most n bytes. V(n) is 1 for the empty
suffix plus the sum of V(n−w) times the number of scalars of width w,
omitting widths above n. The multiplicities for widths one through four
are 128, 1,920, 61,440 and 1,048,576. V(64) is approximately
1.551604 × 10^138. The simulator has three public choices of input domain.

| Domain used for the draw | Candidate count | Applicability |
| --- | ---: | --- |
| Valid UTF-8 | V(64) | Bounded valid inputs, including empty |
| Ordinary request record | V(64) + 1 | Also covers every bounded malformed input by one rejected record |
| Exact raw bytes | (256^65 − 1)/255 | Covers the private bytes during validation as well, including malformed strings |

The ordinary helper emits 1,052 zero bytes on rejection. The recorded
zero result represents a withheld request in the client protocol. The
record-only guess uses this equivalence internally. It supplies no new
public validity bit. For observations during malformed validation use the
raw domain unless equality across those inputs has been established for
the chosen projection. [Validation and mask](rejection_padding.rs)

If the remaining joint observations can be coupled with probability β
when replaying the correct input, the uniform-ticket overlap is at least
β divided by the candidate count. The raw-byte factor is approximately
7.4292 × 10^-155. For valid prompts it is approximately 6.4449 × 10^-139.
The finite-bit implementation retains at least 1 − 2^-32 of these factors.
A simulator must account for its execution resources and produce lawful
clock, scheduling and failure behavior under the original observation
model. Matching bytes alone gives no probability for those events.

Run `python3 -B prompt_ticket.py --encoder /path/to/mailbox-encode` in
this directory. The check compares all strings through two bytes with the
strict UTF-8 decoder, checks all scalar widths, exercises 64-byte ranks and
runs the pinned encoder on selected tickets. [Executable draw and replay](prompt_ticket.py)

## Canonical backing storage after bounded validation

The `--canonical-input` profile stages the ordered packer and changes both
the authenticated client and the mailbox encoder. On every completed bounded
read it validates the prompt and sweeps all 136 bytes of the template
allocation. It preserves the accepted user bytes at offset 17 and sets every
other byte to zero. Every malformed input produces a zero allocation, length
zero and a negative validity flag. The valid empty prompt has the positive
flag. Verus compares two arbitrary backing arrays and lengths and proves
equality of the complete resulting tuple exactly for the same valid bytes
or two malformed reads. Formatting, tokenization and result masking then
use the existing pinned algorithms. [Data transformation](canonical_input.rs)
· [Two-input proof](in_place_read_proof.rs)

The pinned client and encoder each execute 4,185 architectural instructions
in validation and 1,637 in the mask. At common entry layout and instruction
progress the two routines have the same control flow and data addresses for
all bounded contents and lengths. The mask updates offsets 0 through 135 in
order. The ELF checker follows the selected length and original pointer
from validation through the mask into the real preparation callee. The
complete bounded prefix through the call into preparation has 5,848
instructions, including wrapper instructions and both callees. For each
pinned image the checker reconstructs each PC and each architectural data
access (base, displacement, width and direction) from its public layout
and the prefix index. It checks all 256 validation loads and all 272
template accesses in the mask. The source corpus matched the reference
encoder on valid, malformed and overlength inputs. The record reduction
and ordered packing native checks pass for both images.
[Native checks](check_canonical_input.py)

For a deterministic continuation from these canonical arguments under a
common public driver, one malformed representative now covers the entire
continuation, including intermediate observations. This gives the V(64)+1
candidate bound at that boundary. Verus maps the actual UTF-8 byte sequence
to a ticket, proves that decoding gives the entire canonical tuple back,
and replays the original joint game at all host stops under its residual
condition. [Byte-level application theorem](canonical_ticket.rs)

Observable input reads before validation,
elapsed time, resource effects and actual progress at a host stop still need
a joint bound. The first signed malformed captures reached authenticated EOF
in both roles with no application request. [Genuine fixture](canonical-input-malformed-genuine-fixture/result.json)
· [Cover fixture](canonical-input-malformed-cover-fixture/result.json)

Stage with `stage_shared_client.py DEST GENUINE --contiguous-request --canonical-input`.
Run `verify_direct_input.sh EXPORTS --canonical-input` for the source proof
and `check_record_request_native.py CLIENT ENCODER --canonical-input`
for both pinned binaries.

There is a concrete limit to using the existing cover client as a
simulator. The pinned client authenticates the enclave and arms the release
clock before looking up the trusted role. Ordinary genuine and cover
dispatch then enter different functions in the same binary. Conditional on
reaching those entries, an observation that includes the role dispatch
target has disjoint support across the two candidate paths, even on the
same valid prompt. Its total variation distance is 1. This is a statement
about that candidate and that projection. Whether a relay-only host sees
the trusted client's instruction addresses is a deployment question. A proof
for a host that does see them would require matching the genuine dispatch
path in the simulator or changing the implementation of the observable
client. [Authentication and dispatch audit](check_shared_client.py)

The canonical client's two role-specific request routines link to the same
framed request writer and response reader. The native SMT check covers the
1,085-byte request and the 50-byte response at their respective transfer
loops. For every admissible short return each cursor requests the exact
remaining slice, advances by exactly the accepted amount, and preserves the
offset on interruption. A zero-byte progress return enters the failure path.
This resolves the pointer/count update for an already matched syscall
outcome. The distributions of the outcomes and timestamps, including when
the other arm has issued no syscall, remain in the joint comparison.
Run `check_canonical_io.py CLIENT Z3`. [Native transport proof](check_canonical_io.py)

Two further non-debug Nitro epochs delivered the genuine two-token answer
`Прив` for `Привет!` in both roles. Replay checked the signed offers,
receipt, local cutoff, addressed answer and EOF retirement. The elapsed
time from the grant write to seeing the worker record was 151.258 seconds
in the genuine run and 149.064 seconds in the cover run. These are two
observations under the fixture schedule. A worst-case coupling across
adaptive hosts remains open. Add `--replay OFFER_VERIFIER` to the canonical
native check to replay all four signed epochs. All four supervisor records
identify the historical client `b82316ef…8fcd`. The Nitro offer authenticates
the enclave. The separate client hash determines which client execution
these captures support. The current `canonical-prepared-v1` profile enrolls
`31a5268a…47c8` and still needs its own signed captures.
[Genuine client record](canonical-input-accepted-genuine-fixture/summary.json) ·
[Cover client record](canonical-input-accepted-cover-fixture/owner.json) ·
[Current enrollment pins](canonical_candidate_profile.py)

For the pinned canonical client, the native transport check also follows the
50-byte receive through authentication and unpacking to the two receipt writes.
It checks that SHA-256 receives the 46-byte ciphertext body and that both
write cursors must succeed before delivery. The composed source theorem now
covers every returned worker. A response shorter than 50 bytes emits no
receipt. A receipt shorter than 36 bytes yields a miss at the first reached
cutoff and no answer. A complete byte count alone cannot establish timely
local completion. [Cutoff theorem](receipt_transport_cut.rs)

### One receipt write cursor

Stage the shared client with `stage_shared_client.py DEST GENUINE --contiguous-receipt`.
This variant submits the four-byte header and the digest as one 36-byte
buffer. When the socket accepts the whole buffer, the two roles each issue
one receipt write. A short write can still stop at any byte, including the
former header boundary. The verified sender retains the flush prerequisite.
Run `verify_contiguous_receipt.sh` for the staged boundary and the 444
interruption, partial-write, zero-progress, error and flush schedules.
Passing an inference export directory also runs the composed application check
and its mutation controls. [Sender](contiguous_receipt.rs) · [Verifier](verify_contiguous_receipt.sh)

Run `check_canonical_io.py CLIENT Z3 --contiguous-receipt` for the pinned
release's receipt path. It checks the emitted header, both 16-byte digest
copies and every remaining pointer and count at the TCP write cursor.
One ordinary write removes the mandatory stop between header and body. The
kernel can still delay or partially accept any write. The application bound
still depends on the joint law of the observable events and their timing.

Two clean builds reproduced the client and encoder byte for byte. The
bounded-entry, packing and preparation-before-checkpoint checks pass on
these pins with `check_record_request_native.py CLIENT ENCODER --contiguous-receipt`.
The native transport check also follows the 1,085-byte request and 50-byte
response cursors in this build. Both signed malformed epochs stopped after
the handshake. [Genuine rejection](contiguous-receipt-malformed-genuine-fixture/result.json)
· [Cover rejection](contiguous-receipt-malformed-cover-fixture/result.json)

The single-cursor model has 18,353 reachable states. Before orderly EOF,
every peer receipt count from 0 through 36 is consistent with every local
returned count from 0 through 36. Even when the peer reads the entire
digest, the issuing thread may still be waiting for its first send return.
After an ordinary caller-driven close and orderly EOF, the returned count
equals the peer count. The full count still leaves local delivery uncertain.
The model enumerates all 74 combinations of peer count and EOF and checks
the exact sets of reachable local counts. [Cursor model](receipt_cursor.py)

The Verus peer-cut theorem constructs a trace for each of those local
counts while preserving the entire sequence of positive peer read sizes.
It also proves the count equality at ordinary EOF for every legal trace.
The model observes reads and EOF, permits a pending send to publish bytes,
and places no timing distribution on those transitions. The native
control-flow check establishes that even the first byte of the receipt
can be issued only after the response opened successfully and the digest
call returned. [Peer-cut theorem](receipt_peer_cut.rs) · [Native control flow](check_canonical_io.py)

### What an unspecified dispatch delay costs

Fix the public history, including a positive readiness bit and a wake at
the public gate. Suppose the dispatcher can enter its send at any of N
distinct clock ticks after that wake (including the gate itself). Suppose
also that the observer sees the entry timestamp and the simulator must
supply it using a fixed conditional law. The simulator assigns at most
1/N probability to at least one of the N ticks. The dispatcher model
admits a real execution placing all its mass on that tick, with the same
wake, the same bit, a successful send and the same final notification.
Testing for that tick has distinguishing advantage at least 1 − 1/N.
For example, 1,000 feasible ticks give a worst-case lower bound of 0.999
against an unspecified timing law. Each tick and its return must fit the
deployment clock and observation horizon. [Dispatcher theorem](public_dispatcher.rs)

This bound concerns one simulator required to cover every such timing law.
The actual deployment can have a much smaller advantage. A simulator that
runs under a shared, independently justified scheduling law can have the
same conditional entry-time distribution as the real process. Establishing
that law, or bounding the difference jointly with the other visible
events, remains necessary to claim an application upper bound below 1.

Two further non-debug Nitro epochs exercised the single-cursor client with
the private prompt `Привет!`. Both addressed recipients received `Прив`.
The relay measured 323,652 ns in the genuine run and 316,123 ns in the
cover run from forwarding the response to forwarding the receipt. Each
measurement includes relay work. Replay verifies both signed offers,
the observed receipts, public grants, cutoff results and retirement.
Use `check_record_request_native.py CLIENT ENCODER --contiguous-receipt --replay OFFER_VERIFIER`
for both accepted and both malformed epochs.
[Genuine capture](contiguous-receipt-accepted-genuine-fixture/result.json) ·
[Cover capture](contiguous-receipt-accepted-cover-fixture/result.json)

### Publication between the clock sample and the callback probe

For the single-cursor client, the dispatch gate controls when the callback
may try the latch. The coordinator samples the monotonic clock while holding
the latch mutex, compares that sample to the gate, stores the readiness bit,
and releases the mutex. The callback then needs a successful probe of the
published value. Equal clock readings across the two roles do not order
their mutex operations. In the ordinary one-publisher case the dispatcher
theorem uses the coordinator's sampled time as `latch_stamp` and the actual
probe after unlock as `readable`. It includes a stop before the probe and
a probe during the critical section. A missed probe stays missed even after
the publisher releases its lock. [Publication theorem](public_dispatcher.rs)
· [Pinned native instructions](check_latch_publication.py)

The staged Cargo example `check_latch_clock` holds the publisher after a real
monotonic clock sample. Both callback schedules use an expired absolute
timer and the actual dispatcher socket code. A probe before unlock sent
nothing. Delaying the probe until after unlock sent the original readiness
byte, even though the publisher resumed after the gate. The four controls
cover readiness zero and one. No host action in this path supplies the mutex
ordering to the simulator. [Linux controls](check_latch_clock.rs)

### Atomic one-shot publication

Stage the shared client with `stage_shared_client.py DEST GENUINE --atomic-release`.
Both roles use one byte with four values. It starts empty. The first timely
publisher can replace empty with readiness zero or one using one atomic
compare-and-exchange. At its public opportunity the dispatcher exchanges
the byte with closed. If it gets zero or one it attempts one nonblocking
send of that byte. If it gets empty, the opportunity is lost and later
publication fails. A stop between publication and consumption has no
intermediate state in which a mutex prevents reading a published byte.
A stop between the successful clock sample and publication can still
decide which instruction wins. [Slot](atomic_release_slot.rs) · [Trace theorem](atomic_publication.rs)

The Verus theorem characterizes the slot at every finite prefix of the
linearized byte operations, including invalid bits, duplicate publishers,
empty probes and repeated consumes. Its first-probe result supplies the
issued-attempt predicate of the application dispatcher. The pinned x86 check
finds the compare-and-exchange in both publishers (one is inlined) and
the byte exchange after the timer wait in both callbacks. The ordinary
preparation, transport and receipt checks also pass on this release.
Build `nitro-client` and `mailbox-encode` together with the enrolled
client-only Cargo flags. Build the two Linux control examples separately.
Run `check_canonical_io.py CLIENT Z3 --atomic-release` and
`check_record_request_native.py CLIENT ENCODER --atomic-release`.
[Native audit](check_atomic_release.py) · [Publication and backpressure controls](stage_atomic_release.py)

### Simulating the atomic probe at adaptive stops

For one epoch, count whether the dispatcher's exchange returned a published
value. A returned readiness zero counts just as much as a returned one.
The count starts at zero, can increase to one once, and then stays fixed.
The released bit supplies the value on a hit. The game proof treats the
linearized slot instructions as witnesses. The simulator never sees those
instructions or learns when the private publisher ran. [Application-game proof](atomic_probe_game.rs)

* If a legal base simulator can identify the first probe's observation row,
  one independent fair coin covers its publication order for the whole
  epoch. Both coin outcomes match on executions stopped before that row.
  Let β₀ be the coupled probability of a stop before the probe with all
  remaining observations matched, and β₁ the coupled probability of a
  reached probe with those observations matched. The distinguishing
  advantage is at most **1 − β₀ − β₁/2**. The criterion for identifying the
  row must use the legal base publication and host action. Waking the
  dispatcher does not establish that its exchange has run.
* A simulator without that criterion can draw one uniform ticket from
  **B + 1** possibilities when the experiment has at most B observation
  rows. The alternatives locate the first hit or represent no hit before
  the stop. At least one ticket matches every adaptive row when the
  residual observations match. A stop after k rows with no hit preserves
  at least B + 1 − k matching tickets. Thus residual match probability β
  gives an application bound of **1 − β/(B + 1)**, with larger overlap on
  those early stops.

Both reductions retain the environment's addressed replies. If other
observations expose timing, sender entry, scheduling, or memory effects,
their joint law remains in the residual. Neither reduction establishes a
positive deployment β or an observation budget for an unrestricted host.

The B + 1 bound for the hidden count alone is sharp given only the slot
semantics and a fixed base history. Each of the B first-hit rows has a
legal instruction schedule, as does the no-hit case. For any proposed
distribution one of these labels has probability at most 1/(B + 1). A real
point law on that schedule and a test for that label attain a gap of at
least 1 − 1/(B + 1). This quantifies the cost of predicting the order when
the distribution of schedules is unspecified.

The executable predictor draws one fixed-width random word. With D equally
likely words, let m = floor(D/(B + 1)). It allocates m words to each possible
first-hit row and the remainder of the word space to no hit. At a stop
after k rounds with no hit the matching mass is exactly 1 − km/D. Each of
the k earlier first-hit labels needs at least m words to preserve the
worst-case guarantee, so this is the largest possible no-hit mass at every
such stop. Run `python3 -B proof/v3-oblivious-inference/atomic_probe_forecast.py`
for the finite-word checks. [Executable predictor](atomic_probe_forecast.py)

Four fresh non-debug Nitro epochs exercised the atomic release client.
Both accepted epochs returned `Прив` to the addressed recipient for
`Привет!` with notification `01`. Both malformed epochs ended after
authentication without forwarding an application request. Replay checked
the signed offers, the accepted receipts and the recorded retirements.
These captures identify ordinary outcomes. They do not give β₀, β₁ or a
uniform observation budget for a deployment. Add `--replay OFFER_VERIFIER`
to the atomic record-request check. [Genuine capture](atomic-release-accepted-genuine-fixture/summary.json)
· [Cover capture](atomic-release-accepted-cover-fixture/owner.json)

### Attributed notification receipt

Consider one addressed socket in one epoch. At the cutoff the simulator
remembers the existing readiness bit. At a receive attributed to the
dispatcher it emits the corresponding byte. The atomic slot and FIFO
invariants give the same byte in the real experiment, including when
foreign datagrams precede it. The simulator must already produce the
event that a qualified read returned. Its remaining view includes the
return time, errors, foreign bytes, any other observed host events and
addressed private replies. The stopped-game induction preserves their
joint history even if the next host action depends on the returned byte.
Consequently, residual match probability β gives advantage at most
**1 − β**, with no additional guessing cost for the payload. Attributing
a byte to the epoch's dispatcher is a premise of this reduction.
[Verus proof](atomic_receiver_game.rs)

Receive timing has two parts. Even given an identical enqueue and dequeue,
the userspace clock sample can occur later. If N return ticks are feasible
and the two arms can use unrelated timing laws, a permitted real law on
one tick gives a gap of at least **1 − 1/N** against any fixed simulator
law. This is a worst case over unspecified laws. It does not estimate the
behavior of Linux on these runs.

For a common receiver clock law, the result is stronger. At dequeue, retain
the public history needed by the reader, its start time, the dequeue time
and the byte. For each such state the clock law may choose a different lag
distribution of any finite support. If every test of the retained state
has advantage at most ε, every test of the history and sampled return also
has advantage at most ε. For each random seed, pull the output test back
to a test of the state. Averaging those test gaps with the same normalized
seed weights preserves the bound. The lemma applies to one read and allows
arbitrary finite probability weights. Establishing that the retained state
determines the same conditional clock law on the deployment requires
accounting for scheduling and contention in both arms. Using identical
receiver code establishes the observation procedure alone.

The capture harness accepts `--observe-sender`. It prestarts the same
separate Linux socket reader before client startup in both arms. The reader
brackets one `recvmsg` with monotonic timestamps, rejects truncation, and
records the kernel-provided process credentials. Replay checks the PID
against the locally launched client and the byte against the recorded
notification. This attribution assumes ordinary kernel credential handling,
the intended sole sender within that client and no PID reuse during the
observation. The signed offer authenticates the enclave. The credential and
clock records are local capture evidence. A receiver timestamp measures
when userspace sampled the clock after the read, and may include delays
after the datagram was available.

Two fresh accepted Nitro epochs used the pinned atomic client and the same
prearmed reader. Both returned `Прив` privately and delivered the attributed
readiness byte `01`. The public notification opportunity was 100 ms after
the cutoff. Times below are differences of local monotonic samples.

| Receiver measurement | Genuine | Cover |
| --- | ---: | ---: |
| Read return sample after public notification opportunity | 308,454 ns | 238,677 ns |
| Read return sample before client join was recorded | 4,722,061 ns | 898,034 ns |

Each column records one epoch. The signed offer, private answer, retirement,
and attributed receive can be replayed together with
`python3 -B proof/v3-oblivious-inference/check_notification_receiver.py --replay OFFER_VERIFIER`.
This replay requires the receiver records in both arms. The measurements
give individual return times and leave the worst-case joint overlap open.
[Genuine capture](atomic-receiver-accepted-genuine-fixture/summary.json) ·
[Cover capture](atomic-receiver-accepted-cover-fixture/owner.json)

### One timing law for unmeasured prompts

The capture leaves a question about quantifiers. A deployed implementation
has one timing law, and the simulator may be selected with knowledge of
that law. In the FIFO receiver model, fix a class of N unmeasured private
prompts and distinguishable ticks at offsets 0 through N − 1 from the
public gate. On the i-th prompt let the dispatcher enqueue at tick i,
the prearmed reader dequeue at that tick and the userspace clock return
that same value. The post-dequeue lag is zero in both arms. For every
prompt outside the class the completion function preserves the supplied
baseline timing function on every seed. This construction concerns the
permitted scheduling law. It assumes those ticks are feasible with the
stated cutoff disclosure and enough time to complete the read.

A single environment privately draws a uniform label, keeps its public
actions independent of that label and checks the timestamp against its
choice. All N real conditional tests accept. If an ideal timestamp is
independent of the choice, any one of its possible values can pass for at
most one label. A missed read passes for none. Averaging over the ideal
clock law gives ideal acceptance at most 1/N, hence advantage at least
**1 − 1/N**. The same real law and the same test work for every such
simulator. If the readiness bit is the sole correlated information at
this stop, fix the independent coins for both branches of the simulator.
Even a bit chosen as an arbitrary function of the prompt allows at most
two passing labels. Averaging gives advantage at least **1 − 2/N**.
Additional correlated public events, clock services or simulator inputs
require their own analysis. The argument assumes the environment can
observe the timestamp at the chosen stop and retain its private input.

These are lower bounds for a compatible model law. Applying them to
the pinned deployment would require evidence that it actually has such
input-dependent enqueue times. Conversely, a proof of prompt-independent
dispatch and dequeue conditional on legally shared history would exclude
this construction, even with an arbitrarily noisy receiver clock.
[Fixed completion, uniform test and one-bit proofs](atomic_receiver_game.rs)

For a concrete input class, the enrolled atomic-client encoder produced 26
distinct valid 1,052-byte requests for the one-byte prompts `a` through
`z`, each with 13 occupied token slots. The two accepted receiver fixtures
used the same private greeting outside this class. Run
`check_notification_receiver.py --label-encoder PINNED_ENCODER` with
Python 3 to repeat the input check. For 26 feasible distinguishable ticks
the model bounds are **25/26** for a common disclosure and **12/13** with
one varying bit. The encoder check establishes input shape and distinctness.
It supplies no dispatch-time measurements on those prompts.

### Locating the kernel packet stamp

The `--packet-clock` capture option enables both sender credentials and
`SO_TIMESTAMPNS_NEW` on the addressed AF_UNIX datagram socket. The reader
accepts one complete credential record and one complete nanosecond timestamp
with the readiness byte. It takes a realtime sample between two monotonic
reads immediately after the receive. The packet stamp becomes visible to
this reader when the read returns. Its earlier value can be used in a test
even if the receiver was subsequently descheduled. The packet stamp adds
no release to the ideal functionality. [Linux timestamp interface](https://docs.kernel.org/networking/timestamping.html)

For the installed Amazon Linux 6.18.62-127.179 x86-64 kernel, a native
replay pins the boot image, uncompressed ELF and symbol map. On the ordinary
stamped datagram branch without file descriptors, it follows the realtime
clock call, the store to the packet, the queue-tail call with that packet
and the following unlock. The ELF build identifier also matched the running
kernel's GNU note. The check concerns the installed code path. Kernel
integrity at runtime, elapsed instruction time and scheduler behavior
remain platform obligations. Reproduce with
`python3 check_packet_clock_kernel.py BOOT_IMAGE SYSTEM_MAP --kernel-notes /sys/kernel/notes`
using readable copies of the two boot files.
[Native replay](check_packet_clock_kernel.py) ·
[Linux AF_UNIX send path](https://github.com/torvalds/linux/blob/v6.18/net/unix/af_unix.c#L2177-L2184) ·
[Linux clock selectors](https://github.com/torvalds/linux/blob/v6.18/include/linux/timekeeping.h)

Let G be the monotonic release opportunity, R the first monotonic return
sample and A the second. Let Δ be the later realtime sample minus the
kernel packet stamp, which can be negative if realtime steps backwards.
Given a bound d on the absolute change in realtime minus monotonic
between the stamp and the later realtime sample, the feasible monotonic
packet ticks are exactly the integer interval

`[max(G, R − Δ − d), min(R, A − Δ + d)]`.

An empty interval means the observations are incompatible with those
premises. For each tick in the interval the proof constructs a matching
sample instant between R and A. The kernel stamps before insertion.
Insertion and dequeue are ordered after the stamp and before R, with no
smaller interval for either event from ordering alone. [Clock interval proof](atomic_receiver_game.rs)

For a view that retains the packet stamp and the final read record, a joint
coupling can match the total delay from the public gate through the return
sample even when the two arms spend different amounts of time before
stamping, enqueuing, dequeuing and sampling. Given a common law for the
total delay conditional on the retained state, the final read adds zero
to its advantage bound. Any host-visible intermediate events must also be
retained. Jitter after the read cannot conceal a packet-stamp difference
already present in the retained observation.

The packet-clock capture on the atomic-release binary returned `01` and
the genuine private answer in both accepted epochs. Replay checks both
signed offers. The credential and clock readings are local observer records.

| Measurement in ns | Genuine | Cover |
| --- | ---: | ---: |
| Public release opportunity to return sample | 314,700 | 266,167 |
| Packet stamp to later realtime sample, on the realtime clock | 163,007 | 154,232 |
| Width of the monotonic bracket around the realtime sample | 2,601 | 2,893 |
| Feasible packet offset from opportunity assuming zero offset change | 151,693–154,294 | 111,935–114,828 |
| Confirmed worker exit observation before opportunity | 27,852,047,000 | 27,848,723,210 |

Use `check_notification_receiver.py --packet-replay OFFER_VERIFIER` with
Python 3 to replay both arms. Set `--offset-change-ns D` to recompute the
interval with a different assumed bound. The reserved worker had exited
before the opportunity in these two runs. Scheduling of the dispatcher,
the receiver and any persistent resource effects still matter.
[Genuine capture](atomic-packet-clock-accepted-genuine-fixture/summary.json) ·
[Cover capture](atomic-packet-clock-accepted-cover-fixture/owner.json)

### One public notification thread in both roles

Stage with `stage_shared_client.py CLIENT_STAGE GENUINE_STAGE --public-notification`.
Both coordinators now call the same linked thread-start function. It spawns
one shared closure that carries the dispatcher, timer and observer socket.
The ELF checker follows the closure to the same machine instructions in
both roles. The callback waits on the absolute public timer, consumes the
latched byte once and, for either valid bit, attempts a one-byte
nonblocking send. An empty slot, timer error or queue refusal can still
produce absence. The callback has no retry path. The genuine and cover
coordinators still determine their cutoff values using their respective
receipt and record rules. The cover also has to receive its authorized bit
in time for the consuming exchange. These earlier differences are charged.

The client SHA-256 is
`78876550d4a6c98e28d3eb068f6d058eaa7a4b3217ac95c45bd3a97724a84f0b`.
Install it alongside the previously enrolled canonical `mailbox-encode`
with SHA-256 `a4f53e05a4e0249612f4d7be92e9506fd095673c11508824ee085124718d0ca2`.
Rebuilding the helper in the new Rust crate produces a different digest.
The runtime controls use the staged shared source to exercise zero, one,
absence and queue-full outcomes. Build and run the staged example
`check_public_notification` using the static client build.
Run `check_public_notification.py CLIENT --encoder ENROLLED_HELPER` and
`check_canonical_io.py CLIENT Z3 --public-notification` with Python 3 for
the linked callback, bounded preparation and transport cursor checks.
[Staging](stage_public_notification.py) · [ELF replay](check_public_notification.py)

The stopped-path proof models the public timer, a single consuming probe,
a one-shot offer and an ordinary queue in which foreign traffic, polling
and reads can interleave. Host actions depend on earlier observations.
Every event can retain its exact timestamp, kernel metadata and the observed
queue change. The public driver uses its own state and coins. If each
reachable physical driver step implements that driver's next public state
and timed action, the entire stopped observation agrees on a common tape.
Different private backend states are permitted. This condition includes
OS wakeups, syscall and clock results, interference, and any visible effects
of memory or thread placement. Identical callback instructions establish
the user-code portion of this condition. They give no bound on those
platform effects.

For a coupling with the original execution marginals, one can instead
charge the probability of a different starting path state or a reached
step with a different queue effect or observation. This upper-bounds the
advantage of every test of the stopped segment. Physical and simulated
drivers can have different private states and tapes. The application must
also match entry into this segment, its earlier history, private replies
and later effects. The bit must be available to the simulator through the
authorized cutoff. The model grants no private indication that publication
won its race. [Public path and exact-time proof](public_notification_path.rs)

The deployment host can still poll its socket and inspect the kernel stamp
delivered with a datagram. A trusted checkpoint receiver would simplify
the observation boundary only on a deployment that denies both forms of
access and accounts for the timing and possible absence of its report.

Two new non-debug Nitro epochs exercised the shared notification client.
Both returned the private Qwen answer `Прив` for `Привет!` and the attributed
byte `01`. The genuine receiver sampled its return 288,741 ns after the
opportunity, the cover receiver 297,892 ns. With zero assumed clock offset
change, the pre-enqueue stamp was 136,536–139,248 ns after the opportunity
in the genuine run and 150,435–152,340 ns in the cover run. These intervals
describe individual epochs. Replay both offers, receipts, retirements and
packet records with `check_public_notification.py CLIENT --replay OFFER_VERIFIER`.
[Genuine capture](public-notification-accepted-genuine-fixture/summary.json) ·
[Cover capture](public-notification-accepted-cover-fixture/owner.json)

### CPU placement of the shared sender and receiver

The placed client uses the same public release rule and socket interface.
Its new thread checks its effective affinity before calling the dispatcher.
It requests a singleton CPU mask and reads the mask back. Failure prevents
entry to the timer wait and send callback. The trusted launcher chooses
the CPU and excludes every hardware thread of its physical core from the
private launch mask. The receiver sets and checks the same singleton
mask before announcing readiness. The relay, transport collector,
coordinator, request worker and reserved decoder inherit the other mask.
Placement setup, errors and wakeups remain in scope.

Stage using `stage_shared_client.py CLIENT_STAGE GENUINE_STAGE --placed-notification`.
The enrolled client digest is
`e7cc9324ce0caf0bcae386ff70e52d676f71c076bb04cb05ea44b7365605d4f3`.
It uses the same separately pinned canonical encoder as the shared-thread
client. With the enclave CPUs already assigned, start the relay under
`placed_notification_capture.py relay -- RELAY ADDRESS CID`. Launch the
usual paired capture under
`placed_notification_capture.py capture --relay RELAY_PID --report OUTPUT/placement.json -- CAPTURE_COMMAND`.
Use the packet-clock option in the capture command. Both launchers must
start with the same available topology. The native checks run with
`check_public_notification.py CLIENT --placed --encoder ENROLLED_HELPER`
and `check_canonical_io.py CLIENT Z3 --placed-notification`.
[CPU selection and readback](public_notification_affinity.rs) ·
[Live placement collector and replay](placed_notification_capture.py)

For the formal bound, take a coupling with the original two execution
laws as marginals. Let E be failure to reproduce the remaining application
view, including all private resource effects except direct CPU contention.
Let C mean that, before the host's actual stop, a runnable enrolled private
task is eligible on a notification-core sibling and that eligibility changes
the public driver's timed action or next state. The advantage of any test
is at most **Pr[E ∪ C]**. The proof permits correlation between E and C.
It carries persistent resource state forward. A mask change alone need
not contribute to C. If the partition is enforced at every reached step,
the direct-contention term vanishes even for an adaptive host. E still
includes wake timing, cache and memory effects, unrelated tasks, latch
availability, I/O and addressed delivery to the extent their original
joint laws differ. A host that can override affinity is covered by the
version that charges reached contention. Local affinity samples establish
eligibility at their sample points. [Placement reduction](notification_placement.rs)

Two non-debug Nitro epochs ran the placed client. Replay verified the
signed offers, authenticated receipts and attributed readiness byte
`01`. Both returned `Прив`. Local task samples found the sender and
receiver on CPU 0 in both epochs. Every enrolled private thread observed
in the active samples excluded CPUs 0 and 32, the two hardware threads
of that core. In each late sample the reserved worker had exited and
the same two endpoint threads still had singleton masks. All 60 eligible
private CPUs shared the notification CPU's last-level cache and NUMA node.

| Epoch | Last placement sample before opportunity | Receiver return after opportunity | Feasible packet stamp after opportunity, assuming zero clock-offset change |
| --- | ---: | ---: | ---: |
| Genuine | 3.861 s | 236,451 ns | 145,452–147,281 ns |
| Cover | 3.790 s | 377,270 ns | 285,629–287,424 ns |

These two exact-time observations leave the probability of a residual
mismatch undetermined. The unconditional application advantage bound
remains 1. The endpoint still exposes socket polling and kernel packet
timestamps to the host. To replay the native checks, signed offers and
local placement observations together, run
`check_public_notification.py CLIENT --placed --encoder ENROLLED_HELPER --replay OFFER_VERIFIER`.
[Genuine observations](placed-notification-accepted-genuine-fixture/placement.json) ·
[Cover observations](placed-notification-accepted-cover-fixture/placement.json)

#### Which notification caches admit direct private allocations?

A subsequent inventory read each online CPU's sysfs cache IDs and sharing
lists. The replay cross-checks the reported members of each cache against
the other CPUs reporting the same cache ID, level and type. It also checks
the online population and the sender's L3 membership against both placed
epochs. This is a local topology observation taken after the runs.

| Sender cache | CPUs in its sharing domain | Eligible private CPUs in domain |
| --- | --- | ---: |
| L1 instruction, L1 data, L2 unified | 0 and 32 for each cache | 0 |
| L3 unified | All 62 online CPUs | 60 |

The verified `local_cache_prefix` lemma takes an arbitrary initial cache
state and an arbitrary state transition for each retained operation.
Suppose each enrolled private task executes on a CPU in its effective
mask, those masks exclude the notification core, and direct allocations
can affect only the cache shared by the executing CPU. For a cache whose
sharing domain is contained in the notification core, deleting those
private allocation operations preserves its state at every finite prefix.
Other operations can change the state at any step. The result requires
neither a replacement policy nor a flush between private work and release.

This removes direct allocations by enrolled private tasks from the L1/L2
comparison under the stated deployment premises. Matching the initial
state and the effects of coherence, remote requests, kernel activity and
L3 contention remains necessary when they influence observations. In
particular the coordinator publishes to the same latch the sender later
exchanges. Cache placement alone cannot give that exchange a common time
law. Replay with
`python3 -B check_notification_cache.py --replay placed-notification-cache.json`
from this directory. [Local cache proof](notification_placement.rs) ·
[Host cache inventory](placed-notification-cache.json)

### Keeping other writable objects off the readiness cache line

The isolated-latch profile retains the placed public dispatcher, its one
readiness byte, the public gate and all socket and clock observations. The
earlier placed binary exchanged a byte eight bytes into a dispatcher with
no cache-line alignment requirement. In the new profile each dispatcher
owns a separate 64-byte allocation aligned on a 64-byte boundary. The
atomic readiness byte is at offset zero. The deadline, private response
and thread bookkeeping live outside the allocation. Rust's scoped thread
API keeps the allocation live while the release thread can access it.

Both native roles call the same constructor. The native checker follows
the allocation through the Rust system allocator to a 64-byte size and
alignment request to `posix_memalign`, checks initialization to empty,
the deadline-guarded publication, the sender's one exchange and the
normal-path deallocation after the scoped call returns. An allocation
failure can terminate the process before release. Allocation, deallocation
and their timing are part of the application experiment.

For a live allocation with a 64-aligned physical base, a 64-byte coherence
line and disjoint physical storage for other writable objects, Verus proves
that a store wholly inside another object touches no byte on the latch line.
This holds for arbitrary store widths, including writes spanning several
lines. Removing those direct same-line updates preserves the latch-line
state at every modeled prefix for a common initial state and retained
operations. Remote writes to the readiness byte itself, eviction, prefetch,
DMA and aliases of the allocation require their own accounting. The proof
does not assume those remaining effects have matching timing.

The stopped-path theorem applies this reduction within each physical arm.
It carries the remaining private and platform state forward. The host may
observe store addresses and exact timestamps and choose when to stop. At
each reached step, the backend derives the next action from the current
state and tape. Dropping the direct line update for disjoint stores gives
the same next state and timed action, so it also preserves the next host
choice. This step consumes no distinguishing-advantage budget in either
arm. Establishing a coupling **between** the resulting arms remains the
deployment obligation. Different heap addresses and allocator metadata
are still observations wherever the host can see them.

Stage with `stage_shared_client.py CLIENT_STAGE GENUINE_STAGE --isolated-latch`.
The enrolled client digest is
`79166efdc705e4f2412ac623a7c1c8550caacfcf8cf7c028f89ccf212edf2d4c`.
Check its native path with `check_public_notification.py CLIENT --isolated-latch --encoder ENROLLED_HELPER`
and its bounded short-I/O paths with `check_canonical_io.py CLIENT Z3 --isolated-latch`.
[Native allocation audit](check_public_notification.py) ·
[Store and prefix proof](notification_placement.rs)

Two non-debug Nitro epochs exercised this binary. Both returned `Прив`
and delivered the attributed readiness byte `01`. Replay checked the
signed offers, authenticated receipts, endpoint identities, local CPU
placement and reported 64-byte coherence lines. A separate staged build
reproduced the client byte for byte. The local callback controls exercised
an empty latch, both readiness bits and a full notification socket.

| Epoch | Receiver return after public opportunity | Feasible kernel stamp after opportunity, assuming zero clock-offset change |
| --- | ---: | ---: |
| Genuine | 132,775 ns | 60,607–62,089 ns |
| Cover | 204,098 ns | 127,476–129,281 ns |

These observations do not determine the deployment distribution of exact
times. The unconditional application advantage upper bound remains 1.
Replay both epochs with `check_public_notification.py CLIENT --isolated-latch --encoder ENROLLED_HELPER --replay OFFER_VERIFIER`.
[Genuine capture](isolated-latch-accepted-genuine-fixture/summary.json) ·
[Cover capture](isolated-latch-accepted-cover-fixture/owner.json)

### One readiness line before the trusted role choice

The stack-latch client borrows its readiness byte from the common caller.
The caller reserves space by aligning its stack pointer, then initializes
the byte after authentication and successful request-release setup, before
reading the role. Both branches pass the same address to their respective
request paths. The timers still belong to the per-request dispatcher. The
dedicated latch heap allocation, allocation-error edge and deallocation
from the preceding profile are absent. The stack frame, page faults, other
heap allocations, actual addresses and hardware timing remain in scope.

In the pinned x86-64 executable, `main` saves six registers, rounds the
stack pointer down to a multiple of 64 and reserves 1,216 bytes. The latch
is 448 bytes above that frame base. The adjacent 304-byte session copy
starts 144 bytes above the base and ends immediately before the latch.
The native audit checks the authenticated role lookup, both argument paths,
the scoped thread capture, deadline-guarded publication and the common
one-byte exchange. Inner role frame sizes can differ without moving the
latch. At a common entry stack pointer the two roles use the same virtual
address. At a common low 12 bits of that pointer they use the same offset
within a 4 KiB virtual page.

For an observer who can identify the existing address observations online,
the session-buffer address determines the virtual latch address by adding
304. If the host first sees the latch itself, retain that first address.
The verified online encoding then reconstructs every later occurrence in
the epoch. It retains the event, exact time, and all other host and
recipient data each time. Unknown sites remain in the original observation.
A mismatched prediction is retained literally, so reconstruction works even
for arbitrary input histories. Under the checked layout at most one literal
latch address is needed. A preceding visible session-buffer address removes
even that first literal. The same decoder works at every adaptive stop and
preserves the optimal distinguishing advantage of the original two laws.
The reduction grants the simulator no hidden address, new site tag, or
private clock. For physical addresses, page mappings and aliases still
require deployment evidence. True sharing between publisher and consumer
also remains in the timing comparison.

For a coupling of the original stopped execution laws, let E mean that
the remaining observations differ after stripping only the latch address
values. This keeps each event and its time. Let F mean that the first
latch address seen before any session-buffer address differs, counting
absence as a possible outcome. The verified full-view advantage bound is
**Pr[E ∪ F]**. Different stack bases in the two arms are allowed. After a
matched visible session-buffer address, subsequent latch addresses add
zero to this bound. If that reference never appears, the comparison pays
for at most one unresolved address. This requires an online simulator
with the original ideal marginal and does not give it a future address.

Stage with `stage_shared_client.py CLIENT_STAGE GENUINE_STAGE --stack-latch`.
The client digest is
`0a96b76b2c51dfe6f17f91c4e9ab939e723e14992e0f724933660c87762c1669`.
Check the native path using `check_public_notification.py CLIENT --stack-latch --encoder ENROLLED_HELPER`
and bounded I/O with `check_canonical_io.py CLIENT Z3 --stack-latch`.
[Compiled stack and pointer audit](check_stack_notification.py) ·
[Stopped-view and address proof](stack_latch_view.rs)

Two non-debug Nitro epochs ran the common stack-latch binary. Both
returned `Прив` and delivered the attributed byte `01`. Replay checked
the signed offers, authenticated receipts, local endpoint identities and
placement. A cache inventory taken during the cover epoch reproduced the
archived 64-byte line geometry. An independently staged build reproduced
the client digest. The callback controls exercised an absent publication,
both readiness bits and a full socket.

| Epoch | Receiver return after public opportunity | Feasible kernel stamp after opportunity, assuming zero clock-offset change |
| --- | ---: | ---: |
| Genuine | 222,534 ns | 139,275–141,899 ns |
| Cover | 225,049 ns | 141,463–143,127 ns |

The packet-stamp intervals overlap in these two epochs. They are feasible
values for two individual events. They supply no positive lower bound on
distributional overlap across prompts and schedules. The unconditional
application advantage upper bound remains 1. Replay both epochs with
`check_public_notification.py CLIENT --stack-latch --encoder ENROLLED_HELPER --replay OFFER_VERIFIER`.
[Genuine observations](stack-latch-accepted-genuine-fixture/summary.json) ·
[Cover observations](stack-latch-accepted-cover-fixture/owner.json)

### Physical addresses of the stack latch

The pinned client performs two data accesses before initializing the latch.
It reads four bytes ending immediately below the latch and subsequently
writes eight bytes starting 248 bytes above it. The native control-flow
audit checks that every path reaching initialization executed both accesses.
Whether a given observer sees either address and can identify its site is
a property of the deployment. The socket and affinity captures do not
record these physical addresses.

With 64-byte lines and 4 KiB base pages, the lower access lies one line
below the latch and the upper access lies three lines above it in virtual
memory. At least one is on the latch page for every frame alignment.
Given both physical line numbers, use the more recent upper access if
its line index within its page is at least three, subtracting three.
Otherwise use the lower access and add one. This avoids crossing a page
boundary in physical address arithmetic even if consecutive virtual pages
map to unrelated physical frames.

For a host seeing only the six-bit line index within the page, either
identifiable earlier index suffices to reconstruct the latch index at
every stop. Remapping can change the physical page number while preserving
these six bits. This result describes a page offset; applying it to a
hardware cache-set or slice observation requires its actual indexing law.

For a full physical line address, let D be the signed change in the
latch page's physical frame number from the selected reference to the
actual access. The actual line number equals the reconstructed reference
line number plus 64 times D. If the two arms predict the same line,
their actual lines agree exactly when their values of D agree. The other
page and intermediate remappings can be arbitrary. In particular a
remap followed by a return to the original frame has zero net change at
the access. The timestamps and any visible mapping operations stay in
the remaining observations.

For a coupling of the original stopped laws, the application advantage
is at most **Pr[E ∪ M]**. E means the retained views differ with each
tracked line replaced by its prediction from the already visible
reference addresses. M means the net frame changes differ at a reached
tracked access. Track a full-address site only when its identity and
references are available from the observer's prefix. Other observations,
including untracked addresses and private-recipient results, stay intact.
Mapping witnesses are used in the proof only. The unconditional
full-application bound remains 1. [Physical address and stopped-view proof](stack_latch_view.rs) ·
[Native access audit](check_stack_notification.py)

### Exact timing at the public dequeue

The public dispatcher already uses one latched readiness value and one
send opportunity. The enrolled receiver calls `recvmsg` once. A host can
still observe earlier queue actions, ancillary packet timestamps and the
time at which the read returns. This profile keeps those observations.
A trusted checkpoint-only receiver would require a deployment boundary
that also prevents observation of the underlying queue between checkpoints.

For a finite original execution law, let `h` contain the retained
history at dequeue, including the public queue state, host actions and
existing latch disclosure available by then. Let `o` contain the exact
continuation through the chosen stop, including the return clock. Include
stops before dequeue, pending reads, errors and misses as separate
outcomes. Preserve private recipient results and other application
observations in the joint history. The simulator generates its own path
using only legally available inputs. The table supplied to the proof
is an analysis of those two execution laws.

Write the genuine and simulated joint masses of each distinct pair as
`x = p(h) K(o|h)` and `y = q(h) L(o|h)`. For normalized laws, every
test's advantage is at most **1 − Σ min(x, y)**. This is the exact
total variation distance on the displayed joint state and continuation.
If part of that state is internal, projecting to the observed transcript
can only reduce the bound. Equal conditional clock laws contribute no
additional loss on a matched state. A mismatch at a rare state costs at
most its overlapping mass. A timing law for the clock alone can establish
this conclusion for the clock step only. Later public and private events
still require their joint law.

The deployed evidence supplies individual timestamps. To evaluate this
bound below one uniformly requires a positive lower bound on shared
joint mass across allowed inputs and adaptive host strategies with one
legal simulator. Neither a pair of samples nor a common receiver binary
supplies that lower bound. [Finite dequeue and continuation proof](atomic_receiver_game.rs)

A deployment can also supply a partial timing guarantee. For each retained
history h and exact continuation o, let f(h,o) be any nonnegative lower
bound on the probability of that continuation in **both** arms given h.
Set f to zero wherever the deployment supplies no guarantee. The verified
upper bound on advantage is

`1 − Σ_h min(p(h), q(h)) Σ_o f(h,o)`.

For example, if a set of histories has at least β shared prefix mass and
each has at least γ conditionally shared continuation mass, these histories
alone certify advantage at most 1 − βγ. Both guarantees must apply to the
same histories. Independent lower bounds on marginal queue, return-clock
and private-reply distributions do not establish this premise. For a
clock-only guarantee, other observable events must already be retained
or covered by a separate continuation argument. The witness f is proof
data and adds no simulator input. The signed epochs supply neither β nor
γ uniformly. [Conditional lower-bound proof](atomic_receiver_game.rs)

### A likelihood-ratio bound for the stopped application

Fix a bounded input, an adaptive host and one legal simulator. Include the
host's exact timed observations, the stopping decision, failures and the
addressed recipient's observations in each terminal path. For a given path,
write each original law's probability as the product of its successive
conditional probabilities. Each conditioning history includes the earlier
events on that path. This factorization allows the clock, scheduler, queue
and recipient delivery to depend on one another.

On each certified path, bound the probabilities of each next outcome in both
directions by a factor `rᵢ ≥ 1`. Thus `pᵢ ≤ rᵢ qᵢ` and `qᵢ ≤ rᵢ pᵢ`.
A common public transition costs a factor of one, including a clock sample
whose *conditional distribution* agrees at the matched dequeue history.
Let R bound the product of the factors on every certified terminal path.
Stops can have different numbers of steps. Uncertified paths retain all
their probability mass. Write u and v for their total masses under the
genuine and simulated laws. The bound for every Boolean test is

`advantage ≤ (R − 1 + u + v) / (R + 1)`.

The proof sums over a finite catalog of terminal paths. On a certified
path with masses x and y, the smaller mass is at least (x+y)/(R+1).
Summing counts at least (2−u−v)/(R+1) shared mass. Labels may coincide
across paths, and a test may project to any permitted stopped view.
Applying the bound to the full game requires the certificates to hold
uniformly across allowed inputs and hosts for the same online simulator.
The path catalog is proof data.

For example, a complete certificate with R=2 and u=v=0 gives advantage
at most 1/3. The verified two-tick example attains 1/3 by exchanging the
probabilities 1/3 and 2/3 of two exact return times after the same ready
bit. At R=1 the bound becomes (u+v)/2. A time observed in only one
capture gives no upper bound on its probability ratio across executions.
The current Nitro deployment has no certified R and residual masses that
improve the unconditional application bound. [Path, residual and two-tick proofs](atomic_receiver_game.rs)

### Sender credentials at an exact receive cut

On the enrolled Linux x86-64 host, the notification's credential payload
is 12 bytes. The kernel obtains the sender PID in the receiver's PID
namespace, translates the user and group IDs for the receiver's user
namespace, and passes three four-byte words to the ancillary-data writer
in PID, UID, GID order. The collector now decodes the UID and GID as
unsigned. The previous signed decoder could turn a genuine high ID into
a negative number and reject the notification. A live Unix datagram from
a child with UID 2,147,483,649 and GID 4,294,967,294 returned both IDs
unchanged on this host. [Pinned kernel audit](check_packet_clock_kernel.py) ·
[Receiver](notification_receiver.py)

For a credential payload prefix of n bytes and k consecutive leading
ID fields already known to the simulator at that observation, the first
min(n, 4k) bytes are determined. With just the attributed PID, the first
four bytes need no other sender information. With all three IDs public
in the receiving namespaces, every prefix is determined. Verus proves
reconstruction from the known fields, the observed length and the remaining
bytes. At a matched history that fixes these inputs, emitting the reconstructed
bytes has conditional likelihood factor one. Whether an attributed record
appears, its copied length, exact timing, error flags, and any unobserved
namespace mappings still have to be accounted for. The result grants the
simulator no advance knowledge of sender credentials.

Local socket controls exercised every credential payload length from zero
through twelve bytes, both alone and after the complete packet timestamp.
The six early-cutoff fixture replays still pass. [Prefix proof](atomic_receiver_game.rs) ·
[Socket controls](check_notification_receiver.py)

### Which service ran in the two reader-owned epochs

For the genuine and cover receiver archives, the image replay hashes the
actual 1,206,433,776-byte x86 EIF, inspects both ramdisks, and recomputes
PCR0, PCR1 and PCR2. The command is `/service` and the environment file
is empty. The embedded service matches the ELF checked for the split
deadlines and response-write guards. The embedded 1,192,099,840-byte
weight file matches the Qwen digest in the client policy. The manifest
and model license are checked byte for byte by digest.

The guest kernel, kernel command line, init and NSM module match the
bootstrap evidence from the earlier x86 audit. Its 469-instruction PID 1
control-flow graph has one possible fork and at most one service launch
per execution of init. This reuses the audit's premises about Linux init
selection, successful setup for the launch, valid memory, ABI-preserving
helpers and absence of callback re-entry. Kernel restart behavior, enclave
lifetime across restarts, and host scheduling still need their respective
assumptions. [Bootstrap proof and scope](../padded-x86-nitro/README.md#what-pid-1-does-when-the-service-exits)

Both captured offers pass the pinned signature verifier against their
respective challenges and policies. The module identifier extracted from
each authenticated offer matches the recorded running non-debug launch,
and both launches report the recomputed PCRs. Swapping the two valid
module identifiers fails despite identical image measurements. This
connects the remote service bytes to those two epochs. The reader,
launcher, process census and their timestamps are host-side evidence.

Run `check_receiver_image.py EIF DESCRIBE_JSON PRIOR_SERVICE SERVICE OFFER_VERIFIER`
in the proof environment with `ZDR_VERUS` set. The prior service is the
pinned absolute-poll ELF used by the split-deadline native audit.
[Replay](check_receiver_image.py) · [Image and signed-module results](receiver-image-evidence.json)

### The reader owns the notification socket

When a capture enrolls the separate notification reader, the launcher now
passes a pathname. The child creates the datagram socket, enables credentials
and the requested packet clock, binds the pathname and configures its blocking
receive before announcing readiness. The launcher never acquires the bound
descriptor on this path. The same code serves genuine and cover roles.
Captures that consume the datagram directly still use the launcher's socket.
[Launcher](capture_mailbox_real.py) · [Reader](notification_receiver.py)

The output pipe still carries the byte, sender credentials, exact return
time and (when enabled) the kernel packet timestamp. A host observing this
report can test its timing even without polling the datagram queue. The
host OS can also observe the reader's scheduling and underlying socket.
Changing descriptor ownership supplies no kernel or machine isolation.
It also changes socket lifetime. In a local control, a later send to the
still-linked pathname returned `ECONNREFUSED` after the sole reader exited.
With a borrowed socket the launcher could still receive that later datagram.
The full comparison retains reader exit, pathname removal, and the exact
outcomes and times of any such sender actions. [Lifetime controls](check_notification_receiver.py)

At a permitted stop, let p and q be the probabilities that the report is
available in the two original executions. Fix any predicate on its timestamp.
Among available reports, let a and b be the probabilities it holds. When
a report rate is zero, its conditional value can be chosen arbitrarily.
For the three observable outcomes (absent, predicate true, predicate false),
the optimum advantage is exactly

`max(|p−q|, |pa−qb|, |p(1−a)−q(1−b)|)`.

Verus proves an attaining test and bounds all tests of these three outcomes.
At equal report rates the value is p·|a−b|. With unequal rates it is at
least both |p−q| and max(p,q)·|a−b|. Each of these tests is available in
the full view whenever the report or its absence is observable at that
stop. These are necessary conditions for a deployment bound. No timing
distribution is inferred from an individual report.
[Stopped report proof](public_notification_path.rs)

Two non-debug Nitro epochs exercised the child bind in the genuine and
cover roles. Each pre-cutoff descriptor census found the bound inode on reader
fd 3 and no matching descriptor in the launcher, collector or relay.
Both delivered the private answer `Прив` and attributed byte `01`. The
receiver returned 241,055 ns after the public opportunity in the genuine
epoch and 222,750 ns after it in the cover epoch. Each census is a local
sample over an interval. The signed offers attest
the service. Run `placed_notification_capture.py sample-reader-ownership FOLDER`
during an epoch after its placement sample, and replay the archives with
`check_early_cutoff.py CLIENT --replay OFFER_VERIFIER`.
[Cover census](receiver-owner-accepted-cover-fixture/public-clock.json) ·
[Genuine census](receiver-owner-accepted-genuine-fixture/public-clock.json)

### How much ancillary data the public receiver copies

For an ordinary successful native x86-64 receive of the attributed datagram,
the host's control-buffer capacity determines the returned record lengths.
With credentials enabled and the packet timestamp present first, capacities
below 16 bytes return no control header. At 16 bytes the timestamp header
appears with an empty payload. At 32 bytes its full payload fits. The
credential header first appears at 48 bytes. The next 12 bytes carry the
credential words. At 60 bytes both payloads fit and the kernel leaves
`MSG_CTRUNC` clear. With credentials alone the corresponding completion
threshold is 28 bytes. Both thresholds assume these are the only records
and that no earlier operation has set the flag.

The kernel advances the returned control length through up to four bytes
of trailing alignment after the complete credentials. These bytes keep
their values from the host's destination buffer. This distinguishes the
60-byte completion threshold from the 64-byte aligned allocation used by
the stamped collector. On this path a simulator with the same public
buffer choice and enabled records can reconstruct header presence, copied
lengths, control truncation and returned control length. The actual packet
timestamp, unknown ID fields, partial copies on fault, other records,
whether the read succeeds, and its exact return time remain in scope.

A native socket control compared the complete destination buffer, flags
and returned control length for every capacity from 0 through 80, with and
without a timestamp, for peeking and consuming receives. Run
`cc -std=c11 -Wall -Wextra -Werror -O2 check_notification_control_room.c -o /tmp/v3-room && /tmp/v3-room`
from this directory. [Socket control](check_notification_control_room.c) ·
[Kernel audit](check_packet_clock_kernel.py) · [Layout proof](atomic_receiver_game.rs)

### One blocking receive on the notification socket

The earlier capture reader used a positive Python socket timeout. A
local syscall trace for each possible readiness byte showed a successful
`poll(POLLIN)` followed by `recvmsg`. Even a reader making one Python
receive call could therefore expose a distinct readiness return before
dequeue. Historical captures retain their original observation boundary.

The current Linux reader clears the inherited nonblocking flag and sets
a 250-second kernel receive timeout before announcing readiness. The parent
retains its existing wait limit and the helper restores the previous blocking mode
and receive timeout when it exits. In local traces with bytes 00 and 01,
each child issued one blocking `recvmsg` with no preceding readiness poll.
The receive can time out, encounter an error, or be interrupted. Socket
setup, kernel wakeups and scheduling, other host probes, ancillary packet
stamps, errors and the actual return time remain in the host view.
The kernel timeout does not bound when userspace will next be scheduled.
[Reader](notification_receiver.py) · [Socket and replay controls](check_notification_receiver.py)

In a separate local control the prestarted reader received no datagram.
Its blocking `recvmsg` returned `EAGAIN`, the process exited with status 1
and it emitted no notification byte. The measured duration from process
launch through exit was 251.441 s with the enrolled 250 s socket timeout.
This measurement includes process setup and scheduling.

Two non-debug Nitro epochs exercised the new receiver with the pinned
stack-latch client. During each pending read the host sampled x86-64
syscall 47 on the receiver's enrolled descriptor (fd 3) with blocking
mode enabled. Both epochs delivered byte 01 and the private response
`Прив`. The return samples were 230,870 ns after the public opportunity
in the genuine epoch and 223,291 ns after it in the cover epoch. The
signed offers authenticate the enclave in each replay. The pending
syscall and times are local host observations. They establish neither
a common conditional clock law nor a worst-case overlap probability.

Replay with `check_public_notification.py CLIENT --blocking-receiver --encoder ENROLLED_HELPER --replay OFFER_VERIFIER`.
During a new placed capture, `placed_notification_capture.py sample-blocking-reader FOLDER`
samples the pending syscall after the placement file appears.
[Genuine pending read](blocking-receiver-accepted-genuine-fixture/blocking-receive.json) ·
[Cover pending read](blocking-receiver-accepted-cover-fixture/blocking-receive.json)

### Dequeue can precede an unsuccessful receive

A pending syscall sample records the reader and its descriptor number.
The capture program binds the addressed AF_UNIX datagram socket and passes
that open descriptor to the reader. The archived samples contain neither a
socket inode nor the instant of removal. The boot-image replay checks the
ordinary datagram protocol and its non-peeking queue operation separately.

On the pinned x86-64 kernel the sender passes the receive queue at socket
offset 0xa8 to the tail insertion routine. The ordinary receiver passes
the queue at the same offset to its receive helper. On a given socket
both helpers take the spin lock at queue offset 0x14. With a well-formed
nonempty queue and the peek flag clear, the receiver takes the head,
decrements the queue length, clears the head packet's links, joins its
neighbors and unlocks. A subsequent copy error takes the branch that
releases the removed packet. This establishes the order of those operations
on the inspected branch under ordinary kernel locking and the kernel
calling convention. It supplies no elapsed-time guarantee. [Native queue audit](check_packet_clock_kernel.py)

The stopped-view proof distinguishes a stop before unlink, a stop after
unlink while the read is pending, a failure after unlink and a qualified
return. Once the epoch's notification head has been removed, later modeled
FIFO actions cannot make that notification pending again. A failed copy
or rejected result yields no qualified byte. The host retains its raw
history, including any partial copy, credentials, syscall result and
timestamp. The stage is a proof witness. Its observability and timing
remain part of the original execution laws.

A local control sent an oversized datagram followed by byte 01 to one
named socket. The reader rejected the truncated first result, received
the second datagram, then found the queue empty. This exercises validation
after removal. The kernel copy-error branch was checked in the binary.
[Stopped-copy proof](atomic_receiver_game.rs) · [Receive control](check_notification_receiver.py)

### Repeated timestamps on one addressed packet

A host with access to the receiving socket can inspect the notification
with `MSG_PEEK` before the prestarted reader consumes it. On the pinned
Linux path, an ordinary peek at a nonempty one-byte head with the default
negative peek offset increments a valid packet reference count and returns
the head without unlinking it. On the enrolled nanosecond timestamp path,
the kernel reads the stored packet stamp at offset 0x20. For a positive
stamp the conversion uses integer arithmetic and supplies 16 timestamp
bytes to the control-message writer. A zero field takes a separate path
that samples the clock. The audit assumes ordinary kernel integrity and
a stable stored field through the tracked reads. A socket control for
each readiness value checked two peeks followed by a consuming receive.
All three returned identical timestamp bytes and the expected sender PID.
A subsequent peek found the queue empty.
[Native peek and stamp audit](check_packet_clock_kernel.py) · [Socket control](check_notification_receiver.py)

For one publicly identifiable epoch packet, the stopped transcript can
retain the first complete timestamp exactly. Each later qualified
observation of the same stamp needs only its presence marker. The
verified decoder reconstructs the full transcript and preserves any test
at the chosen stop. It uses only previously observed data and the current
marker. A stop before the first observation requires no stamp. Keep
ambiguous packet identities, changed stamps, partial control messages and
other socket modes raw unless the deployment establishes the required
stability. Matching payload or timestamp alone does not identify a packet.

This removes repeat timestamp values from the joint overlap obligation
under those conditions. It preserves when peeks occur, their number,
failures, the first exact stamp, syscall timings and every other retained
observation. [Stopped timestamp reconstruction](atomic_receiver_game.rs)

### A truncated control message can disclose the exact packet time

For the enrolled little-endian x86-64 receiver, **12 timestamp data bytes
suffice**. The first eight encode seconds. The next four contain the
entire nanosecond field, whose value is below one billion. Bytes 12
through 15 are zero for a positive signed kernel timestamp. The 16-byte
control header is separate. A host can therefore have the exact time
after receiving 28 bytes of control space, even when the kernel flags
truncation and the capture reader rejects the result.

The arithmetic proof follows the positive-input shifts, reciprocal
multiplication and remainder in the installed conversion routine for
every positive signed 64-bit nanosecond count. The native audit checks
how the control writer limits the length, sets the truncation flag and
copies the first eight and next four data bytes. This result applies
when the copy has actually delivered those bytes and the timestamp
record is identifiable. The flag alone establishes neither fact.

Eleven data bytes leave only the nanosecond residue modulo 16,777,216.
For example, times 1,000,000,001 and 1,016,777,217 ns have identical
11-byte prefixes. More generally, after the seconds and k nanosecond
bytes are visible, let m = 256 to the power k. If the host already has
a lower bound lo and upper bound hi on the nanosecond field with
hi − lo < m, the unique completion is lo + ((residue − lo) mod m).
A bound learned only at a later stop cannot justify earlier simulation.

A local socket control peeked with each available timestamp data length
from zero through 16 with both credentials and timestamping enabled.
For each readiness byte every prefix matched the subsequent full read.
For a publicly identifiable stable packet, the simulator can reuse an
exact time recovered from an earlier visible prefix. The first informative
prefix, its timing, truncation, credentials and any other host observations
remain in the comparison. [Arithmetic and stopped replay](atomic_receiver_game.rs) ·
[Native control writer](check_packet_clock_kernel.py) · [Socket controls](check_notification_receiver.py)

### Receiver-ready origin for the public cutoff

In paired, preloaded stack-latch captures with an observed receiver, the
parent first completes the public receiver-ready handshake and samples
the monotonic clock. It fixes the cutoff at that sample plus 210 s and
the notification opportunity 100 ms later. It then prepares the private
input and starts the role-specific reservation. The cover receipt slot
and client use the same absolute cutoff. The genuine client receives
the cutoff through the same public clock setting. Each report retains
the subsequent client launch time as a separate observation.

Previously each role sampled the origin after waiting for its own
worker setup. Even at the same receiver-ready history, an extra second
of setup moved the nominal opportunity by a second. With the new rule
the selected times are functions of the receiver-ready sample. Given
a matched origin, matching an actual observed return requires matching
its delay from that opportunity, including the case of no return at
the chosen stop. Kernel acceptance, scheduler delay and the host's own
observations of setup stay in scope.

For fixed receipt and record completion times, the earlier schedule
can turn a ready result into a miss exactly when their later completion
lies at or after the new cutoff and strictly before the former cutoff.
Actual completions may also change when the schedule changes. No extra
private bit is released. The host has to know its own handshake sample
at scheduling time for the simulator to derive the deadline from it.
[Schedule and strict-cutoff proof](public_notification_path.rs) · [Capture](capture_mailbox_real.py)

Two non-debug Nitro epochs returned the private answer `Прив` and public
byte 01. The observed public origin preceded client launch by
1,697,970,134 ns in the genuine epoch and 1,665,699,604 ns in the cover
epoch. Both cutoff offsets were exactly 210,000,000,000 ns. The receiver
sampled its return 230,915 ns and 408,285 ns after the respective public
opportunities. Under zero assumed clock-offset change, the inferred
packet-time intervals after the opportunity were 143,359–145,932 ns and
325,834–328,136 ns. They are disjoint for these two events. Two events do
not establish a distributional bound in either direction.

Each live host sample checked the launched client's absolute deadline
setting and matched its destination pathname to the datagram receiver in
the socket table via its open descriptor's inode. This evidence is local
to the sampled host and assumes stable pathname binding in the shared
namespace. The signed offers authenticate the enclave. Replay with
`check_public_notification.py CLIENT --receiver-clock --encoder ENROLLED_HELPER --replay OFFER_VERIFIER`.
During capture, collect `sample-public-clock` and `sample-blocking-reader`
with `placed_notification_capture.py` after placement is recorded and before cutoff.
[Genuine clock and socket](receiver-clock-accepted-genuine-fixture/public-clock.json) ·
[Cover clock and socket](receiver-clock-accepted-cover-fixture/public-clock.json)

### Sampling the public launch settings without reading the client environment

Both capture launchers export only the PID, checkpoint deadline and destination
in `public-launch.json`. The clock sampler checks those settings against
placement and the live receiver's socket inode and bound address. Replay
checks the same PID and deadline against the endpoint report, including
the sender credential checked by the receiver replay. This evidence depends
on the trusted launcher supplying the actual launch settings. The offer
signature covers the guest. In the older archives above, the sampler opened
the client environment, which also contained the private role selector.

For a new epoch, use the same `sample-public-clock` and `sample-blocking-reader`
commands. Keep the launch record from the session directory alongside the
clock sample in the replay archive. A missing or conflicting launch record
invalidates a sample tagged `public-launch`. The optional reader ownership
check identifies the launcher by its process relationship to the enrolled
collector and reader. Run `check_early_cutoff.py CLIENT --replay OFFER_VERIFIER`
to replay the two public-launch archives and the earlier controls.
Both delivered `Прив` and notification byte `01`. The receiver returned
221,406 ns after the public opportunity on the genuine path and 229,820 ns
after it on cover. These are two diagnostic executions.
[Genuine launch](public-launch-accepted-genuine-fixture/public-launch.json) ·
[Cover launch](public-launch-accepted-cover-fixture/public-launch.json)

### Publicly late authentication rules out dispatcher entry

Let O be the observed receiver-ready origin. Both stack-latch clients
arm an absolute monotonic wait for one second after the post-authentication
clock sample. Preparation can take longer. Entry into the checkpoint
routine that creates the release thread also requires a successful
clock sample strictly below O + 210 s. The native audit checks both
role-specific comparisons, their successful edges into the routine, the
common wait and its interruption retry, and the expired error branch.
This uses normal control flow, normalized representable clock values,
a common monotonic clock domain and the absolute-sleep contract.

If a public observation already places completion of authentication at
or after **O + 209 s**, the dispatcher cannot start in either arm.
Equality at second 209 suffices. The resulting observation for this
epoch's dispatcher is absence of a send. A zero readiness datagram
would require the dispatcher to have started. The threshold is sharp
from these timing inequalities alone. Earlier authentication allows a
successful entry under the inequalities, although preparation delays
or other failures can still prevent it. When a pending host action keeps
a required handshake frame from reaching the client through the threshold,
the simulator can apply this rule at that public history.

For successful captures there is also a retrospective bound on the
checkpoint clock sample. The serial relay timestamps forwarding the first
handshake message before it forwards the second message needed by the
client. Add one second to the first timestamp for a lower bound. The
timestamp after forwarding the application request is an upper bound,
as is the last nanosecond before the cutoff. Replay of the receiver-clock
fixtures places the genuine sample 2,759,314,036–2,761,382,337 ns after
O and the cover sample 2,727,891,566–2,729,988,112 ns after O. These are
bounds on two completed sessions. The upper bound from request forwarding
becomes available only when the host has observed that event.

The branch rule leaves setup, authentication, early socket operations,
clock errors, private outputs, cleanup and exact timing in the full view.
[Native entry audit](check_stack_notification.py) · [Timing proofs](public_notification_path.rs)

### When a stopped relay must have an empty application-request prefix

Let O be the receiver-ready origin, L a public lower bound on the client's
post-authentication clock sample, and T the time at which the observer
stops. A positive application-request byte requires both L < O + 209 s
and T ≥ L + 1 s. This applies to the first byte of the frame header,
including a header that is never completed. The compiled clients start
their request workers inside the guarded scope. Their thread callbacks
lead to the genuine and cover protocol entries and the shared framed
writer. The result uses normal execution of the pinned clients, the
absolute-wait contract, and comparable monotonic timestamps.

Taking L = O resolves the request prefix throughout the first second in
every epoch. If an observed host action keeps authentication pending
through O + 209 s, the prefix is empty for the rest of that epoch.
Use L only once the host has its evidence. An earlier successful entry
allows a later write, even after the cutoff. The two inequalities are
sharp for the timing model. Actual execution also requires successful
setup, scheduling and I/O.

The stopped-history theorem reconstructs the entire request prefix from
the remaining observations and its value on histories satisfying both
inequalities. Outside that region it reconstructs the empty sequence.
It retains all other observations, including handshake bytes, errors,
stops and exact timestamps. [Verus theorem](public_notification_path.rs)
· [Pinned worker paths](check_stack_notification.py)

### Client descriptor types at an adaptive stop

In the earlier receiver-clock launcher, a successful file-type observation
of either original client descriptor identified the role. Genuine fd 0 was
a pipe and cover fd 0 was a stream socket. Genuine fd 1 was a pipe and
cover fd 1 was a character device. This applied as soon as those descriptors
were installed, before the release opportunity. If such an observation is
allowed and succeeds before the stop with probabilities p and q in the two
arms, testing for the genuine or cover type gives a full-view advantage
of at least max(p, q) against that cover launcher.

The revised receiver-clock capture gives both clients a Unix stream socket
on fd 0 and a pipe on fd 1. The genuine parent preloads the prompt and
half-closes its write direction so the bounded reader can see EOF. The cover
client exchanges its existing owner messages on fd 0. Its private answer
still comes from the addressed owner. This preserves the client's inputs
and the single readiness disclosure.

For the updated descriptors, the file-type field of every successful
query is determined by the descriptor selected by the observer. Verus
proves that reconstructing these fields preserves any test at any stopped
prefix, including one with no successful queries. The result applies
while the original descriptors are installed. Which queries completed,
their order, errors, exact times, flags, queue occupancy, shutdown and
actual I/O stay in the host view wherever observable. In particular, a
host with access to the trusted client's role setting can still identify
the role at launch. [Stopped-view proof](public_notification_path.rs) ·
[Launchers](capture_mailbox_real.py) · [Cover owner](trusted_mailbox_epoch.py)

Two fresh non-debug Nitro epochs returned the addressed text `Прив` on
the fixture prompt `Привет!`. Both clients returned the positive
notification. The placement sampler recorded socket and pipe at two
stops in each epoch. Notification receive returned 244,559 ns after the
public gate on the genuine arm and 248,465 ns after it on the cover arm.
These observations leave the worst-case timing overlap unmeasured.
Replay the signed offers, receipt binding, placement, live deadline
samples and descriptor types with
`check_public_notification.py CLIENT --matched-stdio --replay OFFER_VERIFIER`.
[Genuine epoch](matched-stdio-accepted-genuine-fixture/summary.json) ·
[Cover epoch](matched-stdio-accepted-cover-fixture/owner.json)

### A fixed input record on the open client socket

The fixed-input profile gives the genuine client and the cover client
one 65-byte record on their local Unix stream before launch. The first
byte encodes the bounded prompt length. The next 64 bytes hold the prompt
and zero padding. The genuine owner supplies the private prompt. The cover
owner always supplies the public prompt `hello` and handles the protected
user input separately. Both owners keep the write direction open. The
length byte and the payload stay on the trusted client machine.

The pinned client authenticates the service before calling the shared
reader in either role. The reader requests all 65 bytes, advances over
positive short reads and inspects the encoded length after completion.
A length above 64 takes the rejection path. For lengths 0 through 64 the
reader copies four 16-byte blocks to fixed offsets in the zero-initialized
136-byte template. Verus proves equality of the entire template and its
logical length with the previous EOF-based input representation, for
every byte string in the bound, including malformed UTF-8. Subsequent
validation still decides whether the prompt is admissible.

After a successful preload and before the client's first read, the
original socket holds 65 unread stream bytes in both roles. At an
intermediate cut with s bytes accepted and r consumed from this record,
its unread suffix contains exactly s − r bytes. This establishes a
count of logical stream bytes. Kernel buffer allocation, memory counters,
enqueue time, syscall completion, read progress, and the subsequent
cover coordination still need their own treatment wherever visible. The
fixed record also removes the genuine owner's earlier write shutdown.
The native audit also follows the common notification callback through
its timer return, consuming exchange and single send. The new client
rebuilt identically from a fresh stage. The other address-specific
audits of the previous ELF require rechecking at this pin. [Reader audit and replay](check_preloaded_input.py) ·
[Record and template proofs](public_notification_path.rs)

Stage the client with
`stage_shared_client.py CLIENT_STAGE GENUINE_STAGE --preloaded-input`.
Use the canonical enrolled `mailbox-encode` for the separate protected
cover input. Run `check_preloaded_input.py CLIENT --replay OFFER_VERIFIER`
to check the native reader and the paired fixtures.

Six non-debug Nitro epochs exercised this profile. Both accepted epochs
delivered `Прив` for `Привет!`. Their receive returns were 4,628,824 ns
and 227,067 ns after the public notification gate, genuine and cover
respectively. In both roles the malformed one-byte input and the
1,024-byte overlength input ended after authentication, with no application
frame, private answer or notification. Each overlength owner left 959
bytes unread on the original input pipe. Signed-offer replay and public
retirement checks passed for all six. The two accepted delays do not
establish a uniform timing bound.
[Genuine acceptance](preloaded-input-accepted-genuine-fixture/summary.json) ·
[Cover acceptance](preloaded-input-accepted-cover-fixture/owner.json) ·
[Malformed rejection](preloaded-input-malformed-genuine-fixture/owner.json) ·
[Overlength rejection](preloaded-input-overflow-genuine-fixture/owner.json)

### Request forwarding before the readiness disclosure

The relay can record whether it finished forwarding an application request
within two seconds of forwarding the second handshake frame. It can decide
earlier on request completion or EOF. Give a miss on an epoch that stops
before the second frame. When applying this as a pre-disclosure test, also
stop at the public cutoff and exclude any later events. This uses the
collector's completion timestamp, which already includes the send return.
For the fixed-input ELF the native audit also checks the post-authentication
clock setup and the successful absolute-wait return edges on every ordinary
path into each role's checkpoint coordinator. A failed setup or failed wait
cannot take that path.

Replay of all six fixed-input fixtures places this decision before their
respective cutoffs. The genuine accepted epoch forwarded the request
1,000,740,378 ns after the second handshake frame. The genuine malformed
epoch reached EOF after 1,000,659,400 ns, and the genuine overlength epoch
after 1,000,597,940 ns. The corresponding cover decisions were also
request, EOF and EOF. The development cover owner supplies a private
preparation verdict to its client. Agreement in these examples therefore
cannot establish that an online simulator with only the permitted
disclosures can reproduce this decision.

For any two allowed inputs, fix the same public stopping policy and let
p and r be its genuine request-completion probabilities, with p ≥ r.
Include early stops and failures in the original probabilities. If one
legal simulator's two completion rates differ by at most δ, its worst
error on these two inputs is at least **max(0, p − r − δ) / 2**. This is
also a lower bound on its worst full-view advantage, since the request
test uses only part of that view. Equal laws for all simulator inputs
available by the stop give δ = 0. The later readiness bit supplies no
information at an earlier stop. For a finite coupling, the proof also
takes δ directly from the fraction of rows where the legal histories
and random tapes differ. Any common decision function agrees on the
remaining rows. Applying this across all simulators requires that each
candidate admit the claimed coupling, including its adaptive interactions.
The bound is sharp for two unconstrained
Bernoulli rates at distance at most δ. An online simulator would still
have to realize those rates jointly with the rest of the transcript.

For example, deterministic forwarding versus deterministic silence with
identical legal pre-stop information forces advantage at least 1/2.
The captured outcomes establish neither deterministic rates nor identical
information laws. The bounded valid-UTF-8 theorem rules out tokenizer
rejection on ordinary successful preparation. A comparison within that
domain needs two valid inputs and a difference in their stopped rates.
[Rate theorem](public_notification_path.rs) · [Signed replay check](check_preloaded_input.py)

### Late entry on the fixed-input binary

The fixed-input binary samples the monotonic clock after connecting its
notification socket. The genuine client checks the cutoff in its request
function. The cover compiler inlines the same check in its role entry.
Both require a successful clock read and a sample strictly below the
parsed deadline before calling the coordinator. Equality takes the
expired-checkpoint error path. The native audit follows both coordinator
calls through the request worker's thread callback and into the common
framed writer. This covers a stop after a partial request header.

Let D be the configured deadline and L a public lower bound on the
post-authentication clock sample. The client's absolute wait requires at
least one second after that sample. Under the monotonic clock, absolute
sleep, and normal execution contracts, L + 1 s ≥ D excludes this
epoch's request worker and notification thread. For the receiver-clock
profile D = O + 210 s, so a public lower bound of O + 209 s suffices.
An earlier entry can still forward after D. Handshake I/O, setup delays,
socket connection, EOF timing, worker reservation and retirement all
remain in the application view.

The deadline control runs the same client with D set to the pre-launch
sample plus one second. A serial relay forwards the first handshake
frame before it can send the second frame required for authentication.
Its first forwarding timestamp plus one second therefore lower-bounds
entry. The control uses this observed order independently in each
epoch, without conditioning on a failed tokenizer or a late response.
[Native audit and signed replay](check_preloaded_input.py) ·
[Timing theorem](public_notification_path.rs)

Four fresh non-debug Nitro epochs authenticated with the valid fixture
prompts `hello` and `Привет!`, each on genuine and cover. In all four
epochs the earliest permitted entry was already 63.57–64.49 ms past the
short cutoff. Each transcript ended at the handshake. The cover owner
accepted both prompts, and neither role produced an application frame,
notification or private answer. Replay checks the signed offers, the
complete relay prefix and the public retirement outcomes. These are
one-second deadline controls. They do not estimate the frequency of late
entry in a 210-second deployment.
[Genuine ASCII control](preloaded-input-cutoff-ascii-genuine-fixture/owner.json) ·
[Cover UTF-8 control](preloaded-input-cutoff-utf8-cover-fixture/owner.json)

### Skip private preparation on a publicly impossible release

The early-cutoff profile compares the authenticated client's absolute
wait target T with the configured public cutoff D before looking up the
client role. If T ≥ D, it performs the existing absolute wait and exits
through the common error path. It never enters either role, reads the
65-byte stdin record, starts the private tokenizer, queries the cover
owner, or starts a notification thread. Input preloading and reservation
setup have already taken place. If T < D, the client proceeds through
the usual role path and the later checkpoint check still applies.

For an unchanged epoch deadline and normalized monotonic timestamps,
an entry time E with T ≤ E < D exists exactly when T < D. Verus checks
this equivalence and the division by one billion used in the linked
x86-64 comparison over the entire unsigned 64-bit deadline domain.
The native audit checks the wait target's handoff from authentication,
the seconds and nanoseconds comparison, the expired wait and error
return, and the successful edge that guards both the role lookup and
role-specific calls. At the later check in each role, a successful monotonic
clock sample strictly below the deadline guards the call to its coordinator.
A separate clean build reproduced the client byte for byte.

Both coordinators use the same notification thread start. Its linked
callback waits on the public timer, exchanges the slot once, and attempts
at most one nonblocking one-byte send. The receiver can observe the exact
return time and the packet timestamp. The common callback establishes
the send rule. The deployment still needs to bound how private work changes
the queue state, scheduling and clock law at dequeue.

The added public configuration read and comparison
have observable costs. A marginally timely epoch can still miss.

For a legal observer that already bounds the arm sample by [L,U], the
early branch is certain when L + 1 s ≥ D and impossible when U + 1 s < D.
A straddling interval allows both outcomes. The exact arm sample is not
automatically available to the simulator. At a matched residual history,
an observed difference in the skip decision can only occur on a
straddling interval with different branch outcomes. This retains the
exact clock observations, role-lookup timing where reached, owner socket
reset, host EOF, retirement and recipient outcomes in the residual.
The compiled comparison also branches on whether the seconds match.
The proof of its Boolean result does not erase that control flow from
a host that can observe it.

In four non-debug Nitro controls with a one-second cutoff, both
`hello` and `Привет!` missed in both roles. The cover owner received
no preparation cue and left all 5 or 13 raw prompt bytes unread. It
observed a local stream reset on client exit in both cases. All four
signed transcripts ended after authentication and public retirement
completed. These controls exercise a known-late prefix; they do not
give its probability under the standard 210-second cutoff.
[ASCII cover](early-cutoff-ascii-cover-fixture/owner.json) ·
[UTF-8 cover](early-cutoff-utf8-cover-fixture/owner.json)

With the ordinary 210-second cutoff, both roles delivered the private
answer `Прив` to `Привет!` and the attributed readiness byte `01`.
The receiver returned 168,678 ns after the public release opportunity in
the genuine epoch and 237,688 ns after it in the cover epoch. These are
two observed delays. Replay retains the raw packet timestamps, the pending
receiver sample, the exact return observations and the signed public offers.
[Genuine run](early-cutoff-accepted-genuine-fixture/summary.json) ·
[Cover run](early-cutoff-accepted-cover-fixture/owner.json)

Stage with `stage_shared_client.py CLIENT_STAGE GENUINE_STAGE --early-cutoff`.
Use the canonical mailbox encoder from the fixed-input profile.
Run `check_early_cutoff.py CLIENT --replay OFFER_VERIFIER` to check the
linked branch and the captured epochs.
[Native audit](check_early_cutoff.py) · [Time and stopped-test proof](public_notification_path.rs)

### One receive opportunity with a hidden queue

Consider a trusted receiver that exposes one opportunity at a public checkpoint.
Condition on the same reached public history, including the readiness bit already
available to the simulator. The receiver can report that bit or absence.
Let `p` be the genuine conditional probability of reporting the bit. Suppose
a public interval `[lo, hi]` covers `p` for every admitted private input
consistent with that history. One simulator can choose presence with probability
`(lo + hi)/2` and, on presence, use the existing bit.

For any test of the complete stopped view, let `ea` and `eb` bound the
differences in conditional acceptance probabilities after presence and absence,
respectively. These continuations include the exact observation time, later
host actions and the private recipient's outcome. Verus bounds the acceptance
gap at this history by **(hi − lo)/2 + p·ea + (1 − p)·eb**. The proof expands
the gap into a difference in the presence probability and two conditional
continuation differences. When the continuation laws match, the half-width is
sharp if both endpoints can occur at this same public history. Testing presence
alone forces at least that error against one endpoint. Without knowledge of
the presence probability the sharp interval-only contribution is 1/2. If
presence is determined by the public state and latched bit, it is zero.

This calculation requires a legal simulator for each continuation and a
publicly usable interval. It conditions on reaching a matched history. Any
differences before the checkpoint, including stops before reaching it, still
count in the application game. For the current socket profile those include
host queue probes and packet timestamps whenever visible. No trusted
checkpoint-only deployment or uniform continuation error is certified here.
[Verus implementation](public_notification_path.rs)

### Fixed-size receiver report on the launcher pipe

After a successful notification receive, the reader makes one 57-byte
write to the launcher's pipe. Both clock modes use the same little-endian
layout. The fields are the two monotonic samples, readiness byte, sender
PID/UID/GID, packet seconds and nanoseconds, realtime sample and final
monotonic sample. Without packet-clock collection the four clock fields
are zero. The launcher validates the size, decodes the fields and applies
the existing event and sender checks. Keeping seconds separate preserves
the full nonnegative signed-64-bit kernel seconds domain. Historical JSON
capture files still use the same decoded event format.

For an ordinary fresh pipe with one writer, the six-byte startup greeting
and this report together fit in a single page. Verus proves that once the
greeting occupies a mergeable page, any sequence of ordinary drains before
the report leaves sufficient capacity, even with just one pipe slot and a
page of exactly 63 bytes. Linux controls cover all seven possible greeting
prefix lengths on a one-page pipe. The fixed width removes the previous
dependence of the write count on decimal field lengths. On this path the
simulator need not predict a capacity stall caused by the greeting alone.
The host can still observe the report bytes, read prefixes, publication
and return times, a missing report, pipe closure, and scheduling or faults.
The lemma does not cover interference that changes the pipe contents or
buffer metadata outside ordinary drains.
[Reader](notification_receiver.py) · [Pipe admission proof](pipe_pages.rs) ·
[Linux controls](check_notification_receiver.py)

A read can stop inside either of the first two timestamp words. If the
authorized history already places a sample in an inclusive interval
[lo, hi], k low bytes identify the exact sample whenever hi − lo is
strictly less than 256 to the power k. Verus checks the reconstruction
formula. At an interval width of exactly one modulus, both endpoints
have the same residue. For example, the first eleven report bytes contain
the first timestamp and three bytes of the return time. If the host already
knows a return-time interval narrower than 16,777,216 ns, this prefix
reveals the entire return time. Otherwise the proof retains the observed
residue and any remaining uncertainty. [Stopped clock proof](atomic_receiver_game.rs)

In two non-debug Nitro epochs with the ordinary 210-second cutoff, the
genuine and cover clients both delivered `Прив` for `Привет!` and the
attributed readiness byte `01`. After startup, the reader in each epoch
was traced through exit. Its only observed write requested 57 bytes on
descriptor 1 and returned 57. The host-side samples identified that
descriptor as a write end of the same pipe for which the launcher held a
read end. The other enrolled processes held no descriptor for that pipe
at the sample. The receiver source digest is a host-side file observation.
The guest's signed module identifies the remote service in each epoch.

The genuine receive returned 361,085 ns after the public release opportunity.
The cover receive returned 472,842 ns after it. Both observations include
tracer effects. CPU placement kept the notification task on CPU 0, while
all 60 CPUs allowed for private work shared its last-level cache and NUMA
node. This placement does not establish an independent dequeue clock.
Replay the epochs with `check_early_cutoff.py CLIENT --replay OFFER_VERIFIER`
and select `--fixture fixed-report` for the measured-image replay.
[Genuine write](fixed-report-accepted-genuine-fixture/report-write.json) ·
[Cover write](fixed-report-accepted-cover-fixture/report-write.json) ·
[Image and signed epochs](fixed-report-image-evidence.json)

### Notification placement and resource control on the capture host

On December 4, 2026, all 62 online Linux CPUs reported the same L3
sharing list (`0,2-32,34-63`) and the same NUMA node (0). Linux reserved
CPUs 1 and 33 for Nitro. Running CPUID while pinned separately to every
online CPU returned maximum basic leaf 0x1b, zero for both bits 12 and
15 of CPUID.(7,0).EBX, and zero for CPUID.(0x10,0).EBX. The running
kernel, `6.18.62-127.179.amzn2023.x86_64`, has
`CONFIG_X86_CPU_RESCTRL` disabled. Its registered filesystems omit
`resctrl`. These observations rule out choosing a different guest-visible
L3 or NUMA node by changing affinity on this host. The guest also exposes
no Intel RDT allocation resource for setting cache-way masks. Hidden
hypervisor placement remains unknown.
[Intel RDT enumeration](https://cdrdv2-public.intel.com/874250/253669-090-sdm-vol-3b.pdf#page=217) ·
[Linux resource-control interface](https://docs.kernel.org/filesystems/resctrl.html)

For a deployment with multiple domains, specify `--require-disjoint` on
both the relay and capture invocations of `placed_notification_capture.py`.
Before starting either child, this option checks the notification CPU's
domains against the topology reported from every private CPU. The
capture samples them again after the active thread-affinity observations.
Replay with `check_pair(cover, genuine, pin, require_disjoint=True)`
checks both epochs and rejects historical records missing that evidence.
Ordinary paired replay still accepts the original shared-domain captures.

The strict launch refused this host. A synthetic split-domain record
exercised successful replay, and an inconsistent reverse cache-domain
record failed. A successful check on suitable hardware establishes CPU
eligibility at the observations. Physical page placement, DMA, remote
coherence traffic, kernel scheduling and actual notification times
remain in the application proof. [Capture and replay](placed_notification_capture.py)

### Replay the fixed-round recipient pair

From the repository root, set `build` to a fresh absolute build directory,
`bundle` to an existing scratch directory, and `bootstrap` to the bootstrap
EIF identified in [the image manifest](fixed-round-recipient-image.json).
Use the repository proof environment with Python 3.11 or later and the
pinned checkpoint in `.tools/qwen3/weights.bf16`.

```bash
p=proof/v3-oblivious-inference
bash "$p/build.sh" "$build" --fixed-round-recipient
target="$build/output/target"
bin="$target/x86_64-unknown-linux-gnu/release"
service="$target/x86_64-unknown-linux-musl/release/nitro-service"
python3 -B proof/padded-x86-nitro/image.py "$bootstrap" "$service" \
    .tools/qwen3/weights.bf16 "$bundle/service.eif"
tar -C "$bundle" -xzf "$p/fixed-round-recipient-fixture/epochs.tar.gz"
source scripts/env.sh
python3 -B "$p/canonical_candidate_replay.py" "$bundle/service.eif" \
    "$bin/examples/verify-public-offer" "$bin/nitro-client" "$bin/mailbox-encode" \
    "$bundle/fixed-genuine" "$bundle/fixed-cover" \
    --candidate-profile fixed-round-recipient-v1 --fixture-case cyrillic \
    --reference-binary "$bin/examples/v3_private_record" \
    --private-prompt "$bundle/recipient-cyrillic"
```

Replay checks the signed sessions and recomputes the addressed answer
using sealed weights. The receipt-relative read windows use nanoseconds.

The same build produces `examples/v3_preloaded_recipient` for profile
`preloaded-recipient-v1`. Its `prepare` and `encode-input` commands
consume one length byte and 64 payload bytes. A producer can keep the
input pipe open after writing the complete envelope. The owner and replay
select the format by the explicitly enrolled profile. Run the linked
reader check from the repository root:

```bash
python3 -B "$p/check_preloaded_recipient.py" "$bin/examples/v3_preloaded_recipient" \
    "$bin/examples/v3_private_record"
```

Run `bash proof/v3-oblivious-inference/verify_canonical_client.sh --preloaded-recipient`
for the strict staged inference proof and the complete-envelope refinement.
The refinement calls the staged tokenizer and wire encoder. Its equivalence
theorem compares the full 1,052-byte output for all unused padding values
and all pairs of rejected inputs. The linked reader check exercises the
measured helper separately, including input held open after the final byte.

To replay the preloaded recipient captures, use the same image, verifier,
client and encoder from the run above. Extract the second archive into
a fresh directory and supply the corresponding addressed helper:

```bash
mkdir "$bundle/preloaded"
tar -C "$bundle/preloaded" -xzf "$p/preloaded-recipient-fixture/epochs.tar.gz"
r="$bundle/preloaded"
python3 -B "$p/canonical_candidate_replay.py" "$bundle/service.eif" \
    "$bin/examples/verify-public-offer" "$bin/nitro-client" "$bin/mailbox-encode" \
    "$r/preloaded-genuine" "$r/preloaded-cover" \
    --candidate-profile preloaded-recipient-v1 --fixture-case cyrillic \
    --reference-binary "$bin/examples/v3_preloaded_recipient" \
    --private-prompt "$r/recipient-cyrillic"
```

For `verified-recipient-v1`, the same build creates
`"$bin/v3-verified-recipient"` from the checked preparation source and
the locked recipient manifest. Check it with the independently pinned
ordinary helper:

```bash
python3 -B "$p/check_verified_recipient.py" "$bin/v3-verified-recipient" \
    "$bin/examples/v3_private_record"
```

The enrolled-table proof of the tokenizer branch is in
`preloaded_candidate.rs`. The application verifier includes that proof
and mutations of the invalid-input mask and prepared request.

The linked check also reconstructs the control flow of a full merge-table
lookup in this helper. The tokenizer searches 151,387 rows by visiting
both children of each midpoint, including empty intervals. Each midpoint
reads four words at public offsets. The check counts 15,744,269 x86
instructions per lookup.

To replay the verified helper's 64-byte boundary case on the cover path,
extract the captured epoch and pass the rebuilt helper as the reference:

```bash
mkdir "$bundle/verified"
tar -C "$bundle/verified" -xzf "$p/verified-recipient-fixture/epoch.tar.gz"
python3 -B "$p/canonical_candidate_replay.py" "$bundle/service.eif" \
    "$bin/examples/verify-public-offer" "$bin/nitro-client" "$bin/mailbox-encode" \
    "$bundle/verified/verified-boundary-cover" --candidate-profile verified-recipient-v1 \
    --single-role cover --fixture-case boundary64 --reference-binary "$bin/v3-verified-recipient"
```

The same native check follows the 261-word addressed buffers into the
record-wide reducer and checks the linked loop bounds, call targets,
table contents and two-run address analysis. It reports 781 lookups
and 12,306,838,201 instructions per completed reduction. Its separate
bound for packing before reduction is 28,648,171 through 28,671,688
instructions over control-flow paths consistent with the proved event
order. This range includes the packing stores. The following serializer
takes 1,381 instructions. For each ordinary packing-caller instruction the
checker also reconstructs the data addresses from the instruction pointer
and the entry stack and view addresses. This covers the descriptor saved
and reloaded across calls. Controls exercise an indexed load, a partial
overwrite of the saved pointer, overlapping vector and callee writes,
and a callee whose writable argument has unknown provenance. Different
prompt-dependent branch paths can still produce different observations.

Fresh verified-recipient captures place the live readiness socket under
a mode-0700 directory inside the container. To require the trusted
supervisor's directory and receiver evidence during replay, pass
`--require-private-notification`. Earlier captures of this profile
predate the private directory and replay with the original command.

The archived genuine 64-byte boundary run exercises this directory on
non-debug Nitro. Extract it in a fresh directory and replay the signed
offer and supervisor evidence together:

```bash
mkdir "$bundle/private-notice"
tar -C "$bundle/private-notice" -xzf "$p/verified-recipient-fixture/private-notice-genuine.tar.gz"
python3 -B "$p/canonical_candidate_replay.py" "$bundle/service.eif" \
    "$bin/examples/verify-public-offer" "$bin/nitro-client" "$bin/mailbox-encode" \
    "$bundle/private-notice/private-notice-genuine" --candidate-profile verified-recipient-v1 \
    --single-role genuine --fixture-case boundary64 --require-private-notification
```

### Fixed-position tokenizer packing

The measured `fixed-position-recipient-v1` profile packs the normalized
record in 261 iterations. Each iteration reads one segment schedule row,
runs the piece-length scan, and performs a masked store. Ordinary piece
starts use their segment window. Special-token starts, continuation bytes
and padding use an empty window for the scan. The scan still performs its
fixed work. The store scans the destination slots even on iterations that
emit nothing. Verus proves that the resulting 262 slots, including the
sentinel, represent the specified partition of the normalized bytes.

From the repository root, with the proof toolchain loaded, run:

```bash
p=proof/v3-oblivious-inference
bash "$p/verify_canonical_client.sh" --preloaded-recipient --fixed-position-packing --application
bash "$p/build.sh" "$build" --fixed-position-recipient
python3 -B "$p/check_fixed_record_pack.py" "$build/output/target/x86_64-unknown-linux-gnu/release"
```

The linked checker matches the measured client, mailbox encoder and verified
recipient. For each, the caller executes 39,711 instructions. Including
the three called kernels gives 28,679,502 instructions per pack. The
following reduction executes 12,306,838,201 instructions and serialization
executes 1,381. These counts cover ordinary completion with the bounded
record and the enrolled tables. They exclude normalization and operating
system observation. The fixed-position profile has its own service, client
policy and enclave measurements.

On the same three binaries the checker also follows the calls preceding
packing. Normalized-byte emission visits 165 scalar slots and scans all
261 byte destinations for each. Category classification visits every byte
position and searches both children of each public Unicode range tree.
Added-token recognition checks the enrolled literal table at every position.
The segment builder then traverses the 261 rows in reverse order.
Before emission, the checker follows the decomposition-table traversal for
133 input rows, four combining-class lookups and insertion sweeps per row,
and 165 composition rounds. With the admitted canonical input, public
capacities, and successful normalization, the emission caller itself takes
3,538 instructions, counting each call once. The counts above for packing
and reduction expand two of those calls.

The verified recipient's outer preparation and its token envelopes can also
be checked against the ordinary helper:

```bash
bin="$build/output/target/x86_64-unknown-linux-gnu/release"
python3 -B "$p/check_verified_recipient.py" --fixed-position \
    "$bin/v3-verified-recipient" "$bin/examples/v3_private_record"
```

The outer routine executes 7,416 instructions when its tokenizer call is
counted once and its wire encoder is expanded. Composing the native checks
into a complete tokenizer trace still requires accounting for library calls,
their memory operands and public address layout at stage boundaries.

Replay the two fixed-position Nitro captures on the 64-byte arithmetic
fixture using the fixed-position image and release directory:

```bash
mkdir "$bundle/fixed-position"
for role in genuine cover; do
    tar -C "$bundle/fixed-position" -xzf "$p/fixed-position-recipient-fixture/$role.tar.gz"
done
python3 -B "$p/canonical_candidate_replay.py" "$bundle/service.eif" \
    "$bin/examples/verify-public-offer" "$bin/nitro-client" "$bin/mailbox-encode" \
    "$bundle/fixed-position/fixed-pack-genuine" "$bundle/fixed-position/fixed-pack-cover" \
    --candidate-profile fixed-position-recipient-v1 --fixture-case boundary64 \
    --reference-binary "$bin/v3-verified-recipient" --require-private-notification
```

The fixed-position captures also bracket each private read relative to
the readiness receipt. By +400.5 ms the genuine recipient had completed
two reads, returning the three bytes `32 20 2b` in hex. The cover
recipient could have completed zero or one read by that stop. Its second
read began at +400.895128 ms. Both publishers had completed the write.
Replay those endpoint comparisons with
`python3 -B -m unittest test_dispatcher_reads` in this directory.

For any serial sequence of bracketed read returns and a fixed stop, the
entire returned-chunk prefix falls in a set of at most two histories.
Taking all start times or all end times as the return instants realizes
each endpoint under the bracket constraints. An empty returned chunk
records EOF. For any test of those histories, choosing the accepting
endpoint wherever possible gives the exact upper acceptance mass for a
given finite weighted law of brackets. Choosing the rejecting endpoint
wherever possible gives its lower mass. Subtracting the opposite endpoints
of the genuine and cover laws bounds the signed difference in acceptance
probability. The two archived runs supply individual brackets. Applying a numerical bound to
deployment requires the actual run laws or certified bounds on their
mass. [Stopped read proof](recipient_return_brackets.rs)

For fixed-position packing the native checker resolves the library calls in
canonical ordering and byte emission using the ELF indirect relocations.
Ordering clears its 3,192-byte and 1,320-byte arrays before and after use.
Emission clears two 2,088-byte arrays and one 1,044-byte array before and
after use, and copies 1,044 bytes to the caller's output.

The checker follows both glibc resolvers and checks all 13 selectable copy
implementations and all 12 fill implementations in each pinned binary.
Given equal argument addresses, lengths, CPU feature configuration, libc
thresholds and transaction state, the architectural branches and accessed
addresses agree even when the copied bytes differ. This includes the three
alignment jump tables in the SSSE3 copy, masked stores and repeated string
instructions. The check assumes valid disjoint live buffers and return stack,
ordinary uninterrupted execution and equal public address layout. It does
not establish elapsed time or the likelihood of an interrupt at a given PC.

The same checker binds the added-token recognizer's two 262-byte clears
and 261-byte window copy at every public offset. The copy always starts at
the normalized allocation base. The private offset affects the subsequent
shift computation. The checker also follows the canonical request's public
capacities through preparation and selection, covering initialization of the
output and scratch buffers and their cleanup on the successful path.

The emission replay executes all 3,538 instructions of the bounded caller
with symbolic input buffers and a private normalized length in 0 through
261. It determines loop exits from the register computations. Each explicit
load or store must resolve to a public address. Byte-level stack tracking
preserves partial overwrites and distinguishes a buffer pointer from its
length. The checker verifies the six fields of the packer's input view,
the schedule produced for those bytes, all 262 initial token slots, and
the handoff from packing to reduction to serialization. It follows the
serialized IDs to the caller's output and checks the three library wipes
on return. Each callee is summarized by its input and possible writes,
with canonical normalization success supplied by the source proof. Controls
substitute a private index, swap the category pointer with the raw byte
pointer, and feed the serializer the wrong array.

On the canonical UTF-8 input used by the bounded path, the linked formatter
executes 6,551 instructions, including its entire suffix-placement sweep.
The check follows the original buffer pointer and its length plus 69 bytes
of template text into the selected tokenizer. Request preparation executes
56 caller instructions, and selection executes 77 caller instructions. Both
counts treat each call as one instruction. The selector passes the private
composed-scalar count, the original output pointer and the public 261-slot
capacities to the emission caller.

The native packer also tracks the provenance of its argument pointers across
all 261 iterations, including overlapping stack writes and the writable
ranges of calls. Each piece-length call receives a descriptor at a public
stack offset. Its field at byte 32 still points to the original 261-row
category allocation. The shifted slice fields and the logical start and
length may differ. The read and store calls use the physical loop counter,
the original schedule and the original raw and output allocations.

Given that descriptor, the linked piece-length routine passes it to three
gathers and four scans. A two-run instruction analysis checks branch
conditions and data addresses with private row contents and logical indices.
The four scan modes follow their actual jump-table entries and write into
the caller's four result buffers. Negative controls substitute the shifted
category pointer for the allocation base and a private index for the gather
counter. These checks use the successful slice bounds from the source proof
and the same public address layout and SysV call assumptions as the caller.

The checker uses Z3 from the proof toolchain (`VERUS_Z3_PATH` can select
the executable) to lift one arbitrary native packer iteration to bitvectors.
It checks the zero initial endpoints, derives all six fields of the piece
window from the packed schedule word, and proves all nine unsigned
slice-failure conditions false. It also checks the next piece, segment and
literal endpoints, output index and group, and the endpoint bounds needed
at the next iteration. Rows outside a new segment boundary may contain any
bits. At a new segment boundary the proof uses the source schedule contract,
and for a nonempty window it uses the verified piece-width range. Reversing
a bounds branch or changing the start mask yields a solver counterexample.

For canonical preparation, the checker derives the selector's incoming
stack arguments relative to the entry of `prepare_read`. The scalar and
byte scratch areas occupy disjoint fixed regions of that frame. The
ordering caller receives the formatted template and scalar buffer, and
composition receives the ordering result's private scalar count. Emission
receives the same scalar and byte buffers, the composition result's count
and the original output allocation.

The linked ordering caller executes 16,185 instructions with each call
counted once. Its replay keeps the formatted length and row data private,
checks all six fields read in each of 133 decomposition rows, and requires
532 combining-class lookups and 532 insertions into the original ordered
buffer. It follows the 165 destination writes and the two scratch wipes.
The successful return edge uses the verified canonical capacity contract.
The replay assumes a common incoming stack and argument layout, disjoint
live allocations and the callee write contracts. Mutation controls change
a row index to a private value and pass the decomposition buffer to insertion.

For the subsequent composition stage, the two-run register and stack
analysis checks each branch condition and effective address in the bounded
caller, its fixed store sweep, the pair operation and both recursive table
lookups. It propagates the public scalar-buffer pointer, capacity and tree
bounds across calls with private scalar values, private count and private
merge positions. The table and capacity proofs exclude the panic stubs.

### Ordering with a verified capacity bound

The `--admitted-ordering` tokenizer uses the existing proof that the
canonical formatted input has at most 165 decomposed scalars. Its ordering
routine returns the scalar count directly. Callers with arbitrary scratch
capacity still receive the checked result and the same scratch-capacity
error. Both routines share the batch insertion and masked copy.

```bash
p=proof/v3-oblivious-inference
bash "$p/verify_canonical_client.sh" --preloaded-recipient --admitted-ordering --application
bash "$p/build.sh" "$build" --admitted-ordering-recipient
```

The candidate's native checker follows the count from the ordering return
register into composition, replays every ordering caller instruction and
compares recipient envelopes with the pinned ordinary encoder. The
candidate executes 13,781 ordering caller instructions, compared with
16,185 for the fixed-position recipient. These are architectural counts
with each callee counted once. All 532 lookup and insertion pairs remain.
The three candidate ELF digests are separate from the deployed Nitro
profile. [Verified canonical ordering](admitted_ordering.rs) ·
[Candidate ELF checker](check_admitted_ordering.py)

The same candidate uses the verified UTF-8 capacity bound in byte emission.
The source proof checks all 940 composition rows and establishes that the
live composed scalars fit in 261 bytes. The emitter reads all 165 scalar
slots and scans all 261 byte positions for each slot. A mask selects live
bytes and advances the logical output length. The compiled checker treats
that length and the scalar count as private and checks branch conditions
and memory addresses in the emitter and placement routine. It also replays
the 3,534 instructions in the caller that passes the byte count to packing
and reduction, counting each call once. [UTF-8 emitter](admitted_bytes.rs)


The preloaded candidate uses the same compiled record preparation in the
genuine and cover clients, the mailbox encoder and the verified recipient.
Every complete record runs the validation and canonicalization scans,
tokenizer, 261-word serializer and 1,052-byte output mask, including records
with lengths 65–255 or malformed UTF-8. The cover owner receives its private
preparation cue for oversized records as well. Both roles still require
admission before sending a request. In the mailbox encoder the input stream
is first read to EOF or the 65th byte. I/O failures and incomplete records
are outside the fixed computation. [Preparation checker](check_refused_records.py)

After preparation, the candidate client keeps admission as a boolean through
the scratch wipes and the public absolute release wait. On successful I/O
and wait, the genuine role tests admission and the cover role tests both
admission and the owner's decision byte. A semantic refusal uses a zero-size
error value. The native checker follows those instructions and resolves the
wait to the monotonic absolute sleep, including retries on interruption.

The admitted-ordering checker now follows the same candidate ELF through
decomposition, combining classes, composition, UTF-8 emission, Unicode
category lookup, added-token recognition, segment scheduling, packing,
BPE reduction and serialization. Ordering takes 40,001,174 instructions
including decomposition and all 532 lookup and insertion pairs, counting
each of its four libc fills as a call. Composition takes 24,081,445
instructions including the 165 class, pair and store calls of each kind.
The literal recognizer checks all 26 model tokens. Its native address and
branch checks allow both the input bytes and the remaining live length
to differ between runs. In all three executables the 261-slot
category scan takes 22,823,122 architectural instructions. Fixed-position
packing takes 28,679,502 including its callees. Reduction takes
12,306,838,201 and serialization takes 1,381. The caller replay checks
the buffers and lengths passed from packing into reduction and from
reduction into serialization. The native library audit assumes equal CPU
features, address layout and library configuration across executions.
[Compiled candidate checker](check_admitted_ordering.py)

For canonical ordering, bit-vector induction checks both 165-row sweeps
for arbitrary old rows, scalars, combining classes and eligible insertion
positions. Equal classes retain their order. A starter appends at the
current length. On the admitted and bounded entry points, the caller
constructs each record from the four decomposition parts per batch slot
and their class lookups, increments the used count only for a present
part with room, and copies exactly the live low scalar words to caller
storage. The bounded entry also accumulates overflow and returns the
error discriminant on overflow or a short destination. Six corrupted
instruction controls exercise the insertion, both batch folds and both
copy paths. This uses the separately checked pack, scan, class and libc
contracts, and the disjoint buffers required by the Rust ABI.
[Compiled ordering value proof](check_ordering_values.py)

The native BPE reducer initializes its 261 cache rows from adjacent packed
tokens. After a merge, the native cache sweep reads the compacted groups
and writes each internal edge's rank and token. For an arbitrary physical
edge, an SMT array proof equates those words to the pinned table lookup on
the two tokens now adjacent at that edge. The induction covers the first
and last edges, the padding sentinel, a round with no winner, and
preservation of previously refreshed rows. Five instruction mutations
change an input token, a cached field, the internal-edge test, or the
side from which a replacement pair is taken. The proof uses the compiled
compaction and gather contracts, the table wrapper's two-register result,
and the Rust ABI's separate cache, slot and scratch allocations.
[Compiled BPE cache proof](check_reducer_cache_values.py) ·
[Native refresh instructions](check_reducer_rows.py)

Both client roles publish each successfully received response to their
checkpoint slot under the mutex. Both sample the monotonic clock and store
the response with an eligibility bit. The reader requires qualification
and a sample strictly before the deadline. This removes a skipped lock,
clock read and slot write on an unqualified response. Status and response
length can still affect the instructions used to compute qualification.
[Publication implementation](checkpoint_publication.rs) ·
[Checkpoint proof](readiness_checkpoint.rs) ·
[Compiled publication checks](check_refused_records.py)

The native validator and formatter each scan the 64 user positions in
reverse. For each compiled loop, the bitvector checker lifts one arbitrary
iteration with four unconstrained input bytes, the private length and all
four incoming suffix-validity bits. It checks the new bit and the three
shifted bits against the UTF-8 recurrence proved in Rust. This covers
truncation, overlong scalars, surrogates and the U+10FFFF limit. Changing
the surrogate check in either loop preserves its addresses and instruction
count and fails the value check. [Native UTF-8 refinement](check_record_utf8.py) ·
[Source recurrence](fixed_utf8.rs)

The input mask refinement covers each of the 136 backing bytes for every
selected length from 0 through 64. The suffix refinement covers each of
the 52 bytes written by a SIMD iteration for both mask values. It rejects
a changed mask operation even when the number and addresses of the
accesses agree.

The `uniform-publication-recipient-v1` enrollment uses the admitted-ordering
build with the shared checkpoint publication path. To replay the paired public
fixture, set `bootstrap` to the campaign bootstrap EIF, `build` to a fresh
build directory and `bundle` to an empty scratch directory. From the repository
root in the proof environment, run

```bash
p=proof/v3-oblivious-inference
bash "$p/build.sh" "$build" --admitted-ordering-recipient
t="$build/output/target"
b="$t/x86_64-unknown-linux-gnu/release"
python3 -B proof/padded-x86-nitro/image.py "$bootstrap" \
    "$t/x86_64-unknown-linux-musl/release/nitro-service" \
    .tools/qwen3/weights.bf16 "$bundle/service.eif"
for role in genuine cover; do
    tar -xzf "$p/uniform-publication-recipient-fixture/$role.tar.gz" -C "$bundle"
done
source scripts/env.sh
python3 -B "$p/canonical_candidate_replay.py" "$bundle/service.eif" \
    "$b/examples/verify-public-offer" "$b/nitro-client" "$b/mailbox-encode" \
    "$bundle/genuine" "$bundle/cover" --candidate-profile uniform-publication-recipient-v1 \
    --fixture-case boundary64 --require-private-notification --reference-binary "$b/v3-verified-recipient"
```

In these two non-debug runs, both recipients returned `2 +` and then EOF.
The publication gate occurred 500.389255 ms after the public cutoff in
the genuine run and 500.382378 ms after it in cover. The two readiness
receipts were observed 101.832039 ms and 100.695360 ms after cutoff,
respectively. At a stop 400.5 ms after the observed receipt, the genuine
reader had returned all three bytes. The cover reader had yet to start
its first read. This difference holds for every return time inside the
recorded syscall brackets. One pair establishes a difference between
these executions. Bounding distinguishing advantage across executions
requires a joint law of the observable timings.
[Paired replay](uniform-publication-recipient-fixture/pair.json) ·
[Gate and read-prefix check](test_dispatcher_reads.py)

For the segment schedule, the native checker now lifts the reverse-loop
body on an arbitrary input row. It proves that the eight output bytes hold
the token ID, the low 16 bits of its length and the previous end position.
The next end becomes the current position exactly when the row has a
nonzero length. The packing proof uses these fields at the same offsets.
[Segment schedule and packing checks](check_pack_bounds.py)

A local control experiment used the enrolled mailbox encoder on one CPU
of the shared KVM host. Each trial started a new process with a 64-byte
input. Labels A and D used the identical boundary prompt. B used 21
Hangul syllables followed by ASCII x, and C used 63 ASCII x bytes followed
by the malformed byte 0x80. Each of 16 blocks ran all four labels once,
balancing order across blocks. The per-process counter covered user
instructions from exec, including startup. All trials had equal enabled
and running counter times. The paired median elapsed differences from A
were −0.001 ms for B, −0.071 ms for C and −0.412 ms for D. These are
whole-process measurements on this host. The genuine and cover recipient
stops are a separate observation. [Raw trials](uniform-publication-recipient-fixture/local-encoder-timing.csv)

### Fixed-work response qualification

Build the new candidate with `bash proof/v3-oblivious-inference/build.sh "$build" --uniform-qualification-recipient`, using a fresh build directory. The receiver keeps the original decrypted buffer at its public capacity. Consumers of `Response::body()` still see exactly the authenticated prefix. Both workers now qualify every successfully received response, including rejected, cancelled and failed statuses. At the enrolled capacity they load the same 16 bytes, mask them to zero for every other logical length, run the existing record predicate, and combine its result with the exact-length and complete-status bits. All 16 temporary bytes are wiped.

The header validator checks all eight request-ID bytes, the tag and status with a fixed instruction and address sequence once its length guard passes. The inner record length in this guard comes from decrypted data. The native checker also follows both workers through the uncontended, unpoisoned, successful-clock publication path. Verus connects the masked record to the logical body and the strict publication cutoff for either order of the producer and reader locks. These results leave timing of transport errors, mutex acquisition, kernel delivery and observer reads open. [Header check](check_uniform_header.py) · [Compiled qualification and publication](check_uniform_qualification.py) · [Publication proof](readiness_checkpoint.rs)

At the packing-to-reduction boundary, the native store proof follows the 261-byte input scan and both lanes of every group/token slot. A literal selects its supplied ID, an ordinary byte selects the verified byte-token lookup, and the sentinel slot at index 261 survives every iteration. The checker rejects mutations that reverse either the source-byte match or the destination-slot match. [Native packing store proof](check_pack_store_values.py)

### Full-capacity authenticated unpacking

Build with `build.sh "$build" --uniform-unpack-recipient`. The transport previously began its padding scan at the decrypted logical length. At the 26-byte response capacity a valid 10-byte refusal triggered 16 padding checks, while a valid 26-byte completion triggered zero. A bad padding byte ended the scan early and the destination copy used the logical length. The new implementation reads the header at fixed offsets, scans every payload position for padding and writes every payload position to the destination. Rejected frames leave the destination zero. Accepted frames expose exactly the authenticated prefix. This also covers an encoded length larger than the available buffer.

The client and service ELF checks start from the actual response and request receive paths. For a given public packet kind and capacity, the unpacker follows the same instructions and accesses the same addresses through return, conditional on authenticated decryption and the caller's buffer contract. For the 26-byte response payload, the padding and copy helpers together execute 639 instructions. This count excludes the header and wrapper. The branch taken by a caller after unpack returns can still disclose acceptance. [Unpacking implementation](uniform_unpack.rs) · [Compiled proof and six mutation controls per binary](check_uniform_unpack.py)

Run `verify_canonical_client.sh --uniform-unpack-recipient` in the pinned proof environment to verify the source and addressed application. To compare guest inference across enrollments, run `python3 compare_response_decoder.py PUBLICATION_SERVICE NEW_SERVICE --recipient uniform-unpack` or select `uniform-qualification`. The comparison checks all 3,926 distinct instruction sites across 15 inference symbols, the referenced rotary table, and the linked memory primitives. It permits consistent relocation of static references. [Source proof driver](verify_canonical_client.sh) · [Guest decoder comparison](compare_response_decoder.py)

The `uniform-qualification-recipient-v1` pair uses one non-debug Nitro
epoch per role. Both arms produced readiness 1 and the three bytes `2 +`,
followed by EOF. At the earlier profile's stop of 400.5 ms after the
observed receipt, both readers had returned all three bytes. A retrospective
stop at 399.5 ms separated the two captured executions throughout their
syscall brackets. The genuine reader had returned all three bytes. The
cover reader had yet to start its first read. The pair supplies one
observation per role. [Paired replay](uniform-qualification-recipient-fixture/pair.json)

To replay the archives, set `build` to the uniform-qualification build,
`bootstrap` to the campaign bootstrap EIF and `bundle` to an empty directory.
Set `verifier` to the independently enrolled `examples/verify-public-offer`
from the admitted-ordering build (SHA-256
`b30cf8d9d8a5b30f4526da75d316eb4290e55be5dc425c3a0f6b6546f13f414e`).

```bash
p=proof/v3-oblivious-inference
target="$build/output/target"
b="$target/x86_64-unknown-linux-gnu/release"
python3 -B proof/padded-x86-nitro/image.py "$bootstrap" \
    "$target/x86_64-unknown-linux-musl/release/nitro-service" \
    .tools/qwen3/weights.bf16 "$bundle/service.eif"
for role in genuine cover; do
    tar -xzf "$p/uniform-qualification-recipient-fixture/$role.tar.gz" -C "$bundle"
done
source scripts/env.sh
python3 -B "$p/canonical_candidate_replay.py" "$bundle/service.eif" \
    "$verifier" "$b/nitro-client" "$b/mailbox-encode" "$bundle/genuine" "$bundle/cover" \
    --candidate-profile uniform-qualification-recipient-v1 --fixture-case boundary64 \
    --require-private-notification --reference-binary "$b/v3-verified-recipient"
```

The verified recipient's `open` command still distinguishes final private deliveries. An EOS-only answer succeeds with zero output bytes, an ordinary answer writes its decoded bytes, and a refused record returns an error. A local retired-instruction control used 16 balanced four-trial blocks on one pinned host core. A and D used the same EOS-only record, B used token IDs 0 and 1 (two output bytes), and C used the zero-count refused record. The median paired differences from A were +158 user instructions for B, +508 for C and +76 for the identical-input D. All counter running times matched their enabled times. These counts include process startup, error reporting and exit. They do not isolate the decoder or estimate a deployment timing advantage. [Raw process counts](uniform-unpack-recipient-fixture/local-reply-instructions.csv)

### Cover decoder after receipt forwarding

The addressed cover supervisor waits for receipt forwarding and holds the teardown lock while it feeds the selected 16-byte record to the decoder sidecar. A positive receipt uses the record taken from the joined slot. A zero receipt uses the canonical refused record after checking its timestamp against the authenticated zero gate. Both paths use the same process call and completion check. The caller still branches to authorize the input and record the outcome. [Supervisor](addressed_reference.py) · [Pinned sidecar controls](check_addressed_exit.py)

At an arbitrary prefix of the modeled slot history, the sidecar selection theorem connects every real input to the registered record at cutoff, a successful child exit, the gate and a completed slot take. It also proves that a matched zero receipt selects a 16-byte input whose decoded text is absent. A missing forwarded receipt or a closing epoch suppresses both calls. This models the supervisor's selection of the decoder input. Kernel waits, receipt arrival times and private output widths remain in the deployment observation. [Sidecar theorem](postcut_decode.rs) · [Mutation controls](check_addressed_delivery.py)

Fresh uniform-decode captures use a pipe large enough to hold the entire bounded private output. The stage polls for last-writer closure, requests 1,025 bytes into one buffer, and requests one byte into a separate EOF probe. Empty, fragmented and full-capacity ordinary outputs use these same two read demands. An oversized result, an unexpected suffix or a writer held through the capture deadline fails before publication. The stage still writes the exact authorized length. Replay checks the enrolled supervisor thread, the hangup on the source descriptor and the two raw read returns. Historical captures retain their original source mode. [Stage and trace check](staged_dispatch.py) · [Fragment and failure controls](test_staged_dispatch.py)

For the closed-pipe model, the joined proof derives the ordinary read result from the frozen producer's published prefix, up to the first read's actual short-read limit. The stage accepts exactly when that entire prefix fits and the first read consumed it. A one-byte EOF probe detects an otherwise publishable short prefix. Poll latency, kernel faults, the authorized write length, and the addressed reader's timing remain observable. [Closed-source proof](staged_source.rs)

For a matched receipt bit and independently encoded requests for the same user and model weights, the paired decoder theorem connects the guest's authenticated response to the cover's frozen record. At a positive completed take, equal cancellation samples give identical record bytes. With different cancellation samples, text differs exactly when the uncancelled decoder produces an answer, including a successful empty answer. A zero receipt renders no text in either role. The theorem retains a pending positive cover take as a separate case. Relating the two arms' receipt bits, take times and actual cancellation samples remains a deployment obligation. [Paired decoder theorem](postcut_decode.rs)

The genuine writer check follows the pinned client's authorized output buffer through descriptor duplication to the Linux libc write entry. Each successful partial write advances by exactly its returned byte count. The next request uses the unconsumed suffix of the same decoded buffer. The Linux error table maps EINTR to a retry with the same cursor. Empty authorized output skips the data write and closes its descriptor. The check assumes the standard OS function table and Linux libc contracts. [Compiled writer check](check_decode_writer.py)

For two completed checkpoint samples, the paired checkpoint theorem derives each receipt bit from its own response and publication time. The genuine bit requires an eligible response published strictly before its cutoff. The cover bit also requires a protected record registered before the owner's first query. If both exchanges refuse admission, both bits are zero and neither releases a private record, for every modeled publication time and registration history. Bounding how often the two deployed schedules yield different observations remains open. [Paired checkpoint theorem](postcut_decode.rs)

For records produced by the same model and user, the completed checkpoint theorem also characterizes unequal decoded text when receipt bits or join results differ. If just one record is released, text differs exactly when that record decodes to an answer. If both are released, text differs exactly when their cancellation samples differ and the uncancelled record decodes to an answer. Both cases include successful empty answers. This comparison ends at decoding, before descriptor or write failures and recipient timing. [Release and checkpoint proofs](postcut_decode.rs)

The closed-source supervisor arms separate absolute monotonic timerfds for the publication and guard-retirement targets before starting their respective threads. Each timer is polled even if the worker reaches it late. Cancellation wakes a pending wait by rearming its timer after setting its cancellation flag. Strict replay with `--require-prearmed-output` verifies the successful one-shot arms, their cutoff-derived targets, the enrolled waits and the subsequent write and guard close. Kernel wake latency, delayed source or receipt availability, and reader scheduling still affect observation times. [Deadline implementation](public_deadline.py) · [Raw trace checks](check_public_deadlines.py)

For a terminal write attempt after the visible receipt and publication gate, the closed-source theorem derives the accepted bytes from the two modeled reads. A nonempty write requires the frozen record to have reached the decoder and produced an answer. A short write can expose only its accepted prefix. A zero receipt exposes no bytes, and the last writer closes only when the guard has also retired or been dropped. [Closed publication theorem](staged_source.rs)

For independently encoded requests representing the same user and model, the accumulated reader bytes match exactly when the two modeled readers have received the same byte count. At different counts, the shorter sequence is a prefix of the longer one. The proof allows independent cancellations, suppressed records, different read boundaries and independent stops. It covers byte content only. Read widths, errors, empty-answer status and timing can still distinguish the two histories. [Stopped reader comparison](postcut_decode.rs)

Fresh uniform-decode captures trace the staged output pipe creation and the successful close-on-exec duplication of its write descriptor. Replay with `--require-guard-pipe` binds this setup to the later write and guard close. The descriptor proof permits additional write references in other table entries or in flight. If the enrolled descriptor entries keep their bindings until close, closing both yields kernel hangup exactly when no additional write reference survives. [Pipe replay](check_public_deadlines.py) · [Guard ownership theorem](staged_receipt_gate.rs)

At a common observation, a surviving pipe writer can change a hangup poll or a positive-capacity read on a drained pipe. It cannot change the byte count returned by that operation. The ownership comparison follows the actual recipient's choice of subsequent calls until the first unequal row or the recipient's stop. For two finite execution laws, the test-advantage bound gives credit to paired probability mass whose public observations and modeled rows match and whose descriptor histories pass that comparison. Missing ownership evidence leaves that mass uncredited. The deployment-wide mass remains unmeasured. [Adaptive ownership and probability proofs](staged_receipt_gate.rs)

### Allocation-free genuine checkpoint refusal

Build with `bash proof/v3-oblivious-inference/build.sh DEST --allocation-free-withheld-recipient`
using a fresh destination. The genuine client still decodes the fixed dummy
when a completed checkpoint exchange withholds the record. It then returns a
zero-sized `NoCheckpoint` error. The compiled return selects a static vtable,
wipes the same 256 output bytes, two token slots and 16 record bytes, and
carries the error to the existing stderr diagnostic and exit status 1.
This path never opens stdout. A ready semantic refusal uses a distinct
`NoReply` vtable. A ready EOS-only answer returns success with zero output bytes. Actual transport and writer errors follow their existing error paths.

The candidate client is 16,328,448 bytes with SHA-256
`9e7ad3b8444071c2f5feb73322087ebe5fd9a678851c94e0aa1962330ec7fead`.
The build's `--allocation-free-withheld` native verification covers the
return representation, error type, cleanup branches, and authorized writer.
The enrolled uniform-decode client retains its own pin and checker.
[Source staging](stage_allocation_free_withheld.py) ·
[Native decision and cleanup checks](check_allocation_free_withheld.py)

The closed-source stage also waits once for receipt visibility. It creates a monotonic timer at the capture deadline. Under the receipt installation lock, the second of registration and installation rearms it to the earlier of the deadline and the receipt's visibility time. The stage polls that timer and its cancellation pipe together. On a timer wake it reads the qualified receipt and checks the deadline again before writing. Strict replay with `--require-receipt-timer` verifies the timer creation, absolute arms, stage wait and subsequent write in each capture. Linux wakeup latency, scheduling after an expiration and work before the stage reaches its wait can still affect the output time. [Receipt installation](checkpoint_observer.py) · [Output stage](staged_dispatch.py) · [Raw timer replay](check_public_deadlines.py)

The direct cover handoff publishes a single immutable 16-byte object. Its consumer checks object identity before decoding. The datagram handoff receives an independent bytes object and checks its contents. For paired runs with equal published bytes and observation budgets, the stopped-reader theorem compares actual pipe ownership on both sides at the reader's chosen operations. Both pipes can retain an extra writer and still yield the same observations. The advantage bound credits such pairs only when their observed timing metadata also match. [Handoff](addressed_reference.py) · [Paired ownership proof](staged_receipt_gate.rs)

For a single output stage, the timer proof follows serialized registration, receipt installation and detach in either registration order. Every prefix has at most one receipt-triggered rearm. Before the capture deadline, an attached timer's expiration together with the public publication target is equivalent to the modeled receipt gate when the recorded installation agrees with the publisher. Exactly at the deadline the stage times out. [Timer proof](staged_receipt_gate.rs) · [Mutation controls](check_addressed_delivery.py)

The closed-source publication theorem now uses the timer registration history and the successful pre-deadline receipt check. It derives the accepted output prefix from both actual source read demands and the kernel write result. It allows the kernel write to take effect after the capture deadline. A zero receipt still publishes no bytes. [Timed publication proof](staged_source.rs)

### Cover admission on a fixed private record

Uniform-decode builds now include `v3-owner-admission`. The cover supervisor seals and checks that executable before client launch. After authenticating the prompt query it passes the same immutable 65-byte record used for local model preparation. The helper returns one byte for either decision. Release requires a complete helper reply, EOF and successful exit. The length must be at most 64 and its indicated prefix must be valid UTF-8. Verus proves agreement with the pinned encoder's classification under the Qwen table assumptions. The enrolled classifier executes 4,211 x86 instructions, including all 64 iterations, with fixed input loads and public stack offsets. This instruction count covers the classifier function. [Admission proof](owner_admission.rs) · [Encoder equivalence](refused_exchange.rs) · [Native check](check_owner_admission.py)

For an existing client directory, build the helper with `build_owner_admission.sh DEST` and pass `--owner-admission-helper DEST/v3-owner-admission` to the cover launch. Fresh builds pick it up alongside the client. Strict replay with `--require-owner-admission-helper` checks the prelaunch seal and the recorded 65-byte input and one-byte output transfers. Existing directories without the helper retain the full encoder path. Raw prompt files still expose their actual read length to the supervisor. The fixed private record option supplies 65 bytes for both decisions.

Fresh uniform-decode sessions keep the authenticated sender pidfd through the publication gate and start the same bounded read-set wait for either receipt value. Once the pidfd becomes readable, both arms check the enrolled child's exit status. The cover publishes a private slot only for a positive receipt and successful exit. A zero receipt can still select the fixed dummy for the decoder. A stalled zero sender can now delay the cover's announcement through the existing sender wait budget. Linux wake time, interrupted waits, child status and the authorized output length remain relevant to the observed schedule.

Use `--require-both-receipt-wait` for strict candidate replay. The check binds the read set and the descriptor close to the pidfd from the credentialed receipt. The prefix theorem permits a stop before the gate, during the wait, or before the child status check. A second theorem proves that after a qualified zero receipt, every later prefix leaves the private slot and decoder input empty, including attempted publication or a second receipt. [Sender wait](checkpoint_observer.py) · [Raw trace replay](sender_exit_trace.py) · [Slot theorem](joined_slot_handoff.rs)

In fresh uniform-decode covers using the addressed exit helper, the supervisor publishes a 16-byte record into the decoder slot for both authenticated receipt values. It selects the frozen private record only after a positive receipt and a successful sender join. A qualified zero selects the fixed dummy, including when the model snapshot is absent. The consumer waits for forwarding, takes and clears the slot, checks object identity, and passes the selected record to the decoder. Both paths record the same three handoff timestamps. Strict candidate replay accepts `--require-sidecar-slot` to check these stamps against the authenticated gate, forwarding and decode events. The timestamps come from the supervisor. [Implementation](addressed_reference.py) · [Slot proof](joined_slot_handoff.rs) · [Python opcode controls](test_addressed_zero_exit.py)

Fresh closed-source stages use a single monotonic timer for the public publication target and authenticated receipt visibility. Its first absolute arm is the capture deadline. Whichever occurs second, registration or receipt installation, rearms it to the later of the public target and the receipt visibility time, capped at the deadline. Once the source pipe has closed and both reads have completed, the stage polls this timer and cancellation together. The stage checks the receipt and deadline after waking. The independent guard still controls writer retirement.

Strict replay with `--require-combined-publication-timer` checks the raw arms, the single successful poll between the source reads and the write, and the enrolled descriptors for every arm. The report splits elapsed time from public target to write return into prerequisite delay, time to the receipt check, time to enter the write, and the write call bracket. These are host clock intervals for the completed capture. [Stage](staged_dispatch.py) · [Timer proof](staged_receipt_gate.rs) · [Publication proof](staged_source.rs) · [Linux controls](test_combined_publication.py)

### Kernel observations at a recipient-chosen stop

For guarded, completed output pipes with matching delivered bytes, add `--compare-pipe-windows` to paired candidate replay. The report gives half-open intervals of nanoseconds after each arm's authenticated receipt where an ordinary poll, byte count, or nonblocking one-byte read can or must differ. It compares probes before the first read and after all bytes have been consumed. The latter comparison requires both cursors to be reachable. The upper endpoint of each sampled effect bracket is widened by one clock tick to allow either ordering at a timestamp tie.

The final close requires both enrolled writers to close. The upper bound uses an observed raw hangup or the positive-demand EOF read, so another surviving write reference can delay closure. A poll can report hangup while unread bytes are still available. A nonblocking read at that cursor returns data. The proof enumerates the feasible combinations of publication and final closure in order. For an adaptive reader, agreement for every feasible pair at each reached operation and equal observed metadata imply the matching transcript condition in the descriptor-based advantage bound. For any finite coupling with valid marginals, the resulting test advantage is at most one minus the mass of the certified pairs. Applying that bound to a deployment requires evidence for the mass and the histories reached under that reader. [Phase and adaptive proofs](staged_joint_view.rs) · [Replay implementation](pipe_probe_windows.py)

In the archived admitted pair, a count before the first read must differ from 390.797766 ms to 399.877921 ms after the respective receipt, given the measured release brackets. In the refused pair, counts are always zero. A poll or positive-capacity nonblocking read distinguishes the two recorded pipe states from 899.208530 ms to 899.516564 ms, when only the genuine pipe has reached EOF. These intervals apply to the recorded schedules. [Admitted pair](request-release-samples-fixture/kernel-probes.json) · [Refused pair](guard-pipe-refused-fixture/kernel-probes.json)

Fresh common-slot cover captures encode the decoder completion in one 49-byte record for either receipt. The supervisor packs the receipt bit, child PID, exit status, authenticated gate and decode times, and the selected 16-byte input after joining the consumer. Replay checks that record against the receipt, slot order and traced exit, then derives the admitted or refused evidence for existing checks. Strict capture replay accepts `--require-common-sidecar-report`. The opcode control compares the supervisor report method for a nonempty answer and a refusal. The surrounding JSON still includes variable-length authorized output, and the control does not measure native instructions or clock time. [Report and replay](addressed_reference.py) · [Opcode and malformed-report controls](test_addressed_zero_exit.py)

### One genuine post-decode refusal path

Build with `bash proof/v3-oblivious-inference/build.sh DEST --common-refusal-recipient`. The profile `common-refusal-recipient-v1` uses the same service image and policy as the allocation-free withheld profile. The client opens stdout only for a ready, complete response that decodes to an answer. A successful empty answer still opens the writer. A withheld checkpoint, a channel failure reaching this decoder, and a semantic refusal all return the same zero-sized private error. The process retains its existing failure diagnostic and exit status. Failures before decoding and errors opening or writing stdout have their own paths.

In the pinned x86-64 client, four instructions combine channel status, decoder disposition, and readiness and branch on the result. From the decoder return to the return of the enclosing function, every refused decision executes 481 instructions, selects the same error vtable, and wipes the same 256 text bytes, two token slots and 16 record bytes. Including the fixed body copy, record selection and two-slot decoder, the enclosing function executes 46,107,183 instructions from entry through the release branch for either outcome. It executes 46,107,660 instructions from entry through a refused return. These counts assume a well-formed response allocation and ordinary returns. The successful writer still sends the authorized length and observes actual short writes and interruptions. [Native gate and writer checks](check_common_refusal.py) · [Client measurement](common-refusal-recipient-image.json)

Run `verify_canonical_client.sh --common-refusal-recipient` in the pinned proof environment. The joined output proof equates the native decision for every status and disposition byte consistent with the decoded record to the optional authorized length, including length zero. Replay binds the profile to the new client pin. A deployment-wide bound still needs the laws governing response availability, publication, and EOF at recipient-chosen stops. [Joined proof](postcut_decode.rs) · [Source binding](check_refused_exchange_source.py)

For a successful nonempty answer, the linked writer itself executes 36 instructions plus 12 per positive write and 11 per interrupted write. An empty answer executes 32. Each positive write adds 62, 64, 66 or 93 user-space instructions in the data-write callees, depending on libc thread and cancellation state. Thus a single uninterrupted transfer takes 110–141 instructions across those routines for any authorized nonempty width. These counts exclude kernel execution and the bodies of the stdout lookup, duplication and close calls. The proof accounts for the accepted byte prefix across short writes. Strict replay with `--require-genuine-writer-cost` checks the enrolled genuine sender’s descriptor, pointer, remaining demand, positive transfers and close against the delivered length. On a refused capture it checks the diagnostic and exit. [Writer proof](postcut_decode.rs) · [Trace check](genuine_writer_cost.py)

The cover consumer checks the acquired object's identity against both the frozen snapshot and the dummy. The authenticated receipt bit combines the two comparison results. The consumer therefore looks up both references even when the snapshot is absent or both references denote the same object. Its Python bytecode has two identity comparisons and no receipt-indexed lookup or conditional jump in this check. The producer still chooses the record using the disclosed receipt bit. [Consumer](addressed_reference.py) · [Identity and transfer proof](joined_slot_handoff.rs)

On the standby worker’s FIFO, scheduled retirement and completed model output now each produce one 16-byte write. The forwarder reads into a zero-initialized 16-byte buffer. An empty worker read leaves the all-zero retirement marker. A complete record must start with `V3A1`, including a valid semantic refusal record. The receiver checks both tags, samples its clock under the preparation lock, and installs a record only for the model tag. Retirement remains legal only for a scheduled worker. Both live FIFO endpoints must use the same framing version. The worker’s own stdout can still return EOF at a different time, and recording the outcome takes different paths after the FIFO write. [Forwarder](standby_worker.py) · [FIFO controls](test_standby_record.py) · [Handoff proof](joined_slot_handoff.rs)

Paired replay with `--compare-pipe-windows` also reports offsets from the public cutoff. For each clock origin it computes the earliest common publication and final-close cuts consistent with both arms’ sampled brackets and the requirement that publication precede or coincide with final close. An empty answer has only a close cut. In the signed combined-timer admitted pair, publication at 500,538,817 ns and final close at 1,000,478,350 ns after cutoff fit both arms. At equal offsets from receipt the publication brackets are disjoint. The receipt occurred at a different offset from cutoff in each run. A common schedule witnesses compatibility of the brackets. Applying the adaptive transcript theorem to a deployment requires that the drivers actually realize the shared cuts and agree on probe times, syscall results, released bytes and visible metadata. [Signed pair](combined-publication-timer-fixture/pair.json) · [Effect and transcript proofs](staged_joint_view.rs) · [Raw trace controls](test_pipe_probe_windows.py)

After the combined timer wakes, the closed-source stage takes a snapshot of the write-once authenticated receipt under its installation lock. It then samples the monotonic clock once, after releasing the lock. That same sample decides receipt visibility, the public publication floor, and expiry at the capture deadline. A wake before expiry already implies that installation completed. The publication proof carries the frozen receipt through subsequent timer operations and permits the actual write to occur later. This removes one clock read from a successful release. Linux timer wake latency and scheduling between the gate and write remain unbounded by this instruction change. [Stage](staged_dispatch.py) · [Timer proof](staged_receipt_gate.rs) · [Publication proof](staged_source.rs)

### Enrolled decoder-step helpers in the framed v4 service

The enrolled service and the earlier borrowed-records service have five identical normalized helper bodies. They cover the embedding scan (141 instruction sites), BF16 matrix-vector kernel (286), RMS normalization (225), square root (156) and binary32 division (210). The comparison resolves constants, calls, shared static references and the linked memory primitives. The current attention caller and decoder-step caller differ from the borrowed service. Their changed instruction inventories prevent transferring their complete caller proofs by relocation alone.

The current ELF's attention check tracks private tensor values, SIMD registers, flags and individual spill bytes. With common public ABI arguments, cache metadata, CPU configuration and layout, every conditional branch and data address agrees through ordinary return or entry to a bounds panic. The audit covers 516 body sites and checks the prologue and epilogue separately. It resolves the register-indirect calls and the out-of-line cache read. A successful initialized cache read returns the public record address and width in 20 instructions. Across arbitrary private scores the enrolled exponential takes 149 instructions, square root 898 and binary32 division 518. Mutations that branch on the score, address memory with its bits, or change the cache stride are rejected. A complete step count still requires proving the admitted path and its visit counts through the current 1,536-site decoder-step caller, including its inlined cache append and the call arguments for the 28 BF16 layer iterations. The check assumes normally completed memory accesses, a valid disjoint Rust layout and the enrolled floating-point environment. It gives no elapsed-time bound.

```sh
python3 -B proof/v3-oblivious-inference/check_enrolled_step_helpers.py "$service" \
    --borrowed-service "$borrowed_records_service"
```

Omitting `--borrowed-service` runs the current ELF checks alone. [Enrolled step helpers](check_enrolled_step_helpers.py) · [Attention dataflow](check_enrolled_attention.py)

On enrolled service `926eb519…`, the inlined K/V append spans `0x52625..0x52751` (end exclusive). For each valid chronological record, 1,024 pair iterations execute 21 caller instructions apiece. Pair *k* reads staging words *2k* and *2k+1*, writes cache words *used+2k* and *used+2k+1*, and publishes the initialized count after each store. The payload words supply only the stored values. The checker covers all 262 positions and 28 layers under the live, aligned descriptor invariant, follows the staging-base register through the caller, and binds the two 4,096-byte copies and 8,192-byte wipe to the linked musl routines. Layer 27 advances the position and resets the layer. Its successful append executes 21,548 caller instructions, compared with 21,545 on each earlier layer. These counts include the three call sites and exclude callee instructions. The checker also binds the common descriptor-rejection wipe and rejects a mutation that uses a private word as a cache index. Coverage ends before attention and before further error cleanup. [Enrolled append checker](check_enrolled_append.py)

For the same ELF, an ordinary BF16 `Decoder::step` executes **4,588,018 caller instructions at 1,054 sites** from entry through return, including its call sites. The preconditions are a valid token, full logits buffer, chronological live cache and ordinary helper returns. The interpreter reconstructs the BF16 descriptors, dimensions and activation buffers for all 28 layers, checks the 24 normalized rotary heads at each of 262 positions, and joins the cache, attention ABI, residuals, SiLU, tied output projection and 151,936-word canonicalization loop. Each step calls embedding once, normalization 729 times, matvec 197 times, attention 28 times, exp and division 86,016 times each, memcpy 56 times and memset 700 times. Public position changes the rotary row and cache addresses. For equal public layout and position, private token and activation values do not select caller instructions or addresses. End-to-end retired instructions still require the costs of the called routines, including attention's public history length. [BF16 step caller](check_enrolled_layers.py)

Expanding the BF16 embedding scan adds 6,223,298,603 instructions, the 197 matrix calls add 1,281,353,317 and the 729 normalization callers add 3,471,402 per step. Including the step caller and its ordinary exp, division and square-root descendants gives **7,571,493,898 instructions per step before the attention and libc bodies**. The corresponding call instructions are included. The six matrix shapes, both norm widths and one arbitrary embedding iteration can also be replayed with the optional `--z3` argument. [BF16 kernel schedules](check_enrolled_kernels.py)

The enrolled attention caller completes successfully for every chronological prefix that includes the just-appended record. The bitvector induction covers all 262 positions, 28 layers, 16 heads, prior tokens through the current position, and 32 dot-product groups. Removing the current record gives a satisfiable counterexample. With history length *n* = position + 1, the caller executes `1,221 + 11,872 × n` instructions per attention call. Each of its 16 heads invokes sqrt and memset once, exp *n* times and division twice per history token. The full ordinary decoder step costs `7,571,956,284 + 863,296 × n` when the decoder's first activation buffer is 8 modulo 16, or `7,571,952,692 + 863,296 × n` when it is 16-byte aligned. The enrolled stack placement selects the first formula, giving 2,013,595,683,496 instructions across the 262 decoder steps. These formulas include cache copies, wipes, normalization and attention descendants. Each completed REP counts as one architectural instruction. The full service architecture checker solves the native ordinary and missing-record obligations with Z3. [Chronological attention and complete step](check_enrolled_attention_progress.py)
