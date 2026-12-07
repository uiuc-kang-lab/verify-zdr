# Direct-write addressed decoder

The optional Linux x86-64 sidecar uses the uniform-exchange release's staged
`decode_for_delivery`. On a complete 16-byte record and a successful full
kernel write, every answer, EOS and semantic refusal makes one `write(1, …, n)`
and one `exit_group`. The capacity is 256. The decoder supplies the authorized
length and bytes, including zero for EOS and refusals. Exit 0 means an answer,
65 means refusal, and 74 means an I/O failure. The exit status belongs to the
private recipient. Its supervisor treats 65 as a semantic outcome only with
empty stdout and stderr. A short positive write advances the pointer and
reduces the remaining count. EINTR retries the remaining slice.

Build from an existing uniform-exchange stage and run the compiled check:

```sh
proof/v3-oblivious-inference/build_addressed_exit.sh "$stage" "$dest"
helper="$dest/output/target/x86_64-unknown-linux-gnu/release/v3-addressed-exit"
python3 -B proof/v3-oblivious-inference/check_addressed_exit.py "$helper"
```

Pass `--addressed-exit-helper "$helper"` to both the receipt-gated
uniform-exchange cover launch and its canonical replay. The enrolled reference
still prepares the record. The addressed consumer executes a sealed sidecar
snapshot whose SHA-256 is
`e7e2cd545b693ecd846904ce9943b0f4fe9c1a682d0d64561775786dd581962a`.
Replay checks the selected digest and recomputes the addressed outcome with
both executables when the gate released a record.

When the authenticated gate reports zero, the sidecar consumes the fixed
16-byte refusal record `V3A1` followed by twelve zero bytes. Both the
credentialed zero publication matching the enrolled owner decision and a
matched forwarded response receipt are required. The private consumer records
the work interval and exit 65 separately from positive slot delivery. Replay
checks the original child's 16-byte stdin read, zero-byte stdout write and
refusal exit, and runs the fixed input through the sealed sidecar. On transport
failure or an abandoned gate the consumer closes its unused input during
cleanup. The positive path still requires a successful joined client exit.

The checker follows 46,107,066 decoder instructions on the enrolled two-slot
path, then checks the complete emitted write loop. The length guard succeeds
for 0 through 256. A conditional move selects the exit status. The syscall
branch immediately after write is taken for every successful full write,
including a zero-byte write. Kernel controls cover empty success, empty
refusal, two bytes, interrupted write, a synthetic short write, zero progress
and a write error. A truncated input returns the I/O status before decoding.

## Local instruction controls

Two series on this host each used 16 balanced blocks, a child pinned to CPU 5
and a parent on CPU 8. A and D contained the same EOS record, B contained tokens
0 and 1, and C contained the refused zero-count record. The PMU counted retired
userspace instructions from exec through exit. Every count had positive running
time equal to enabled time. Each cell is the median of 16 within-block
differences from A, in instructions.

| Capture | B, two bytes | C, refusal | D, same input |
| --- | ---: | ---: | ---: |
| [Earlier enrolled helper](../uniform-unpack-recipient-fixture/local-reply-instructions.csv) | +158 | +508 | +76 |
| [Sidecar](first.csv) | +40 | −8 | −5.5 |
| [Sidecar repeat](repeat.csv) | −39 | +42 | −43 |

```sh
sudo python3 -B proof/v3-oblivious-inference/measure_addressed_exit.py "$helper" > counts.csv
```

The controls include startup, page faults and exit. The output length, authorized
text, EOF, kernel work, partial writes, scheduling and elapsed time can still
differ between outcomes. These finite measurements do not bound a stopped
deployment observer's distinguishing advantage.

The enrolled helper executes **21 user instructions** from the decoder return through entry to the final `exit_group` syscall when the first write accepts its whole demand. This includes an accepted empty answer and a semantic refusal, which both issue a zero-length write. Adding the two-slot decoder gives **46,107,087 instructions** from decoder entry for all these cases. Each EINTR retry adds seven instructions. Each positive short transfer adds fourteen and advances the buffer by the accepted width. The count excludes startup, input acquisition, kernel instructions, and signal handlers. The formal cursor proof also covers terminal write errors and the distinct I/O exit 74.

Strict cover replay with `--require-sidecar-writer-cost` checks the reported decoder PID, the sealed helper, a complete 16-byte input read, the requested width and buffer pointer for each write, the final transfer and the exit status. Both common-report capture archives have one complete write. [Joined release proof](../postcut_decode.rs) · [Cursor and cost proof](../sealed_reader.rs) · [Native checks](../check_addressed_exit.py) · [Signed trace controls](../test_sidecar_writer_cost.py)

A reader can see copied bytes while the helper is still stopped inside its write. The stopped-prefix proof tracks both the cursor the helper has acknowledged and the bytes accepted by its outstanding syscall. An EINTR with no transfer leaves the cursor unchanged. Termination prevents further writes, while a surviving write descriptor can delay EOF. Once the final writer closes, the stage’s two source reads recover exactly the accepted prefix when their demands suffice. If each positive copy accepts the entire outstanding demand and the pipe starts empty, the staged payload is either empty or the complete rendered answer. The general theorem also admits short transfers. [Pipe history](../checked_slot_reads.rs) · [Stage proof](../staged_source.rs)

The Linux control delays return from a real two-byte FIFO write and kills the enrolled decoder through its pidfd before it reaches its exit syscall. In the direct-reader case, one byte is readable before the kill and the second remains readable before EOF. In separate runs with the source held for staging, the positive receipt releases both bytes and the zero receipt releases none. The tracer deliberately controls scheduling in these runs. [Kernel control](../check_addressed_exit.py)
