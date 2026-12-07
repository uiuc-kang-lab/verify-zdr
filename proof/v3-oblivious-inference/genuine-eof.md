# Genuine client with truncated stdin

If the 65-byte read encounters EOF, the enrolled framed-client caller takes one of two fixed instruction paths. The deciding event is the return from the wait for the public release time. Every truncated record from zero through 64 bytes follows the same caller path for the same wait outcome. In the ordinary two-enclave construction the origin publishes 65 bytes before starting the client, so neither failure path describes the signed success fixtures. [Ordinary pipe construction](preloaded-guest-pipe.md) · [Native failure replay](check_genuine_eof_count.py)

| Release wait | Error returned by the caller | Exclusive caller instructions |
| --- | --- | ---: |
| Success | Original unexpected EOF | 1,916 |
| Returned error | Release error | 1,927 |

Both counts start at `genuine_request` entry and end at its return, with all 12 caller-side call instructions included. The replay follows the 65-byte reader's actual failure epilogue and verifies its wipe for arbitrary partial-record data. It then symbolizes all unused bytes of the returned result and verifies each caller PC and computed address. Both caller paths close the duplicated stdin descriptor, wait for release, box the selected error, close the frame descriptor, wipe all 1,052 bytes of the request body, drop the original client session and close the stream. Neither enters canonical preparation, masking, checkpoint exchange or frame writing. Allocation succeeds in both paths. The oracle for the release error permits every nonzero error word.

The 65-byte read is a separate, disjoint callee window. For a fresh single-thread client, an immediate EOF with no interrupts takes 169 instructions in this window. A positive short read of any length from 1 to 64 followed by EOF takes 230. More positive reads add 61 instructions apiece. Thus equal caller prefixes do not imply equal aggregate work for different syscall histories. Error allocation internals, release-wait internals, session destruction, descriptor-closing internals, kernel work and asynchronous interruptions remain outside the exclusive caller measurement. [Native read fees](check_preloaded_read_count.py) · [Caller success certificate](genuine-request-count.md)

The checker pins the SHA-256 of each ordered caller PC sequence, encoded as consecutive little-endian 64-bit linked ELF virtual addresses. Four negative controls move the EOF error word, branch on an uninitialized result byte, box a session address, or invert the release-error decision. Run in the same Triton environment as the successful request replay.

```sh
python3 -B proof/v3-oblivious-inference/check_genuine_eof_count.py "$client"
```

The Verus tables also establish where the success and EOF paths agree. Instructions 1 through 35 are identical on all three paths. The 35th instruction (zero-based index 34) calls the input reader at `0xa79388`. It is the only occurrence of that site on either EOF path. The native checker compares the first 35 addresses directly with the successful ELF replay and pins their serialized SHA-256 to `91a1afbbf8be6671eccf023f567daa53ade1f8b28720491e6b6f5ea79f0d7293`. It regenerates both EOF tables for an exact comparison with the checked-in file. [Verus tables and prefix lemmas](genuine_eof_table.rs)

For each number of positive short transfers `k` from 0 through 64, the checker also inserts the reader's nested native PC and return-address trace immediately after the unique caller input call. It verifies **2,085 + 61k** instructions through the caller return on wait success and **2,096 + 61k** on wait error. The read callee executes the 65 zero stores and the return of the record destructor exactly once, with return address `0xa77b77`. The caller's separate destructor call at `0xa79568` never executes in these schedules. Reassigning a single destructor instruction to the caller while preserving every PC and both totals fails the ownership check. These are executable failure-path witnesses under the stated return assumptions. The signed ordinary runs publish a complete record.
