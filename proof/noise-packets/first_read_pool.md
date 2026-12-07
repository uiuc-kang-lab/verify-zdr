# One first-flight receive cursor per responder context

`ReadPool` owns one `FlightHistory` and the receive slots for its registered epochs. A successful sequential `Epoch` enrollment creates one available slot. Initiator-attempt enrollment creates none. Opening a slot binds a fresh `FirstRead` to that context; an open or spent slot refuses another open. The history and cursor storage are private. The public API accepts delivered byte slices and transfer outcomes, and exposes the size of an outstanding read. [Pool](first_read_pool.rs) · [Frame parser and game adapter](flight_stream.rs)

| Operation | Effect on the selected slot |
| --- | --- |
| Positive read within the current request | Appends exactly the supplied bytes. An invalid header or a completed body shorter than 48 bytes spends the slot. |
| Interruption | Retains the cursor and its exact prefix. |
| EOF, terminal error, zero-length or over-limit progress on a pending read | Spends the slot. |
| Dispatch before the complete 52-byte frame | Preserves the slot and the responder exchange history. |
| Dispatch with a complete 52-byte frame | Spends the slot, including when the game refuses the request. An admitted exchange uses the 32-byte key and 16-byte tag in the frame. |

Every operation preserves the other contexts' buffered prefixes. Client publication operates on the same history and returns the typed outgoing writer. The responder checks membership against the history at dispatch, so a same-context key published between two reads, or after the last byte and before dispatch, is visible. A publication for another context cannot supply that match. The oracle supplies the response under its existing contract.

The storage proof bounds the sum of live receive-prefix lengths by 52 times the number of registered epochs, with at most one logical slot per epoch. The count of successful public initiator outputs is bounded by the attempt limit. These bounds count logical buffers and entries; allocator capacity, machine costs, network timing and deployment scheduling require their own models. [Verus and compiled checks](first_read_pool_evidence.json)

To replay with the repository's Verus and Rust toolchains, run from the repository root.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_first_read_pool.py
```

The compiled checks vary the publication point through all 53 prefixes of two interleaved contexts. They also cover terminal reads, a completed frame refused before protocol setup, and two independent pools using the same integer context ID. Four negative Rust programs exercise the privacy and input types that keep live cursors inside their owner. [Schedules](first_read_pool_vectors.rs) · [Checker](check_first_read_pool.py)
