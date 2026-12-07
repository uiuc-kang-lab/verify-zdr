# From the response reader to an addressed V2 history

The article calls the verified post-publication socket reader with the original protected exchange and 61,474-byte response buffer. It takes the count and bytes from the change in that client socket’s received stream. The caller supplies the mapping from the public worker ordinal to the enrolled source address, the service’s published frame, and a faithful public schedule cursor at response phase four. [Source reader](../padded-vm2-interruption-proof/socket.rs) · [Joined theorem](cutoff.rs)

For any ordered strict prefix, including the empty prefix, the source reports a stopped read with zero receipt writes and no private record. If the public cursor has already seen part of the prefix, the history adds exactly its newly returned suffix. The read fills its selected budget, so the public cursor stays in response phase four. A separately scheduled receive emits the addressed refusal and no private reply. The real protected exchange, public schedule queue and ideal receiver state stay unchanged on their respective refusal operations. Both the public and ideal receiver use the original V2 transitions. [Addressed schedule](../padded-joint-schedule/schedule.rs) · [Ideal receiver](../padded-joint-schedule/ideal.rs)

A pending operation adds no read row. A returned operation with zero newly consumed bytes also leaves the public history unchanged. The pending ticket records its address and offset while any finite list of independently addressed actions runs. Other workers can take read, delivery and confirmation steps during that interval. For a positive return, the theorem fixes the signal, worker, budget, bytes and short-read flag in the public round. It preserves every other worker’s cursor and saved frames.

At an exact fill, the phase-four refusal still applies before the next probe. For a well-formed frame, the next positive probe publicly returns zero bytes, marks the phase boundary and advances the response cursor. The source reader may already have completed its own authenticated writer at this point. [Exact-fill ordering](../padded-exact-fill-order/README.md)

The binding from the kernel’s socket to the public worker ordinal, ordered peer transport and the schedule’s signal and activation choices are premises. The theorem covers the reached response read and its subsequent receiver activation. Earlier handshake and ciphertext generation, the distribution of cancellations, and the rest of the released executable’s history remain separate obligations.

## Reproduce

Use Python 3.11 or later with the `cryptography` package, the pinned Rust toolchain, and the project Verus release. Set `ZDR_VERUS` to the verifier. When it is a container wrapper, set `ZDR_VERUS_TOOLS` to the matching release binary directory, make the checkout and temporary directory visible at identical paths, and set `RUSTUP_TOOLCHAIN=1.100.0`.

```sh
python3 -B proof/padded-cutoff-schedule/check.py > /tmp/cutoff-schedule.json
```

The checker builds the boundary, privacy base, roster, VM2 source reader and joined article on the same architecture with `--no-cheating --compile`. Three mutations attempt to return bytes on a pending operation, consume an extra byte and advance the response phase before refusal. The checker requires a semantic verification failure for each. [Checker](check.py) · [Proof receipt](evidence.json)
