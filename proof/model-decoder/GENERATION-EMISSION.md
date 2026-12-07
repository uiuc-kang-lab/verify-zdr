# Native generation after token selection

On both selected ARM64 images, the caller stores the first maximal token in the next output slot and then checks stopping conditions in source order. Either EOS token (151,643 or 151,645) wins over both limits. Reaching the output budget wins over reaching the context limit. The successful result contains the number of tokens including the one just emitted. All three cases enter decoder cleanup. [Native selector and store](FIRST-MAX.md) · [Emission proof](generation_emission.py) · [Recorded results](generation-emission-evidence.json)

When room remains, the caller polls for cancellation. A positive observation enters output clearing with a zero generated count and the cancellation reason. Otherwise it calls the verified decoder with the selected token and the original 151,936-word logits allocation, polls again, and either clears or advances the loop index by one before the next selection. The normal decoder result and both poll returns obey the ABI and preserve the separate caller frame. The next selector re-entry preserves the complete live frame and decreases the remaining emission count by one. [Repeated selector and rank](GENERATION-LOOP.md)

The linked cleanup proof takes the six feasible terminal exits through owner reset, logits clearing and the original caller return. It preserves the retired decoder stack interval identified in the lifetime proof. Deployed polling behavior remains a separate obligation. [Generation cleanup](GENERATION-CLEANUP.md) · [Decoder step](DECODER-STEP.md) · [Source generation contract](../../src/generation_verified.rs)

The checker decodes the caller on the supplied ELF and explores every branch from the published token to a named successor. It uses bit-vector proofs for every legal generated index, token, budget and context up to 2,048 positions. Seven paths are feasible at a legal emission. Two branches for a zero-length output are unreachable. Eight instruction changes yield counterexamples, including an incorrect EOS ID, reversed limit priority, a shifted result store and passing the output index as the next token. The instruction interpretation and separated stack, decoder, output, result and logits allocations are part of the proof basis.

The runtime fixture enters with the live frame at the selector return or the later decoder return. It observes the original token store, completion record and adjacent sentinel bytes, the next decoder call or the next selector iteration. The real poll wrapper handles an ignored descriptor and an invalid descriptor. Eleven cases on each CPU and image give 44 ARM64 executions. [Fixture](generation_emission_fixture.S) · [Runtime checks](generation_emission_vectors.py)

```sh
source scripts/env.sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/generation_emission.py /path/to/nitro-service --controls
python3 proof/model-decoder/generation_emission_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
