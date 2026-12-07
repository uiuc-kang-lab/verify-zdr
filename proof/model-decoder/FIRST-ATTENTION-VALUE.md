# Returned attention values at the first position

At position zero the selected ARM64 attention routine returns all 2,048 channels from a single cache record. Each pair of query heads shares one 128-word value row. If a head's computed score is finite, each non-NaN value passes through unchanged, except that negative zero becomes positive zero. If the score is infinite or NaN, every channel in that head is NaN. [Linked score and value loops](ATTENTION.md) · [First-position probability](SOFTMAX-FIRST.md)

The returned **raw NaN bits** depend on the value word and FPCR. With Default NaN enabled, every NaN is `0x7fc00000`. With Default NaN disabled, a NaN value retains its sign and payload with its quiet bit set, even when the score is also nonfinite. A non-NaN value coupled to a nonfinite score produces `0x7fc00000` in both modes. Under the source's NaN canonicalization every NaN has this last pattern. [ARM and source bit equations](first_attention_value.smt2)

The checker reruns both linked proofs on the same ELF and checks their cutpoints before instantiating the one-term recurrence. Three Z3 queries cover every pair of binary32 score and value encodings in both supported FPCR modes. They check the raw ARM result, its canonical form, and the source's probability-first product and positive-zero addition. Six altered conclusions have counterexamples, including dropping a NaN payload when both factors are NaN and preserving a negative zero. The conditions on mapped memory, published cache state, FPCR and original caller return are those of the general attention proof. [Composed checker](check_first_attention_value.py) · [Source recurrence](../../src/decoder_attention.rs)

A separate fixture calls the original routine with a layer-27 cache and sixteen heads spanning finite, signed-zero, subnormal, infinite, quiet-NaN and signaling-NaN inputs. Eight full calls under QEMU cover both ELFs, CPUs and FPCR modes. The comparisons check 16,384 output words, the success tag and output canaries. [Fixture and expected bits](first_attention_value_vectors.py) · [Recorded results](first-attention-value-evidence.json)

```sh
source scripts/env.sh
python3 -m pip install cvc5==1.4.2
python3 proof/model-decoder/check_first_attention_value.py /path/to/nitro-service --controls
python3 proof/model-decoder/first_attention_value_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
