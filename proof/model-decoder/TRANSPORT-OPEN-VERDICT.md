# Public Snow return for any received tag

`CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT` starts at the original detached entry with one arbitrary 128-bit received tag. It follows the selected AArch64 instructions through the original public caller’s return in both cases. The two branches compare that tag with the RFC 8439 value computed from the same ciphertext and associated data in memory. Its layout and length requirements apply to both outcomes and place no condition on the received tag. [Machine theorem](../../experiments/static-sha256/snow_transport_verdict.ml) · [Kernel transcript](snow-open-verdict-kernel.log.gz) · [Evidence](transport-open-verdict-evidence.json)

| Received tag | Output buffer | Public result |
| --- | --- | --- |
| Matches the computed tag | Every byte is the authenticated ciphertext byte XOR the corresponding ChaCha20 payload byte | Success, length equal to the ciphertext length |
| Differs from the computed tag | Original ciphertext is preserved | Error discriminant 1 and detail 6 |

Both branches restore X19–X29 and the original public PC/SP. The precondition includes the copied ciphertext, the initialized MAC and counter-one stream, outer saved slots, and loaded code. The arbitrary-length proof covers every admitted receive length, with concrete layout witnesses at 1, 65, 16,401 and 65,519 bytes. The public-entry copy and key-setup proof remains a separate cut. [Matching byte result](TRANSPORT-OPEN-LENGTH.md) · [Rejected public return](TRANSPORT-OPEN.md)

```sh
python3 proof/model-decoder/check_transport_open_verdict.py /path/to/nitro-service
python3 experiments/static-sha256/check_snow_transport_verdict.py /path/to/nitro-service \
  --sha256 SHA256_OF_SELECTED_ELF --tools /path/to/pinned-hol-and-s2n \
  --output /path/to/new-receipt --timeout-seconds 14400
```

The image check verifies the pinned symbol identities and both contributing and unified kernel transcripts. The matching/rejection corpus calls the original public entry directly on the two selected ELFs with all 64 length remainders. [Public-entry corpus](snow_open_length_vectors.py)

The public wrapper now reaches this verdict from its ordinary entry for ciphertexts through 64 bytes in one HOL theorem, and from the actual copy return for all admitted lengths. For longer public calls, a separate theorem identifies the complete musl copy as its single remaining native premise. [Public entry, both outcomes and copy scope](TRANSPORT-PUBLIC-OPEN.md)
