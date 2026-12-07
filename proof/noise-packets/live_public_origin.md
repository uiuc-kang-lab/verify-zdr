# Relating the public ciphertext prediction to the actual private opening

One staged scheduler contains both the public predictor and the enrolled private endpoint journal. The executable lookup takes the application call index and returns the prediction that was computed before the backend processed that call. The proof uses the actual private seat and direction to locate that seat's send and open in the same log. It applies to both service request opens and client response opens. [Combined proof](live_public_origin.rs) · [Public predictor](public_origin.md) · [Private endpoint journal](live_record_origin.md)

The verifier checks public sufficiency across two arbitrary histories. Holding the earlier publicly emitted ciphertexts and their addresses, the current receive address, and its incoming ciphertext fixed gives the same prediction. The private inputs, the current backend outcome, and future events may differ.

For a correctly addressed source send preceding the opening, the following cases are checked.

- If the public result names that send uniquely, the two wire operands are equal. When the source emitted the named record under its enrolled directional key at nonce zero, the private opening returns those exact record bytes.
- If the public result names another send or finds none, the enrolled receiver accepted a ciphertext distinct from the seat's sender output, on that seat's key and nonce.
- If public attribution is ambiguous, the actual log contains two distinct earlier eligible sends with the same ciphertext. The checker does not assign ownership arbitrarily.

These conclusions use the previously checked source contracts and the honest primitive correctness law. Their application requires a recorded send and open on the selected seat, the exact public address and temporal order, and the faithful source seal when concluding equality of plaintext. A probability bound for different accepted ciphertexts, duplicate matching emissions, misaddressed operations or source discrepancies remains a cryptographic and execution-law obligation. The result concerns the application record; receipt flushing and authorized model delivery have their own proofs.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_live_public_origin.py
```

[Joined verification and semantic controls](live_public_origin_evidence.json)
