# Padding in caller-owned buffers

The slice-based encoder writes directly into a destination of the public padded extent. It fills the entire accepted destination and leaves the destination byte-for-byte unchanged on rejection. The decoder borrows the original record from the authenticated input and allocates no separate copy. Both paths invoke the original request or response validator. Response validation checks the status, error-body rule and the caller's expected eight-byte request ID.

These operations implement the same canonical encrypted-plaintext format as the [fixed-cap codec](../padded-record/README.md). They can borrow the existing application's wiping buffers; correct allocation, wiping on all release paths and authenticated decryption before decoding are obligations of the integrating endpoints. Payload copying, validation, and early rejection have length- or content-dependent computation. This result concerns wire sizes and buffer contents.

Run `python3 -B proof/padded-buffer/check.py` in the pinned verifier environment. The checker verifies the augmented crate, compiles it, and rejects substitution of a different expected ID or nonzero fill.
