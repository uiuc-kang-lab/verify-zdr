# Receipt refusal on the service's established connection

On every returned receipt read, the service consumed at most 36 bytes following the complete request. It confirms delivery exactly when those bytes equal the four-byte length header for 32 and the hash of the complete response ciphertext. A read ending early can consume zero bytes, part of the header, or a proper prefix of the announced payload. A complete, correctly sized receipt with a different digest is also refused.

The proof retains the result of the actual bounded frame reader, its destination and its exact stream suffix. Consequently, the underlying reader’s rules distinguish a refused length header, a short header or body, and a completed read. The same observation holds in the return contract of the full padded service after a successful response write. A response write failure, including a flush error, consumes zero receipt bytes. Service confirmation alone gives no guarantee of client release. [Read observation](observation.rs) · [Service path](../padded-server-read/README.md)

Run `python3 -B proof/padded-receipt-read/check.py /graph/applications/exports` in the pinned environment. Staging names the existing read result and adds proof code and contracts through its callers. The checker rejects both unconditional refusal and unconditional acceptance. [Evidence](evidence.json)
