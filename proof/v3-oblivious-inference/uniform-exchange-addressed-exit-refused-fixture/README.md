# Refused cover with the direct-write decoder

The credentialed owner rejected a 65-byte private prompt. The cover completed its fixed encrypted request and response exchange, sent the receipt, and produced local ticket 0 and readiness 0. The sealed decoder then consumed the canonical 16-byte refused record `56334131000000000000000000000000`. Its archived process trace records a 16-byte stdin return, one zero-length stdout write returning zero, and exit status 65. No answer bytes reached the addressed reader. [Replay](replay.json)

Unpack `cover.tar.gz` and use the refused-input replay procedure with `--single-role cover` and `--addressed-exit-helper "$helper"`. Replay checks the helper digest, the zero gate and sender, the record, the child trace and the sealed reference computation. [Refused-input fixture and command](../uniform-exchange-refused-fixture/README.md) · [Direct-write decoder](../addressed-exit-controls/README.md)
