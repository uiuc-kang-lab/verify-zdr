# Replay a V2 price against its evidence files

The original calculator evaluates a numerical request from its declared
premises. This wrapper checks the exact request bytes and attaches the
evidence bytes before invoking that same calculator. It covers the workload,
roster, tester domain, complete tester limits, each supplied primitive and
worker reach claim, the two branch and marginal certificates, and each
declared partial packet correspondence claim.
[Original arithmetic](../padded-v2-release-pricing/README.md)

Use the exact request selected in the independent review record and obtain
its expected SHA-256 through that review. Put each referenced attachment
in an evidence directory under its lowercase SHA-256, without an extension.
An attachment used by several roles can be supplied once. The wrapper reads
regular files, hashes each distinct attachment once, and reports its role,
hash and byte count. A missing or changed attachment prevents arithmetic.

```sh
python3.11 -B proof/padded-v2-pricing-evidence/check.py request.json \
  --expected-request-sha256 "$REVIEWED_REQUEST_SHA256" \
  --evidence-directory evidence
```

The nested arithmetic report uses the original conditional status and
exact bound. The outer receipt records that the request and attachments
matched and keeps a separate qualification status. Independent review
establishes authority, native coverage, legal resource limits and the
validity of the actual branch, reach and primitive claims for the original
tester. For a partial packet claim, its digest-named attachment must support
the uncovered weight on the complete attached roster for that orientation.
The calculator checks that the attached root weight is a positive multiple
of the original packet roster mass.
The checker treats attachment formats as opaque and executes only
the repository's pricing code. Operator authorization and independent
session endorsement use the separate native x86 witness workflow.
[Native release witness](../padded-native-v2-qualification/README.md)

The regression uses synthetic evidence bytes and checks both the numerical
result and failure before calculation on substitution.

```sh
python3.11 -B proof/padded-v2-pricing-evidence/test_check.py
```
