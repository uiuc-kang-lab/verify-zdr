# Whole-run response risk at an installed threshold

Replay one public program, route, and response limit across the finite
enumerated family. Each environment has its own original weighted joint
law of setup, packet trials, and carried simulator randomness. The limit
is selected before the admitted executions. A finite limit enables exactly
the ranks strictly below it. The null limit enables all ranks.
[Original selector](../padded-v2-public-response-choice/response_choice.rs)

The checker preserves every original occurrence and its weight, including
stops, duplicates of the same outcome, and unresolved rows. Each environment
has positive total weight. The independent original roster supplies all
weights. A separate, sparse qualification file only classifies its occurrences.

| Classification | Required qualification | Original weight charged |
| --- | --- | --- |
| No classification | None | Full weight |
| `clean` | No original first discrepancy through the entire scored run, including its lawful stop | Zero |
| `response`, wrong prediction | Exact first qualified response at its original reached cut and matched prefix, with the original rank and preparation bit | Full weight |
| `response`, correct prediction | Same reached response and matching original successor | Full weight unless the continuation also qualifies |
| `response`, correct prediction with a qualified clean continuation | No first discrepancy from the exact shared successor at the next cut through the remaining original fuel or earlier lawful stop | Zero |

The replay sums the false-positive, false-negative and unclassified
weights, then adds matched response weight less certified clean
continuation weight. Dividing by the full original total yields a
conditional upper bound on either sign of the difference between the
original alternate packet vote and the common simulator's stopped vote.
The false-positive and false-negative weights also give a lower bound on
first-discrepancy weight. An occurrence with a partially observed but
unresolved suffix costs its full weight. Any subset of the original
occurrences can earn continuation credit. Equal outcomes may have
distinct occurrences and retain their independent weights. A local
`no_prediction` classification supplies no whole-run credit.
[First-response weighted proof](../padded-v2-response-risk/README.md) ·
[Continuation proof](../padded-v2-response-continuation/continuation.rs)

## Inputs and replay

Save the complete protected original roster as JSON with format
`fv-zdr/padded-v2-response-continuation-original/v1`.
Use the fields `format`, `installation_sha256`, `limit`, and
`environments`. The environment list contains objects with
`environment_sha256` and ordered `rows`. Each original row has
`occurrence_sha256` and nonnegative integer `weight`. Each environment
identity is unique and each occurrence identity is unique within its
environment. Distinct occurrence identities can name identical outcomes.

The protected qualification uses format
`fv-zdr/padded-v2-response-continuation-qualification/v1` with the same
top-level fields and an additional `original_law_sha256`. Its environment
and occurrence lists may omit any original entries. Each qualified row
has `occurrence_sha256`, `kind`, and the fields for its class.

- `clean` requires `whole_run_sha256`.
- `response` requires `first_response_sha256`, integer `rank` in the
  `u64` range, and Boolean `prepared`. Include
  `clean_remainder_sha256` only for a matching prediction with a
  qualified continuation.

Choose the SHA-256 pins independently for the actual installed selection,
original roster, and reviewed qualifications. Each referenced execution
evidence pointer must resolve to the exact protected bytes, stored under
its lowercase SHA-256 hex name. The qualification associates the
execution evidence with the environment, occurrence, threshold and
original roster. Replay checks the independently selected byte commitments
and recomputes the rates. The reviewing authority establishes that the selected roster
is the complete original joint law and that the referenced evidence
proves each reached prefix, preparation, successor, or scored suffix
claimed for that occurrence. The result reports aggregate counts in
original environment order and omits individual occurrence identifiers,
preparations, and ranks.

```sh
python3.11 -B proof/padded-v2-response-continuation-pricing/price.py \
  "$ORIGINAL" "$QUALIFICATION" "$PROTECTED_EVIDENCE_DIR" \
  --original-sha256 "$ORIGINAL_SHA256" \
  --qualification-sha256 "$QUALIFICATION_SHA256" \
  --installation-sha256 "$INSTALLATION_SHA256" --limit "$INSTALLED_LIMIT"
python3.11 -B -m unittest discover -s proof/padded-v2-response-continuation-pricing
```

Use a decimal `u64` limit or `all`. The Python entry point `price_fixed`
accepts the two original document byte strings, their independent SHA-256
pins, the installed limit and installation pin, and a
`read_evidence(pin)` callback that returns exact protected bytes. Passing
`expected_environment_sha256` requires a single original environment with
that identity, which is useful when an independently signed release
selection supplies a corresponding tape-conditioned law. An application
bound must identify the same compared endpoints, terminal test, and
original tape-weighted law before using this stopped-vote term.
