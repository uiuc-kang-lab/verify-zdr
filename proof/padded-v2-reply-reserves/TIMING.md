# Prepare one protected branch for timing review

Use the wrapper on the evidence host before requesting an independent
timing signature. It reads the original ordered tables and sample
assignments, computes the original timing exclusions, and uses the
ordinary [bottom-up branch preparer](prepare_branch.py) to construct
the joint tables and reserves. It then replays the prepared branch with
the exact original host policy and independently signed allowed-action
registry.

```sh
python3 -B proof/padded-v2-reply-reserves/prepare_timed.py request.json evidence_directory private_parent/new_package
```

The request has six fields.

| Field | Content |
| --- | --- |
| `format` | `fv-zdr/padded-v2-pre-sign-timed-branch/v1` |
| `context` | The original release all-action timing context with `profile_sha256`, `proof_sha256`, `host_law_sha256`, `host_policy_sha256`, `shared`, `population_audit_sha256` and `all_action_support_sha256`. Use null for an absent population audit. The action registry must already have its own valid endorsement in this context, excluding its own digest. |
| `source_sha256` | The selected timing source from the protected evidence directory |
| `branch` | One original compact branch with both ordered optional-ticket columns, its original roots and replaceable joint rows |
| `plans` | One action map per original node. Each selected action has only `eligible_children`. The active maps cover the exact original legal actions. |
| `timing` | One action map per original node. When present, an action has `left` and `right` sample arrays in original ticket order. Omit an action or use null in its individual sample slots where evidence is unresolved. |

The original host law, its public policy replay, the signed action
registry and all audit roles must resolve to their digest-named bytes in
the evidence directory. Select the optional-ticket proof and profile from
the repository. The wrapper uses the [release timing intake](../padded-v2-serial-release-bound/timing_audit.py)
for every original positive ticket occurrence. When a sample names
`native_return_sha256`, the same release verifier replays the native
return and checks its clock, complete reply, public projection and
selected receive action. One unresolved or unassigned positive occurrence
blocks continuation credit for its complete reply in the entire action.
The preparer uses the enrolled weights for the original columns and absent ballots.

The output parent must be owner-private. The command atomically creates
a new private package and prints its report digest. The package contains
three exact, digest-named canonical files, the prepared branch, the
unsigned timing statement, and the report. The report records the timing
exclusions, matched evidence identities, and provisional root reserves.
The statement's action keys use the prepared branch digest. It covers
only this one branch.

For a release with several prepared branches, collect their statements,
check that their context and source match, and merge their disjoint
action maps into one canonical release statement before independent
review and signing. Use the prepared branch digests in the release price,
root authorization and law review inputs. The timing signer independently
qualifies the original source and every covered occurrence. Root
authority and original-law correspondence are established separately.
Only the independent timing review creates the detached timing signature.

Run the focused suite.

```sh
python3 -B -m unittest discover -s proof/padded-v2-reply-reserves -p 'test_timed.py' -v
```
