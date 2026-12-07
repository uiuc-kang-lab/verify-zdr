# V2 work assigned to the second VM

Use the GitHub branch `work/v2-vm2-interruptions`. It starts at the handoff commit on `main`. The assigned task is a two-worker local TCP interruption replay for the padded V2 schedule. This can run on an ordinary Linux VM. The first VM owns the simulator, its weighted proof, and the selected ARM64 response-reader check. Both machines may read the shared fixtures.

## Start

On a VM with repository access and no checkout, run:

```sh
git clone https://github.com/uiuc-kang-lab/verify-zdr.git
cd verify-zdr
git switch -c work/v2-vm2-interruptions
python3 -B proof/padded-joint-schedule/replay.py --check-capture proof/padded-joint-schedule/replay-evidence.json
```

In an existing checkout, use a separate worktree:

```sh
git fetch origin
git worktree add -b work/v2-vm2-interruptions ../verify-zdr-vm2 origin/main
cd ../verify-zdr-vm2
```

The baseline checker requires Python and the checkout. It should report 22 public actions, both private records and both ciphertext receipts. Building a fresh local replay also requires the pinned Rust environment and offline Cargo dependencies used by the [existing fixture](../../proof/padded-joint-schedule/replay.py).

## Implement and check

Own `proof/padded-vm2-interruptions/`. Reuse the [two-worker schedule](../../proof/padded-joint-schedule/REPLAY.md) and [socket completion fixture](../../proof/padded-socket-completion/README.md). Use synthetic private inputs and the local fixture’s test issuer. The replay exercises loopback TCP.

1. Enroll two separate workers. Interrupt A’s 61,474-byte response after 3 bytes, after the 4-byte framing header, and one byte before the complete frame. Keep B’s connection live across the interruption. Repeat with the socket roles exchanged.
2. Record the actual received prefixes and counts. Check that the interrupted client publishes no receipt or private result and that the other recipient gets its own result exactly once. Schedule the other service’s confirmation separately and validate its receipt against the SHA-256 of its own ciphertext body. Preserve pending and returned events distinctly.
3. Provide one replay command and one audit command in a README. The audit should reconstruct the interrupted prefixes and both workers’ outcomes from a saved synthetic capture. Check that corrupting a recorded prefix and misattributing the successful receipt each fails the audit. Include the tested source commit, input hashes, and observed results. A local replay supplies functionality evidence; deployment failure rates require separate evidence.

Confine changes to the owned directory. Commit and push progress on the work branch. A first commit containing a short `STATUS.md` with the tested base and any missing prerequisites makes the handoff visible even when the VM cannot build yet. Leave build caches and private material outside Git. Use these commands from the repository root after reviewing the changes:

```sh
git add proof/padded-vm2-interruptions/
git diff --cached --check
git commit -m "Record VM2 padded interruption replay progress"
git push origin HEAD:refs/heads/work/v2-vm2-interruptions
```

## Integration on the first VM

Fetch the work branch and compare it against its merge base with main. Reproduce the audit, including the two failure controls, and check the source pins before merging. The branch stays assigned until its work is integrated or the user retires it. ARM64 release qualification and operator approval remain separate from this local task. For a second VM that already holds the unsigned ARM64 inputs, [the read-only input inspection](../../tee/release/PADDED-INPUTS.md) can run independently as well.

## Current assignment after the live replay

The six AArch64 interruption cases at `3ff34ed` have been integrated into main and independently reproduced on x86-64. Use the same work branch for the source proof. Fast-forward your checkout with `git pull --ff-only` before starting. The first VM owns the exact-fill receipt-order and port-sampling proofs.

Own `proof/padded-vm2-interruption-proof/`. Establish what follows for **every strict response cutoff** in the two-worker setting. Reuse the existing [socket completion operations](../../proof/padded-socket-completion/README.md), [addressed private queue](../../proof/padded-joint-schedule/IDEAL.md) and [six-case evidence](../../proof/padded-vm2-interruptions/README.md). Write a Verus theorem and replayable checker with the following conditions and conclusions.

- The two enrolled workers have distinct addresses and pending genuine results. The interrupted worker’s actual response reader returns a strict prefix of its own published frame. Show that this worker produces no receipt or private delivery on the reached operation and that its refusal preserves the other worker’s queue entry.
- Carry the surviving worker through its original receipt path under explicit complete-read, successful writer and addressed queue premises. Establish that it delivers its own result once and writes the framed digest of its own response. Keep service confirmation as a separately scheduled event. Apply the theorem with either worker interrupted.
- Include semantic controls for allowing a strict prefix to authorize delivery and for sending the surviving result to the wrong address. Report the strict proof receipt, exact source pins and remaining deployment assumptions. Use the six run-specific cutoffs as examples of the general result. The sampled six cases supply no frequency estimate for real interruptions.

Publish on `work/v2-vm2-interruptions` under the new owned directory. Leave the integrated fixture and its AArch64 capture intact. The capture audit reconstructs outcomes directly; its free-text `rows` summary is informational.
