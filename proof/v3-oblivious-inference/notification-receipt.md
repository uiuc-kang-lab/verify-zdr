# Credited notification receive in the measured origin

The service-bound origin executes a credentialed receive on its guest-local Unix datagram socket before it can complete the acquisition and sign the public result. Its success path returns the byte, samples the monotonic clock, verifies the byte against the public selector, and checks that the sample is at or after the public release deadline. The admitted fixture requires one and the refused fixture requires zero. The selector, enrolled PID, credential header and timestamp are checked independently. [Native replay](notification_receipt.py) · [Origin pipeline](../../tee/nitro/src/bin/recipient_origin/pipeline.rs) · [Completion control flow](check_recipient_completion_order.py)

| Cut in the enrolled acquisition and receiver | Cumulative caller instructions |
|---|---:|
| Call to the blocking recvmsg wrapper | 68 |
| First receiver instruction after the wrapper returns | 69 |
| Return the credential-qualified byte to acquisition | 118 |
| Call the post-receive clock | 122 |
| Complete the bit and release-time comparison | 135 |

Both bits give the same 135 caller PCs and user data addresses. The count starts at the acquisition's argument setup at 0x1a4511. It excludes interiors of the clock, timeout, recvmsg, and effective-UID helpers. A receiver suspended inside one of them may accrue other user instructions. The successful time comparison bounds when the application sampled its clock. It supplies no upper bound on time spent waiting, and no lower bound on the kernel's dequeue timestamp.

Run `notification_receipt.py ORIGIN` in the pinned Triton environment. For each bit the checker creates a fresh Linux pathname socket with SO_PASSCRED, forks one sender, accepts its single datagram, and preserves the actual raw control bytes and flags. Those returns drive the unmodified enrolled origin instructions. Replays with truncation, a second header, wrong PID or UID, illegal payload, wrong fixture bit, and an early sample fail their respective compiled checks. Mutating the truncation mask demonstrates that a formerly rejected control truncation reaches the success boundary. The checker also verifies that successful acquisition must pass the checked call and its acceptance branch before finishing the authenticated relay. [Signed pair and enrollment](recipient-pair-v2-fixture) · [Independent signature replay](check_recipient_pair.py)

The Verus join applies after a kernel copy has occurred on the selected queue. It uses the enrolled sender's PC suffix and the existing packet-lifetime proof to identify the copy even under address reuse. The checker takes both enrolled threads from a single capture cut and retains other-task and helper instructions in the total. The sender suffix starts at its timer return; the receiver's earlier prefix may already be inside the blocking wrapper. A copied packet can be credential-qualified before the sender resumes from its send. The proof retains the application sample as a separate cut. Before a copy or after a failed receive, this successful-copy refinement makes no progress claim. [Join](notification_receipt.rs) · [Queue evidence](receipt_time_profile.rs)

The signed fixtures establish successful acquisition under the enrolled code and the public selector. They do not record kernel packet lifetimes, the time of dequeue, or individual guest PCs. Relating a particular dispatcher send to that receive in a deployment still requires the queue identity and execution-cut evidence specified by the theorem. The local kernel experiment checks the ABI and the two possible bytes; it supplies no deployment probabilities.
