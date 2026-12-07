# Compiled recipient validation

The measured guest's addressed child first validates a fixed 4,480-byte slot record. Its application callback then checks the expected answer for a public qualification selector. The three binaries below have the same validator cost. The latter two accumulate every fixture mismatch into a single word before branching. [Guest validator](../../tee/nitro/src/recipient.rs) · [Application callback](../../tee/nitro/src/bin/recipient_origin.rs) · [Native replay](check_recipient_slot_count.py)

| Enrolled x86-64 guest executable SHA-256 | Admitted callback | Refused callback | Private fixture-mismatch branches |
| --- | ---: | ---: | ---: |
| `a6366dc7d2e4ee5cd77f5f412210fb5305fbe6ff235a36525cc55d39c18c40b6` | 27,826 | 27,829 | 6 |
| `f283502893eaf3073a21eb1089b4b47d5cfe2c04ffeace2e8c0fa4ca24eece9b` | 27,830 | 27,833 | 1 |
| `89935e03c12bb3f9865f69bbe6b4badb8bc6beecdfb991fe0cc936e92795db62` | 27,830 | 27,833 | 1 |

Counts start at the instantiated Rust handler's entry with an unused callback, exactly 4,480 authenticated bytes, and space for the one-byte acknowledgment. Counts end at its successful return. They include the call, body and return of `validate_slots`. The core validator alone costs **27,766 instructions**. Its first 27,757 instructions reach and execute the final validity branch regardless of the slot contents. With occupancy probes enabled those counts become 27,866 and 27,857. The enrolled callback disables those probes. The three-instruction difference between successful fixture cases comes from dispatch on the public selector.

The native replay treats every bit of every slot as symbolic and checks every computed memory address and instruction destination in the validator through the validity decision. It then follows the successful return. For the surrounding callback, it resolves the linked validator call and checks its arguments, substitutes the verified successful return and proves each private comparison branch against the exact expected bytes and four lengths. It checks the success result, one-byte acknowledgment and acceptance flag. Two executable-byte mutations redirect a SIMD load through the answer cursor and omit a fixture byte. Both fail the checks.

In the original binary, a fixture mismatch enters the rejection code after 36, 38, 40, 42, 44 or 46 callback instructions for selector 0, and three instructions later for selector 1. In the revised binary every fixture mismatch enters rejection after 50 or 53 instructions respectively. These figures exclude the validator. They stop before the error allocation and cleanup. Slot validation failure is a separate path. Kernel work, wall time, attestation, Noise, the remainder of the measured process and inference are outside these instruction counts.

Run the checker once for each exact guest executable using binutils and the repository's Triton proof environment with `triton-library==1.0.0rc4`.

```sh
python3 -B proof/v3-oblivious-inference/check_recipient_slot_count.py "$recipient_origin"
```

The strict hardware replay independently verifies the image and the challenge-bound Nitro completion. A binary replay establishes the instruction result for the selected executable. Linking it to an epoch requires the matching executable component in that epoch's enrolled image. [Image construction](build_recipient_origin_eif.py) · [Epoch replay](check_recipient_pair.py)

The retired-epoch proof assigns the revised callback to the addressed recipient. A capture that marks one of its user-mode runs external fails classification. A complete matched callback window contributes 27,830 or 27,833 instructions exactly once. Consecutive cuts add to the same complete cost. The native replay checks the validator, outer handler and inclusive constants directly against the Verus module. The epoch theorem assumes a faithful run classification and complete matched windows. [Instruction windows](recipient_callback_count.rs) · [Epoch accounting](retired_epoch.rs)

For the service-bound completion image (`89935e03…`), the compiled parent also requires successful acquisition, authenticated delivery and child wait with zero exit status before calling the NSM completion issuer. The checker identifies the two 16-byte moves of the service commitment and the pointer passed to the issuer. Changing the wait branch or the address of the commitment invalidates this replay. [Compiled signing order](check_recipient_completion_order.py)
