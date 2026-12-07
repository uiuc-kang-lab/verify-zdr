# When the selected guest completes a CPU-local epoch invalidation

The selected AArch64 guest clears a CPU's pending bit before it executes its local TLB invalidation. After a successful serialized ASID rollover, an eligible CPU on the armed ordinary context-switch path tests and clears its own bit, executes VMALLE1 between the ordered barriers and then installs the incoming context. The old bit value selects the path. An unarmed invocation bypasses the invalidation and reaches the same continuation address. The existing binary proofs establish the calling conditions, kernel layout and ordinary switch path for both selected service profiles. [Selected context switch](../guest-worker-context-switch/README.md) · [Selected worker PTE](../guest-worker-present-pte/README.md)

| Relative Image cut | What the cut establishes |
| --- | --- |
| `0x6faedc` | A successful exclusive store clears the selected bit of the appropriate 64-bit word. Failed exclusive stores retry without clearing it. Other bits stay intact. |
| `0x1c2e0` | The returned previous bit controls the conditional branch. A clear previous bit skips to `0x1c2fc`. |
| `0x1c2e4`, `0x1c2e8` | The armed path executes DSB NSHST and issues local TLBI VMALLE1. |
| `0x1c2f4`, `0x1c2f8` | DSB NSH and ISB complete the conservative acknowledgment sequence. The certificate records retirement of the final ISB in that same invocation and translation regime. An interrupted prefix can end at any earlier instruction. |

## Custody result

Eleven new Verus lemmas join the previously verified translation and stopped-custody articles *using their original definitions*. An admitted execution starts a fresh scan after the named mapping has been unpublished for every watched page, in the protected initial translation state. The cohort covers all eligible CPUs in that regime. The recognizer starts on a successful clear of a previously set bit. It records the returned path on that CPU and invocation, resets partial progress on abandonment, and stutters on suspension. For every credited CPU and every admitted prefix the history contains the successful store and all eleven subsequent ordinary instruction retirements in strictly increasing order, under the same invocation and rollover. Only completion of this sequence supplies the earlier model's `InvalidateLocal(cpu)` event. [Instruction and history proofs](completed.rs) · [Original translation state](../retired-frame-translations/README.md)

Once all CPUs in this cohort are credited, no retained CPU translation entry for a watched page names the retired frame, including entries that would be dormant under a different current ASID. The model also excludes a user walk or lookup to the frame on those pages. The actual stopped-custody transition can now acknowledge the matching requested CPU alias identified by its stable backing generation and alias inventory. The original row preserves every pending source and destination transfer and every distinct device alias. The result supplies a sufficient, conditional software criterion for this *one CPU alias*. [Stopped enclave custody](../stopped-enclave-epoch-custody/README.md)

A serial two-CPU example uses the last bits of the low and high pending words. CPU 63 completes and leaves the path before CPU 64 enters. CPU 64 successfully clears the last pending bit. Both words are now zero, even when CPU 64 is suspended before its local completion. The proof distinguishes completion on CPU 63, the partial sequence on CPU 64, and the later point where both have completed. A stale invocation or an ISB from another rollover supplies no new credit. A CPU can stay suspended indefinitely.

## Conditions on the platform

The operator or provider must identify the selected kernel, the live VMID and translation regime, kernel alternatives, the completed serialized rollover, the relevant old backing generation and the complete stable CPU and mapping roster. The old mapping must already be unpublished, including any other page table that can install it for the watched virtual addresses. The argument assumes correct page-table publication, exclusion of stale in-flight walks or later refills to this backing, the architectural effects and scope of the executed system instructions, and genuine retirement on the named CPU and activation. Any CPU hotplug, generation change, remapping or missing observation needs separate evidence. No observed deployed trace is supplied.

The selected guest’s per-CPU code does not issue a remote flush on behalf of the remaining cohort. Its CPU-local sequence supplies no IOMMU or device-cache acknowledgment, completion of a DMA transfer, inventory of device copies, sanitization or physical disposal. Those obligations remain in the stopped-custody ledger. Protected retention remains a possible outcome for any finite interruption. [V1 security experiment](../../assurance/security-experiment.md)

## Replay

The checker hashes the complete guest Image, both selected ELF images and the unchanged Rust predecessors. A small interpreter executes the original 56-byte bit helper and 32-byte caller on public bitmap fixtures. It covers all 128 possible CPU numbers, both old bit values, varied other bits and failed exclusive-store retries. Two substituted instruction encodings test the branch and local invalidation. The symbolic machine argument for the surrounding real kernel path remains the selected context-switch receipt. The combined article passes 34 strict Verus obligations, with six independently rejected changes. All fixture inputs are public integer metadata.

```sh
python3 -B check.py --sources "$repo" --kernel "$guest_image" \
  --original "$original_service" --framed "$framed_service" --verus "$verus" > /tmp/cpu-custody-result.json
cmp evidence.json /tmp/cpu-custody-result.json
```
