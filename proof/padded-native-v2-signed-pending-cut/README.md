# Signed serial outstanding response cut

`verify_pending.py` verifies the separately signed installation and stopped capture with the existing serial qualifier. It requires that the observer's signed pending nomination match the requested upstream receive at the next original ordinal. It reconstructs the current header or body lane from the committed socket prefix and compares the reached bytes with the independently supplied selected response frame. The call demand is the remaining size of that same lane.

The protected default output `verified_admitted_receive` records the prior wrapper return time, the optional exact relay precheck bracket and the sealing bracket in the original observer's elapsed monotonic clock. Its `pending_observation` is null. These bounds establish the reached callback admission and qualify it as unresolved.

A timed original receive requires all of `--timing-evidence`, `--timing-signature` and `--expected-timing-source-sha256`. The evidence is a separately signed JSON object in the `fv-zdr/native-x86-padded-v2-original-pending-receive/v1` purpose domain. The detached signature uses the independently pinned observer key from the original installation. The expected timing source hash must come from the relying party's independently selected source. The evidence includes these fields.

- `purpose`, `statement_sha256`, `response_frame_sha256`, `enrollment` and `request` bind the exact qualified stop, frame, session and addressed original receive.
- `clock` is `original-observer-monotonic-elapsed-ns`. `source_sha256` identifies the separately qualified origin of the timing evidence.
- `local_fd` and `local_identity` are the original observer's signed upstream socket descriptor and device/inode pair. `task` gives the original observer's `pid`, `tid` and `start_ticks`. `syscall` names the selected Linux x86 `recvfrom` entry.
- `wrapper_before_ns`, `syscall_entry_ns` and `pending_sample_ns` record the original wrapper sample, entry and later observation. `not_returned_through_sample` must be true and attest the observed invocation remained outstanding through the sample. The entry and sample must follow the signed precheck and precede or coincide with the lower sealing sample.

The resulting `verified_original_pending_receive` exposes the existing typed stopped-response shape under `pending_observation`. It retains the original wrapper sample as `entry_ns` for matching a later original return and preserves the independently endorsed kernel entry separately. `returned` is null. The output can be written once to an owner-only file using `--output`.

The observer's ability to attribute the exact syscall, task, descriptor, original clock origin and outstanding interval to this invocation depends on a separately qualified timing source. This adapter validates the endorsement and its binding to the stop. Obtaining that evidence on the deployed x86 profile remains outstanding. The tests use archive-derived cuts and ephemeral signatures, including synthetic timing evidence for the controls.
