"""Host-side observations before the capture harness requests enclave termination."""
import time

WATCH_NS = 330_000_000_000
INTERVAL_NS = 1_000_000_000


def identities(rows):
    if not isinstance(rows, list) or any(not isinstance(row, dict) or
            not isinstance(row.get("EnclaveID"), str) or not row["EnclaveID"] for row in rows):
        raise ValueError("invalid describe-enclaves response")
    ids = [row["EnclaveID"] for row in rows]
    if len(set(ids)) != len(ids):
        raise ValueError("duplicate enclave identity")
    return ids


def observe(describe, enclave_id, launch_ns, clock=time.monotonic_ns, sleep=time.sleep):
    samples = []
    while True:
        before = clock()
        ids = identities(describe())
        after = clock()
        samples.append([before, after, ids])
        remaining = launch_ns + WATCH_NS - after
        if enclave_id not in ids or remaining <= 0:
            return {"id": enclave_id, "samples": samples}
        sleep(min(remaining, INTERVAL_NS) / 1_000_000_000)


def replay(report, lifetime_seconds=None, *, session_window=None):
    if lifetime_seconds is None:
        from canonical_candidate_profile import PUBLIC_LIFETIME, supervised_evidence
        lifetime_seconds = supervised_evidence(PUBLIC_LIFETIME)["public_lifetime_seconds"]
    if type(lifetime_seconds) is not int or lifetime_seconds <= 0:
        raise ValueError("invalid enrolled retirement lifetime")
    record = report["departure_observation"]
    enclave_id = report["launch"]["EnclaveID"]
    launch = report["departure_launch_ns"]
    seen = report["departure_running_query_ns"]
    samples = record["samples"]
    if (not isinstance(enclave_id, str) or not enclave_id or record["id"] != enclave_id
            or enclave_id not in identities(report["running"]) or type(launch) is not int or launch < 0
            or not isinstance(seen, list) or len(seen) != 2 or any(type(t) is not int for t in seen)
            or not launch <= seen[0] <= seen[1] or not isinstance(samples, list) or not samples):
        raise ValueError("different departure observation identity or initial clock")
    lower, previous = seen
    for index, sample in enumerate(samples):
        if not isinstance(sample, list) or len(sample) != 3:
            raise ValueError("invalid departure sample")
        before, after, ids = sample
        if (type(before) is not int or type(after) is not int or not isinstance(ids, list)
                or any(type(i) is not str or not i for i in ids) or len(set(ids)) != len(ids)
                or not previous <= before <= after):
            raise ValueError("invalid departure sample ordering")
        present = enclave_id in ids
        if index and before < min(previous + INTERVAL_NS, launch + WATCH_NS):
            raise ValueError("departure query issued before scheduled retry")
        if index + 1 < len(samples) and (not present or after >= launch + WATCH_NS):
            raise ValueError("continued after terminal departure observation")
        if present:
            lower = before
        previous = after
    if present and after < launch + WATCH_NS:
        raise ValueError("unfinished departure observation")
    if not present and enclave_id in identities(report["state_after_request"]):
        raise ValueError("departed enclave reappeared during cleanup")
    if session_window is not None:
        # The host starts and joins the observer between these inventory calls.
        start, finish = session_window
        if (type(start) is not int or type(finish) is not int or not 0 <= start <= finish
                or finish - start > samples[0][0] - seen[1]):
            raise ValueError("host inventory interval cannot contain the recorded session")
    return dict(outcome="present_at_final_query" if present else "absent_before_cleanup",
                last_presence_lower_ns_from_launch=lower-launch,
                final_query_completed_ns_from_launch=after-launch,
                first_absence_upper_ns_from_launch=None if present else after-launch,
                minimum_guest_clock_slack_ns_at_equal_rates=(
                    None if present else max(0, lifetime_seconds * 1_000_000_000 - (after-launch))))


def readiness_and_absence(ready, departure, threshold_ns):
    """Project a replayed capture onto two public bits at a fixed host threshold."""
    if type(ready) is not int or ready not in (0, 1) or type(threshold_ns) is not int or threshold_ns < 0:
        raise ValueError("invalid readiness bit or observation threshold")
    absence = departure["first_absence_upper_ns_from_launch"]
    finished = departure["final_query_completed_ns_from_launch"]
    if absence is None and finished < threshold_ns:
        return {"ready": bool(ready), "absence_reported_by_threshold": None}
    return {"ready": bool(ready), "absence_reported_by_threshold": absence is not None and absence <= threshold_ns}
