"""Re-read the admitted fixed-file sidecar handoff from the supervisor and decoder traces."""
import argparse
import json
from pathlib import Path
import re

from addressed_reference import BALANCED_GATE, EXIT_IMAGES, GATED_IMAGES, framed_gate, read_addressed_report
from check_owner_encoder_trace import check as check_owner
from canonical_candidate_profile import COMPLETION_STAGE_PROFILES, FRAMED_PROFILES, supervised_evidence
from development_profiles import FIXTURE_CASES
from dispatcher_trace import children


def check(capture):
    owner = check_owner(capture)
    if owner.get("file_read_returns") != [65, 0] or owner["admitted"] is not True:
        raise ValueError("expected admission from the fixed record file")
    session = capture / "session"
    profile = json.loads((session / "candidate-owner.json").read_bytes())["profile"]
    report = json.loads((session / "summary.json").read_bytes())
    reference = read_addressed_report(session / "addressed-reference.json", report["readiness"], capture=capture)
    pin = reference["addressed_exit_sha256"]
    if profile in FRAMED_PROFILES:
        if pin != framed_gate(profile)[1]:
            raise ValueError("different enrolled decoder for admitted framed profile")
    elif pin == BALANCED_GATE:
        raise ValueError("balanced decoder requires its enrolled framed profile")
    expected = FIXTURE_CASES["boundary64"][1].encode()
    times = reference["events"]
    gate = report["readiness"]
    staged = report["staged_publication"]
    if profile in COMPLETION_STAGE_PROFILES:
        from dispatcher_reads import check as check_reads
        from native_closed_stage import completion_source, replay_events
        from check_public_deadlines import check_details, enrolled_reader
        from writer_retirement import check as check_guard
        reader = json.loads((session/"notification-reader.json").read_bytes())["pid"]
        reads = check_reads(reference["private_output_reads"],expected,gate["start_ns"],gate["observed_ns"])
        staged = replay_events(staged,profile,reads,capture,reader)
        guard = check_guard(report["writer_retirement"],gate["deadline_ns"],reads)
        physical=enrolled_reader(profile,reference,expected,staged,guard)
        details = check_details(capture,reader,staged,guard,reads["cumulative_bytes"],poll_masks=reads["poll_masks"],
                                fixed_reader=physical,
                                prelaunched_decoder_pid=reference["reported_sidecar_pid"],
                                prelaunched_sender_pid=gate["sender_pid"])
        completion_source(profile,details)
    if (reference["addressed_exit_sha256"] not in EXIT_IMAGES or "refusal_work" in reference
            or reference["binary"] != supervised_evidence(profile)["reference"]["sha256"]
            or reference["reference_images"] != {"executable":"sealed-memfd", "checkpoint":"immutable-fd"}
            or reference["record_hex"] != "563341310000000200000011000001e8"
            or reference["answer_hex"] != expected.hex() or reference["answer"].encode() != expected
            or not reference["private_text_present"] or gate["bit"] != 1 or report["client_exit"] != 0
            or staged["bytes"] != len(expected)
            or not gate["observed_ns"] <= times["client_success_seen_ns"] <= times["slot_published_ns"]
                      <= times["slot_taken_ns"] <= times["decoded_ns"]
            or times["forwarded_ns"] > times["slot_taken_ns"]):
        raise ValueError("different fixed-file answer or authorized slot handoff")
    traces = {int(file.name.split(".")[-1]):file.read_text().splitlines()
              for file in capture.glob("checkpoint.timer.*")}
    width = 17 if reference["addressed_exit_sha256"] in GATED_IMAGES else 16
    read = re.compile(rf"read\(0, 0x[0-9a-f]+, 0x2000\)\s+= {width:#x}")
    write = re.compile(rf"write\(0x1, 0x[0-9a-f]+, {len(expected):#x}\)\s+= {len(expected):#x}")
    exited = re.compile(r"exit_group\(0\)\s+= \?")
    decoders = []
    for pid, rows in traces.items():
        if len(rows)<3 or not (read.fullmatch(rows[-3]) and write.fullmatch(rows[-2]) and exited.fullmatch(rows[-1])):
            continue
        transfers = [line for line in rows if line.startswith(("read(0,", "write(", "writev(", "sendto(", "sendmsg(", "sendmmsg("))]
        if transfers == rows[-3:-1]:
            decoders.append(pid)
    if len(decoders)!=1 or decoders[0] in (owner["encoder_pid"],owner["owner_tid"],gate["sender_pid"]):
        raise ValueError("missing or ambiguous successful sidecar transfer")
    pid, = decoders
    if "sidecar_report_hex" in reference and reference["reported_sidecar_pid"] != pid:
        raise ValueError("sidecar report identifies a different decoder")
    signal = re.compile(rf"--- SIGCHLD \{{si_signo=SIGCHLD, si_code=CLD_EXITED, si_pid={pid}, si_uid=\d+, si_status=0, .*\}} ---")
    supervisor = json.loads((session / "notification-reader.json").read_bytes())["pid"]
    # The consumer can be created by a producer thread. Follow only CLONE_THREAD
    # children to keep every candidate inside the enrolled supervisor process.
    siblings = set()
    pending = [supervisor]
    while pending:
        task = pending.pop()
        new = set(children(traces[task])) - siblings
        if supervisor in new:
            raise ValueError("cyclic supervisor thread lineage")
        siblings.update(new)
        pending.extend(new)
    signals = [(tid,i) for tid in siblings | {supervisor} for i,line in enumerate(traces[tid])
               if signal.fullmatch(line)]
    if len(signals)!=1:
        raise ValueError("missing or repeated successful child exit on the enrolled supervisor")
    writers = []
    for tid in siblings - {owner["owner_tid"]}:
        rows = traces[tid]
        written = [(i,line) for i,line in enumerate(rows)
                   if line.startswith(("write(", "writev(", "sendto(", "sendmsg(", "sendmmsg("))]
        if len(written)!=1:
            continue
        sent,line = written[0]
        m = re.fullmatch(rf"write\((0x[0-9a-f]+), 0x[0-9a-f]+, {width:#x}\)\s+= {width:#x}",line)
        if (m and int(m[1],16)>2 and sent+1<len(rows) and re.fullmatch(rf"close\({int(m[1],16)}\)\s+= 0",rows[sent+1])
                and re.fullmatch(r"exit\(0\)\s+= \?",rows[-1])):
            writers.append((tid,sent))
    if len(writers)!=1:
        raise ValueError("missing or ambiguous supervisor sidecar record write and close")
    tid,sent = writers[0]
    if signals[0][0] == tid and signals[0][1] <= sent+1:
        raise ValueError("sidecar child exit precedes its complete record")
    return dict(decoder_sha256=reference["addressed_exit_sha256"],consumer_tid=tid,decoder_pid=pid,exit_signal_tid=signals[0][0],
                authorized_record=reference["record_hex"],stdin_bytes=width,stdout_bytes=len(expected),
                answer_hex=expected.hex(),exit_code=0)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("capture",type=Path)
    print(json.dumps(check(cli.parse_args().capture),indent=2))
