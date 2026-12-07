import json
import itertools
import os
import select
from pathlib import Path
import subprocess
import sys
import tarfile
import time
import unittest

from dispatcher_reads import check, collect, publication_lead, ready_mask, receipt_cursor_windows, receipt_schedule_fit


class DispatcherReadTest(unittest.TestCase):
    def test_pipe_data_and_hangup(self):
        for body in (b"", b"abcd"):
            with self.subTest(body=body), subprocess.Popen(
                [sys.executable, "-c", "import sys;sys.stdout.buffer.write(sys.argv[1].encode())", body.decode()],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            ) as proc:
                origin = time.monotonic_ns()
                report = {}
                data, errors = collect(proc, time.monotonic()+5, report)
                self.assertEqual((data, errors), (body, b""))
                rows = report["private_output_reads"]
                result = check(rows, body, origin, origin)
                self.assertEqual(result["select_start_ns"], [r["select_start_ns"] for r in rows])
                if body:
                    self.assertLessEqual(result["publication_upper_ns"], rows[0]["start_ns"])
                    with self.assertRaises(ValueError):
                        check(rows, body, origin, rows[0]["start_ns"]+1)
                    del rows[-1]["select_start_ns"]
                    with self.assertRaises(ValueError):
                        check(rows, body, origin, origin)
                else:
                    self.assertNotIn("publication_upper_ns", result)

    def test_hangup_with_unread_output_bounds_every_byte(self):
        origin = time.monotonic_ns()
        with subprocess.Popen([sys.executable, "-c", "print('abcdef',end='')"],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            proc.wait(timeout=5)
            report = {}
            body, _ = collect(proc, time.monotonic()+5, report, count_before_wait=True)
        rows = report["private_output_reads"]
        result = check(rows, body, origin, origin)
        self.assertEqual(body, b"abcdef")
        self.assertEqual(result["poll_masks"], [select.POLLIN|select.POLLHUP]*3+[select.POLLHUP])
        self.assertEqual(result["queued_before_wait"], [6,5,2,0])
        self.assertEqual(result["certified_ready_at_entry"], [True]*4)
        self.assertEqual(result["byte_publication_upper_ns"], [rows[0]["select_start_ns"]]*len(body))
        self.assertEqual(result["byte_publication_lower_ns"], [None]*len(body))
        self.assertEqual(result["final_writer_close_upper_ns"], rows[0]["start_ns"])
        self.assertIsNone(result["last_open_lower_ns"])
        rows[1]["poll_mask"] = select.POLLIN
        with self.assertRaisesRegex(ValueError, "reopened"):
            check(rows, body, origin, origin)
        rows[0]["poll_mask"] = select.POLLIN
        self.assertEqual(check(rows, body, origin, origin)["last_open_lower_ns"], rows[1]["select_start_ns"])
        rows[-1]["poll_mask"] = select.POLLIN|select.POLLHUP
        with self.assertRaisesRegex(ValueError, "readiness"):
            check(rows, body, origin, origin)

    def test_queue_counts_are_decoded_after_the_terminal_read(self):
        from unittest.mock import patch
        import dispatcher_reads
        body = bytes(1024)
        fd, writer = os.pipe()
        with os.fdopen(fd,"rb",buffering=0) as reader:
            with os.fdopen(writer,"wb",buffering=0) as stream:
                stream.write(body)
            events = []
            words = dispatcher_reads._PIPE_COUNT
            class ObservedFile(dispatcher_reads.io.FileIO):
                def readinto(self, storage):
                    size = super().readinto(storage)
                    events.append(("read",len(storage),size))
                    return size
            with patch.object(dispatcher_reads.io,"FileIO",ObservedFile), \
                    patch.object(dispatcher_reads,"_PIPE_COUNT",wraps=words) as count:
                def unpack(data):
                    value = words.unpack(data)
                    events.append(("unpack",value[0]))
                    return value
                count.unpack.side_effect = unpack
                report = {}
                self.assertEqual(dispatcher_reads.collect_stream(reader,time.monotonic()+5,report,True),body)
        self.assertEqual(events,[("read",1,1),("read",3,3),("read",1024,1020),("read",1024,0),
                                 ("unpack",1024),("unpack",1023),("unpack",1020),("unpack",0)])
        self.assertEqual([r["queued_before_wait"] for r in report["private_output_reads"]],[1024,1023,1020,0])

    def test_short_stream_reads_return_only_the_written_prefix(self):
        from unittest.mock import patch
        import dispatcher_reads
        fd, writer = os.pipe()
        with os.fdopen(fd,"rb",buffering=0) as reader:
            with os.fdopen(writer,"wb",buffering=0) as stream:
                stream.write(b"abcdef")
            class ShortFile(dispatcher_reads.io.FileIO):
                def readinto(self, storage):
                    storage[:] = b"?" * len(storage)
                    return super().readinto(memoryview(storage)[:1])
            with patch.object(dispatcher_reads.io,"FileIO",ShortFile):
                report = {}
                answer = dispatcher_reads.collect_stream(reader,time.monotonic()+5,report)
            self.assertEqual(answer,b"abcdef")
            self.assertEqual(os.read(fd,1),b"")
            rows = report["private_output_reads"]
            self.assertEqual([r["demand"] for r in rows],[1,3,1024,1024,1024,1024,1024])
            self.assertEqual([bytes.fromhex(r["data"]) for r in rows],[bytes([b]) for b in answer]+[b""])

    def test_count_can_exclude_a_later_byte(self):
        body = b"ab"
        rows = [dict(count_start_ns=t,select_start_ns=t+1,start_ns=t+2,end_ns=t+3,
                     queued_before_wait=count,poll_mask=mask,demand=cap,data=data)
                for t,count,mask,cap,data in [(0,1,select.POLLIN,1,"61"),(4,0,select.POLLIN,3,"62"),
                                               (8,0,select.POLLHUP,1024,"")]]
        result = check(rows,body,0,0)
        self.assertEqual(result["byte_publication_lower_ns"], [None,4])
        self.assertEqual(result["byte_publication_upper_ns"], [1,6])
        self.assertEqual(result["certified_ready_at_entry"], [True,False,False])
        rows[0]["queued_before_wait"] = 2
        with self.assertRaisesRegex(ValueError,"pipe count"):
            check(rows,body,0,0)
        rows[0]["queued_before_wait"] = 1
        del rows[1]["count_start_ns"]
        with self.assertRaisesRegex(ValueError,"pipe count"):
            check(rows,body,0,0)

    def test_hangup_interval_is_exact_for_all_chunk_boundaries(self):
        cursors = [0,1,4,6]
        body = b"abcdef"
        for actual in range(len(body)+1):
            masks = [ready_mask(pos, actual, len(body)) for pos in cursors]
            rows = [dict(poll_mask=mask,select_start_ns=i,start_ns=i,end_ns=i,
                         demand=cap,data=body[pos:pos+cap].hex())
                    for i,(pos,mask,cap) in enumerate(zip(cursors,masks,(1,3,1024,1024)))]
            lo,hi = check(rows,body,0,0)["hangup_cursor_interval"]
            for candidate in range(len(body)+1):
                produced = [ready_mask(pos,candidate,len(body)) for pos in cursors]
                self.assertEqual(produced==masks, lo<=candidate<=hi)
        # A stop after poll can distinguish buffered hangup from EOF
        # even though neither prefix contains the subsequent read.
        self.assertNotEqual(ready_mask(1,1,1), ready_mask(1,1,2))

    def test_publication_lead_uses_only_separated_corresponding_bytes(self):
        self.assertEqual(publication_lead([2,4,6,10],[None,8,9,10]),[[4,9]])
        self.assertEqual(publication_lead([6],[4]),[])
        with self.assertRaises(ValueError):
            publication_lead([1],[])

    def test_growth_after_select(self):
        for capacity, expected in ((1,b"A"),(2,b"AB")):
            with self.subTest(capacity=capacity):
                r,w = os.pipe()
                with os.fdopen(r,"rb",buffering=0) as reader, os.fdopen(w,"wb",buffering=0) as writer:
                    writer.write(b"A")
                    self.assertTrue(select.select([reader],[],[],0)[0])
                    writer.write(b"B")
                    self.assertEqual(reader.read(capacity), expected)

    def test_archived_select_return_bounds(self):
        root = Path(__file__).parent
        for arm, offset in (("real", 3468005), ("cover", 14162850)):
            folder = root / f"dispatcher-{arm}-read-chunks-fixture"
            name = "summary.json" if arm == "real" else "addressed-reference.json"
            rows = json.loads((folder/name).read_bytes())["private_output_reads"]
            target = json.loads((folder/"replay.json").read_bytes())["prearmed"]["target_ns"]
            body = b"".join(bytes.fromhex(r["data"]) for r in rows)
            result = check(rows, body, 0, target)
            self.assertEqual(result["publication_upper_ns"]-target, offset)
            self.assertNotIn("select_start_ns", result)
            self.assertEqual(result["final_writer_close_upper_ns"], rows[-1]["start_ns"])
            self.assertEqual(result["byte_publication_upper_ns"],
                             [rows[0]["start_ns"], rows[1]["start_ns"], *[rows[1]["end_ns"]]*2,
                              rows[2]["start_ns"], *[rows[2]["end_ns"]]*3])

    def test_receipt_relative_byte_counts_with_unequal_chunks(self):
        left = dict(read_start_ns=[8, 13], read_return_ns=[9, 14], cumulative_bytes=[3])
        right = dict(read_start_ns=[18, 21, 25], read_return_ns=[19, 22, 26], cumulative_bytes=[1, 3])
        self.assertEqual(receipt_cursor_windows(left, 10, right, 20),
                         dict(certain_ns=[[0, 1]], possible_ns=[[0, 2]]))
        right['cumulative_bytes'][-1] = 2
        self.assertEqual(receipt_cursor_windows(left, 10, right, 20),
                         dict(certain_ns=[[0, None]], possible_ns=[[0, None]]))

    def test_prebuffered_archives_relative_to_actual_receipts(self):
        arms = []
        for role in ('real', 'cover'):
            folder = Path(__file__).parent / f'dispatcher-{role}-prebuffered-fixture'
            summary = json.loads((folder/'summary.json').read_text())
            source = summary if role == 'real' else json.loads((folder/'addressed-reference.json').read_text())
            stamp = summary['readiness']['observed_ns']
            report = check(source['private_output_reads'], source['answer'].encode(),
                           summary['checkpoint_clock_origin_ns'], stamp)
            arms.extend([report, stamp])
        self.assertEqual(receipt_cursor_windows(*arms),
                         dict(certain_ns=[[400235907, 401916156]], possible_ns=[[399361093, 401954456]]))

    def check_archived_prefix(self, fixture, run, elapsed_ns):
        archive = Path(__file__).parent / fixture / "epochs.tar.gz"
        with tarfile.open(archive) as epochs:
            for role, expected in (("genuine", 8), ("cover", 1)):
                with self.subTest(run=run,role=role):
                    folder = f"{run}-{role}/session"
                    summary = json.load(epochs.extractfile(f"{folder}/summary.json"))
                    source = summary if role == "genuine" else json.load(
                        epochs.extractfile(f"{folder}/addressed-reference.json"))
                    event = summary["readiness"]
                    report = check(source["private_output_reads"], "Прив".encode(),
                                   event["start_ns"], event["observed_ns"])
                    stop = event["observed_ns"] + elapsed_ns
                    for times in ("read_start_ns", "read_return_ns"):
                        reads = sum(t <= stop for t in report[times])
                        self.assertGreater(reads, 0)
                        self.assertEqual(report["cumulative_bytes"][reads - 1], expected)

    def test_fixed_round_recipient_stopped_after_401_ms(self):
        self.check_archived_prefix("fixed-round-recipient-fixture", "fixed", 401_000_000)

    def test_preloaded_recipient_stopped_after_400_5_ms(self):
        self.check_archived_prefix("preloaded-recipient-fixture", "preloaded", 400_500_000)

    def test_fixed_position_read_prefix_at_400_5_ms(self):
        folder = Path(__file__).parent / "fixed-position-recipient-fixture"
        arms = []
        for role in ("genuine", "cover"):
            with tarfile.open(folder / f"{role}.tar.gz") as evidence:
                root = f"fixed-pack-{role}/session"
                summary = json.load(evidence.extractfile(f"{root}/summary.json"))
                reader = summary if role == "genuine" else json.load(
                    evidence.extractfile(f"{root}/addressed-reference.json"))
                stamp = summary["readiness"]["observed_ns"]
                rows = reader["private_output_reads"]
                report = check(rows, bytes.fromhex("32202b"), summary["readiness"]["start_ns"], stamp)
                stop = stamp + 400_500_000
                # Completed read counts at the late and early bracket endpoints.
                possible_counts = [sum(t <= stop for t in report[key])
                                   for key in ("read_return_ns", "read_start_ns")]
                self.assertEqual(possible_counts, [2, 2] if role == "genuine" else [0, 1])
                arms.extend((report, stamp))
        windows = receipt_cursor_windows(*arms, return_prefix=True)
        self.assertTrue(any(lo <= 400_500_000 and (hi is None or 400_500_000 < hi)
                            for lo, hi in windows["certain_ns"]))

    def test_uniform_publication_gate_and_returned_bytes_at_400_5_ms(self):
        folder = Path(__file__).parent / "uniform-publication-recipient-fixture"
        for role, expected_gate_ns, expected_bytes in (
                ("genuine", 500_389_255, 3), ("cover", 500_382_378, 0)):
            with self.subTest(role=role), tarfile.open(folder / f"{role}.tar.gz") as evidence:
                root = f"{role}/session"
                summary = json.load(evidence.extractfile(f"{root}/summary.json"))
                reader = summary if role == "genuine" else json.load(
                    evidence.extractfile(f"{root}/addressed-reference.json"))
                event = summary["readiness"]
                stage = summary["staged_publication"]
                self.assertEqual(stage["receipt_observed_ns"], event["observed_ns"])
                self.assertEqual(stage["gate_ns"] - event["deadline_ns"], expected_gate_ns)
                report = check(reader["private_output_reads"], b"2 +", event["start_ns"], event["observed_ns"])
                stop = event["observed_ns"] + 400_500_000
                for endpoint in ("read_return_ns", "read_start_ns"):
                    count = sum(t <= stop for t in report[endpoint])
                    self.assertEqual(([0] + report["cumulative_bytes"])[count], expected_bytes)

    def test_qualification_recipient_at_two_receipt_relative_stops(self):
        folder = Path(__file__).parent / "uniform-qualification-recipient-fixture"
        for role, early_bytes in (("genuine", 3), ("cover", 0)):
            with self.subTest(role=role), tarfile.open(folder / f"{role}.tar.gz") as archive:
                def read(name):
                    return json.load(archive.extractfile(f"{role}/session/{name}.json"))
                summary = read("summary")
                reader = summary if role == "genuine" else read("addressed-reference")
                event = summary["readiness"]
                report = check(reader["private_output_reads"], b"2 +", event["start_ns"], event["observed_ns"])
                # Count only the observed read returns. Both endpoints of each
                # syscall bracket imply the same byte count at these cuts.
                for delay, expected in ((399_500_000, early_bytes), (400_500_000, 3)):
                    stop = event["observed_ns"] + delay
                    for field in ("read_start_ns", "read_return_ns"):
                        count = sum(t <= stop for t in report[field])
                        self.assertEqual(([0] + report["cumulative_bytes"])[count], expected)

    def test_unpack_recipient_receipt_relative_byte_counts(self):
        folder = Path(__file__).parent / "uniform-unpack-recipient-fixture"
        for role, expected in (("genuine", ((3,3), (3,3))), ("cover", ((0,0), (0,1)))):
            with self.subTest(role=role), tarfile.open(folder / f"{role}.tar.gz") as archive:
                def read(name):
                    return json.load(archive.extractfile(f"{role}/session/{name}.json"))
                summary = read("summary")
                reader = summary if role == "genuine" else read("addressed-reference")
                event = summary["readiness"]
                report = check(reader["private_output_reads"], b"2 +", event["start_ns"], event["observed_ns"])
                for delay, bounds in zip((399_500_000, 400_500_000), expected):
                    stop = event["observed_ns"] + delay
                    counts = [sum(t <= stop for t in report[field]) for field in ("read_return_ns", "read_start_ns")]
                    self.assertEqual(tuple(([0] + report["cumulative_bytes"])[n] for n in counts), bounds)

    def test_exchange_refusal_eof_brackets_at_900ms(self):
        folder = Path(__file__).parent / "uniform-exchange-refused-fixture"
        for role, eof in (("genuine", True), ("cover", False)):
            with self.subTest(role=role), tarfile.open(folder / f"{role}.tar.gz") as archive:
                def read(name):
                    return json.load(archive.extractfile(f"{role}/session/{name}.json"))
                summary = read("summary")
                event = summary["readiness"]
                self.assertEqual((event["bit"], summary["staged_publication"]["bytes"]), (0, 0))
                self.assertEqual([summary["observed_payload_bytes"][k] for k in
                                  ("request", "response", "receipt")], [1081, 46, 32])
                reader = summary if role == "genuine" else read("addressed-reference")
                if role == "cover":
                    self.assertIs(read("candidate-owner")["prompt_accepted"], False)
                    self.assertEqual(read("local-ticket")["local_receipt"], 0)
                    self.assertEqual(reader["record_hex"], (b"V3A1" + bytes(12)).hex())
                report = check(reader["private_output_reads"], b"", event["start_ns"], event["observed_ns"])
                stop = event["observed_ns"] + 900_000_000
                self.assertEqual(report["cumulative_bytes"], [])
                for field in ("read_start_ns", "read_return_ns"):
                    stamp, = report[field]
                    self.assertEqual(stamp <= stop, eof)

    def test_indivisible_returns_against_all_times(self):
        left = dict(read_start_ns=[1, 4], read_return_ns=[3, 5], cumulative_bytes=[4])
        right = dict(read_start_ns=[0, 2, 4], read_return_ns=[1, 3, 4], cumulative_bytes=[2, 4])
        def outcomes(arm, tick, prefix):
            values = set()
            widths = [b-a for a, b in zip([0]+arm['cumulative_bytes'], arm['cumulative_bytes'])]+[0]
            intervals = [range(a, b+1) for a,b in zip(arm['read_start_ns'], arm['read_return_ns'])]
            for times in itertools.product(*intervals):
                seen = tuple(w for w,t in zip(widths, times) if t<=tick)
                values.add(seen if prefix else sum(seen))
            return values

        for prefix in (False, True):
            result = receipt_cursor_windows(left, 0, right, 0, return_prefix=prefix)
            for tick in range(7):
                pairs = itertools.product(outcomes(left,tick,prefix), outcomes(right,tick,prefix))
                differences = [a!=b for a,b in pairs]
                for key, expected in [('certain_ns',all(differences)), ('possible_ns',any(differences))]:
                    self.assertEqual(any(a<=tick and (b is None or tick<b) for a,b in result[key]), expected)

    def test_pipe_delay_bounds_against_ordered_release_and_return(self):
        from dispatcher_reads import pipe_return_delays
        intervals = [(lo,hi) for lo in range(4) for hi in range(lo,4)]
        for (lo,hi),(begin,end) in itertools.product(intervals,repeat=2):
            stage = {"publication_bracket_ns":None, "final_writer_close_bracket_ns":[lo,hi]}
            reads = dict(cumulative_bytes=[],read_start_ns=[begin],read_return_ns=[end])
            feasible = [r-w for w in range(lo,hi+1) for r in range(begin,end+1) if w<=r]
            if feasible:
                self.assertEqual(pipe_return_delays(reads,stage)["delays_ns"], [[min(feasible),max(feasible)]])
            else:
                with self.assertRaises(ValueError):
                    pipe_return_delays(reads,stage)

    def test_poll_spans_against_every_feasible_readiness_time(self):
        from dispatcher_reads import pipe_return_delays
        intervals = [(a,b) for a in range(5) for b in range(a,5)]
        for (lo,hi),(entry,polled) in itertools.product(intervals,repeat=2):
            reads = dict(cumulative_bytes=[],read_start_ns=[polled],read_return_ns=[polled+2],
                         select_start_ns=[entry],poll_masks=[select.POLLHUP])
            stage = dict(final_writer_close_bracket_ns=[lo,hi])
            outcomes = {(max(0,ready-entry),polled-max(ready,entry))
                        for ready in range(lo,hi+1) if ready<=polled}
            if not outcomes:
                with self.assertRaises(ValueError):
                    pipe_return_delays(reads,stage)
                continue
            row, = pipe_return_delays(reads,stage)["probes"]
            self.assertEqual(row["read_envelope_ns"],2)
            width = row["poll_envelope_ns"]
            self.assertEqual(width,polled-entry)
            low,high = row["unavailable_ns"]
            self.assertEqual(row["ready_ns"],[width-high,width-low])
            self.assertEqual({(u,width-u) for u in range(low,high+1)},outcomes)

    def test_sender_sample_precedes_first_probe_in_both_arms(self):
        from dispatcher_reads import paired_pipe_delays, pipe_return_delays
        stage = dict(final_writer_close_bracket_ns=[10,12],target_ns=9)
        reads = dict(cumulative_bytes=[],read_start_ns=[12],read_return_ns=[14],
                     select_start_ns=[8],poll_masks=[select.POLLHUP])
        def arm(end):
            return pipe_return_delays(reads,stage,frame_send_ends={"request":4,"receipt":end})
        pair = paired_pipe_delays(arm(5),arm(7))
        self.assertEqual(pair["genuine_minus_cover_receipt_send_sample_to_entry_ns"],2)
        self.assertEqual(pair["genuine_minus_cover_frame_send_sample_to_publication_target_ns"],{"request":0,"receipt":2})
        with self.assertRaisesRegex(ValueError,"precedes receipt forwarding"):
            arm(9)

    def test_eof_delay_survives_different_read_widths(self):
        from dispatcher_reads import paired_pipe_delays
        left = dict(cumulative_bytes=[1,3],delays_ns=[[1,1],[2,2],[8,10]])
        right = dict(cumulative_bytes=[],delays_ns=[[4,7]])
        self.assertEqual(paired_pipe_delays(left,right),
                         dict(matching_read_widths=False,genuine_minus_cover_eof_delay_ns=[1,6]))

    def test_one_shift_for_all_reads_against_integer_schedules(self):
        # The last return is EOF, even on an empty payload.
        intervals = [(a,b) for a in range(3) for b in range(a,3)]
        def arm(first, second):
            return dict(read_start_ns=[first[0], 3+second[0]], read_return_ns=[first[1], 3+second[1]],
                        cumulative_bytes=[1])
        def schedules(report):
            return list(itertools.product(*(range(a,b+1) for a,b in
                                            zip(report['read_start_ns'], report['read_return_ns']))))
        for a,b,c,d in itertools.product(intervals, repeat=4):
            left, right = arm(a,b), arm(c,d)
            got = receipt_schedule_fit(left, 1, right, 0)
            diffs = [(u-x-1,v-y-1) for u,v in schedules(left) for x,y in schedules(right)]
            errors = {s:min(max(abs(i-s),abs(j-s)) for i,j in diffs) for s in range(-4,4)}
            best = min(errors.values())
            opt = [s for s,e in errors.items() if e==best]
            self.assertEqual((got['minimum_max_error_without_shift_ns'],got['minimum_max_error_with_shift_ns'],
                              got['optimal_shift_range_ns']), (errors[0],best,[min(opt),max(opt)]))
        right['cumulative_bytes'] = [2]
        self.assertFalse(receipt_schedule_fit(left,1,right,0)['matching_read_widths'])
