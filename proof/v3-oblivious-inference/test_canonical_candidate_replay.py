"""Offline candidate replay controls; historical rows serve only as typed trace inputs."""
from contextlib import ExitStack
import json
from pathlib import Path
import shutil
import os
import re
import subprocess
import sys
import threading
import tempfile
import unittest

from canonical_candidate_replay import CLIENT, ENCODER, POLICY, PROFILE, dispatcher, enrollment, launch_settings, owner, owner_receives, paired_result
from cover_transport import archive_worker
from dispatcher_trace import archive as archive_dispatcher, check as check_dispatcher
from prearmed_trace import archive
from replay_session import checkpoint_result
from replay_shared_writer_launch import load

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE/'dispatcher-cover-absolute-wait-fixture'


class CandidateReplay(unittest.TestCase):
    def setUp(self):
        self.report = load(ARCHIVE/'summary.json')
        self.event = self.report['readiness']
        self.ticket = load(ARCHIVE/'local-ticket.json')
        self.stream = load(ARCHIVE/'ticket-stream.json')
        self.endpoint = load(ARCHIVE/'ticket-endpoint.json')
        self.enrolled = dict(profile=PROFILE,role='cover',client_sha256=CLIENT,encoder_sha256=ENCODER,
                             policy_sha256=POLICY,pid=self.event['sender_pid'],process_inode=self.event['sender_inode'],
                             stdin_kind='socket',stdin_inode=self.endpoint['child_stdin'][1])
        self.report['client_sha256'] = CLIENT
        start = self.event['start_ns']
        self.exchange = dict(profile=PROFILE,pid=self.enrolled['pid'],process_inode=self.enrolled['process_inode'],
            owner_tid=22,port_fd=8,prompt_query_ns=start+1,prompt_decision_ns=start+2,prompt_accepted=True,request_cue_ns=start+3,
            ticket_observed_ns=self.stream['observed_ns'],eof_ns=self.stream['eof_ns'])

    def check_owner(self):
        owner(self.exchange,self.enrolled,self.ticket,self.stream,self.endpoint,self.event)

    def test_masked_worker_projection(self):
        from cover_transport import worker_body
        started="rt_sigprocmask(SIG_SETMASK, [], NULL, 8) = 0"
        stopped="rt_sigprocmask(SIG_BLOCK, ~[RT_1], NULL, 8) = 0"
        call="close(9) = 0"
        end="exit(0) = ?"
        self.assertEqual(worker_body([started,call,stopped,end]),[call,end])
        for bad in ([call,stopped,end], [started,call,end], [started,stopped,call,end],
                    [started,started,call,stopped,end], [started,call,stopped,end.replace("0","1")]):
            with self.subTest(rows=bad), self.assertRaises(ValueError):
                worker_body(bad)

    def test_offer_approval_cannot_be_reassigned(self):
        from check_dispatcher_epochs import check_approval
        from replay_session import read_frames
        frames = read_frames((ARCHIVE/"public-frames.bin").read_bytes())
        receipt = load(ARCHIVE/"replay.json")["approval"]
        at = self.report["offer_observed_at"]
        policy = self.report["policy_sha256"]
        check_approval(receipt, frames, at, policy)
        for field, bad in (("challenge","00"*32), ("offer_sha256","00"*32), ("policy_sha256","00"*32),
                           ("responder_key","00"*32), ("verification_time",at+1), ("version",True),
                           ("max_request_bytes",0), ("max_response_bytes",0)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError,"approval"):
                check_approval(dict(receipt,**{field:bad}), frames, at, policy)

    def test_single_attempt_replays_only_its_registered_role(self):
        import canonical_candidate_replay as replay
        from canonical_candidate_profile import SPECIALIZED_WORKER, candidate
        from audit_campaign import initialize, reserve, complete_candidate, evaluate
        from unittest.mock import patch
        pins = candidate(SPECIALIZED_WORKER)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ledger = root/"campaign"
            plan = dict(planned=2, alpha="1/40")
            initialize(ledger, dict(histories=[[]], left=plan, right=plan))
            reserve(ledger, "cover", root/"interrupted-cover", candidate_profile=pins.name)
            executable = root/"executable"
            executable.touch()
            args = (executable,)*4
            for role in ("genuine","cover"):
                folder = root/role
                key = reserve(ledger, role, folder, candidate_profile=pins.name)
                (folder/"session").mkdir(parents=True)
                for name in ("result.json","session/summary.json","session/public-frames.bin"):
                    (folder/name).write_bytes(b"local fixture")
                complete_candidate(ledger, folder, key)
                arm = dict(module=role, challenge=role.encode(), setup=("instance","name",(1,2),3),
                           clock=True, measured=False, counted=False, cutoff_seconds=210, receipt=1,
                           delivered="private", receipt_visibility_timer=True, enclave_departure=dict(first_absence_upper_ns_from_launch=None,
                           final_query_completed_ns_from_launch=330_000_000_000))
                if role == "cover":
                    arm["shared_owner_reply_buffer"] = True
                    arm["common_sidecar_report"] = True
                with ExitStack() as stack:
                    for name in ("Image","check_selector","module_tools"):
                        stack.enter_context(patch.object(replay,name))
                    stack.enter_context(patch.object(replay,"digest",side_effect=[replay.VERIFIER,pins.encoder]))
                    size = replay.supervised_evidence(pins.name)["image"]["image_bytes"]
                    stack.enter_context(patch("addressed_reference.digest_size",return_value=(pins.image,size)))
                    view = stack.enter_context(patch.object(replay,"session_view",return_value=(folder,{})))
                    check = stack.enter_context(patch.object(replay,"check_arm",return_value=arm))
                    result = replay.replay_captures(*args, {role:folder}, fixture_case="hello",
                            private_prompt=b"other" if role=="cover" else None, candidate_profile=pins.name,campaign=ledger,
                            require_common_sidecar_report=role=="cover")
                    self.assertEqual(check.call_args.args[3], role)
                    self.assertEqual(check.call_count, 1)
                    self.assertEqual(check.call_args.args[9], b"other" if role=="cover" else None)
                    self.assertEqual(view.call_args.args[0], folder)
                    self.assertIs(result["receipt_visibility_timer"],True)
                    self.assertEqual("shared_owner_reply_buffer" in result, role == "cover")
                    self.assertEqual("common_sidecar_report" in result, role == "cover")
                    self.assertEqual(result["campaign_attempt"], key)
                    if role == "genuine":
                        # Single replay succeeded with zero completed cover captures.
                        counts = evaluate(ledger, {})["right"]
                        self.assertEqual((counts["reserved_slots"],counts["retained"],counts["attempts_upper"]), (1,0,2))
                    self.assertEqual(result["readiness_and_absence"], {"ready":True,"absence_reported_by_threshold":False})
                    self.assertNotIn("delivered", result)
                    self.assertNotIn("same_observed_outcome", result)
                with self.assertRaisesRegex(ValueError,"campaign"):
                    replay.replay_captures(*args, {"cover" if role=="genuine" else "genuine":folder},
                                           candidate_profile=pins.name,campaign=ledger)

    def test_genuine_fixed_prompt_pipe_and_reader(self):
        from canonical_candidate_replay import check_prompt_writer, preloaded_reads
        pipe = "pipe2([15, 16], O_CLOEXEC) = 0"
        birth = "clone(child_stack=NULL, flags=SIGCHLD) = 14"
        write = "write(0x10, 0x5130, 0x41) = 0x41"
        close = "close(16) = 0"
        drop = "close(15) = 0"
        check_prompt_writer([pipe,birth,drop,write,close],14,16)
        for rows in ([pipe,drop,birth,write,close], [pipe,write,birth,drop,close], [pipe,birth,drop,write,write,close],
                     [pipe,close,birth,drop,write,close], [pipe,birth,drop,write.replace("0x41)","0x40)"),close],
                     [pipe.replace("[15, 16]","[16, 15]"),birth,drop,write,close]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                check_prompt_writer(rows,14,16)
        dup = "fcntl(0, F_DUPFD_CLOEXEC, 3) = 5"
        reads = ["read(0x5, 0x1100, 0x41) = 0x3", "read(0x5, 0x1103, 0x3e) = 0x3e", "close(5) = 0"]
        preloaded_reads([dup,*reads],False,traced_owner_dup=True)
        for bad in (dup.replace("(0,","(1,"),dup.replace("= 5","= 6")):
            with self.assertRaises(ValueError):
                preloaded_reads([bad,*reads],False,traced_owner_dup=True)

    def test_interrupted_owner_stream_preserves_each_cursor(self):
        from canonical_candidate_replay import preloaded_reads
        dup = "fcntl(0, F_DUPFD_CLOEXEC, 3) = 5"
        signal = "--- SIGUSR1 {si_signo=SIGUSR1} ---"
        restart = "? ERESTARTSYS (To be restarted if SA_RESTART is set)"
        eintr = "-1 EINTR (Interrupted system call)"
        read = "read(0x5, 0x1000, 0x41) = "
        tail = "read(0x5, 0x1003, 0x3e) = "
        cue = "write(0x5, 0x8010, 0x1) = "
        decision = "read(0x5, 0x2000, 0x1) = "
        rows = [dup,read+restart,signal,read+"0x3",tail+eintr,tail+"0x3e",
                cue+restart,signal,cue+"0x1",decision+eintr,decision+"0x1","close(5) = 0"]
        preloaded_reads(rows,True,traced_owner_dup=True)
        raw_restart = [row.replace(restart,"-1 ERESTARTSYS (Unknown error 512)") for row in rows]
        preloaded_reads(raw_restart,True,traced_owner_dup=True)
        for index, changed in ((0,dup.replace("(0,","(1,")),(4,tail.replace("1003","1004")+eintr),
                               (6,cue.replace("8010","8011")+restart),(6,cue+"0x0"),
                               (9,decision.replace("0x5,","0x6,")+eintr),(9,decision+"-1 EIO"),
                               (10,decision.replace("2000","2001")+"0x1"),(11,"close(6) = 0")):
            with self.subTest(index=index, changed=changed), self.assertRaises(ValueError):
                preloaded_reads([*rows[:index],changed,*rows[index+1:]],True,traced_owner_dup=True)
        with self.assertRaises(ValueError):
            preloaded_reads([*rows[:6],"read(0x5, 0x1041, 0x0) = "+eintr,*rows[6:]],True,traced_owner_dup=True)

    def test_owner_decision_samples_match_first_attempt_and_successful_return(self):
        from dispatcher_trace import decision_observations, check_decision_observations
        cue = "write(0x5, 0x1200, 0x1) = 0x1"
        prefix = "read(0x5, 0x2000, 0x1"
        retry = prefix+") = -1 ERESTARTSYS (Unknown error 512)"
        before = ["read(0x5, 0x1100, 0x41) = 0x41",cue]
        final = before+[retry,"--- SIGUSR1 ---",prefix+") = 0x1","close(5) = 0"]
        samples = {}
        decision_observations(before+[prefix],10,samples)
        self.assertEqual(set(samples),{"entry"})
        decision_observations(final,25,samples)
        self.assertEqual(check_decision_observations(final,samples,0,30),{"entry":10,"return":25})
        for key,field,value in (("entry","line",4),("return","line",2),("entry","length",12),
                                 ("return","seen_ns",31),("entry","seen_ns",26),("return","fd",6),("entry","address",8193)):
            changed = {**samples,key:{**samples[key],field:value}}
            with self.assertRaises(ValueError):
                check_decision_observations(final,changed,0,30)
        for raw in ([*before,prefix+"0) = 0x10"], [cue.replace("0x5","0x4"),*final[2:]]):
            with self.assertRaises(ValueError):
                check_decision_observations(raw,samples,0,30)

    def test_cover_preload_stays_on_the_same_port_and_buffer(self):
        from canonical_candidate_replay import cover_preload
        birth = "clone(child_stack=NULL, flags=SIGCHLD) = 14"
        a = "sendto(0x7, 0x100, 0x41, 0, 0, 0) = 0x40"
        b = "sendto(0x7, 0x140, 0x1, 0, 0, 0) = 0x1"
        seal = "fcntl(11, F_ADD_SEALS, F_SEAL_SEAL|F_SEAL_SHRINK|F_SEAL_GROW|F_SEAL_WRITE) = 0"
        cover_preload([seal,birth,a,b],14,7,4,11)
        for rows in ([birth,seal,a,b], [seal.replace("WRITE","FUTURE_WRITE"),birth,a,b],
                     [seal,birth,"close(11) = 0",a,b], [birth,a,b]):
            with self.assertRaisesRegex(ValueError, "retained"):
                cover_preload(rows,14,7,len(rows),11)
        cover_preload([birth,a,b],14,7,3)
        for rows in ([birth,b,a], [a,birth,b], [birth,a,b.replace("0x140","0x100")],
                     [birth,a,"close(7) = 0",b], [birth,a,b.replace("0x7","0x9")]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                cover_preload(rows,14,7,len(rows))

    def test_role_and_pid_binding(self):
        enrollment(self.enrolled,'cover',self.report,self.event)
        for key,value in [('role','genuine'),('client_sha256','x'),('encoder_sha256','x'),('stdin_kind','pipe'),
                          ('process_inode',1),('pid',True),('policy_sha256','x'),('profile','x')]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                enrollment(dict(self.enrolled,**{key:value}),'cover',self.report,self.event)
        with self.assertRaises(ValueError):
            checkpoint_result(self.report)
        checkpoint_result(self.report,dispatcher_clients=(CLIENT,))

    def test_supervised_epoch_rejects_historical_policy_before_offer_verification(self):
        from canonical_candidate_profile import SUPERVISED, candidate, supervised_evidence
        from check_dispatcher_epochs import check_epoch
        pins=candidate(SUPERVISED)
        with self.assertRaisesRegex(ValueError,'different dispatcher policy'):
            check_epoch(ARCHIVE,dict(self.report,policy_sha256=pins.policy,client_sha256=pins.client),
                        supervised_evidence()['image'],None,None,None,
                        profiles=((pins.image,pins.client,pins.policy),),policy_pin=pins.policy)

    def test_two_profiles_cannot_substitute_enrollment_or_owner(self):
        from canonical_candidate_profile import SUPERVISED, candidate
        pins = candidate(SUPERVISED)
        row = dict(self.enrolled,profile=pins.name,client_sha256=pins.client,
                   policy_sha256=pins.policy,encoder_sha256=pins.encoder)
        report = dict(self.report,client_sha256=pins.client,policy_sha256=pins.policy)
        enrollment(row,'cover',report,self.event,SUPERVISED)
        for record,summary,selected in ((row,report,None),(self.enrolled,self.report,SUPERVISED),
                                        (row,self.report,SUPERVISED),(self.enrolled,report,None)):
            with self.assertRaises(ValueError):
                enrollment(record,'cover',summary,self.event,selected)
        exchange = dict(self.exchange,profile=pins.name)
        owner(exchange,row,self.ticket,self.stream,self.endpoint,self.event,SUPERVISED)
        with self.assertRaises(ValueError):
            owner(self.exchange,row,self.ticket,self.stream,self.endpoint,self.event,SUPERVISED)
        for selected in (None,SUPERVISED):
            with self.assertRaises(ValueError):
                owner(exchange,self.enrolled,self.ticket,self.stream,self.endpoint,self.event,selected)

    def check_exchange_outcomes(self, family):
        import tarfile
        from replay_session import read_frames
        challenges = set()
        modules = set()
        for case, admitted in (("admitted", True), ("refused", False)):
            folder = HERE / f"uniform-{family}-{case}-fixture"
            pair = load(folder / "pair.json")
            for role in ("genuine", "cover"):
                with self.subTest(family=family, case=case, role=role), tarfile.open(folder / f"{role}.tar.gz") as archive:
                    def read(name):
                        return archive.extractfile(f"{role}/session/{name}").read()
                    frames = read_frames(read("public-frames.bin"))
                    summary = json.loads(read("summary.json"))
                    self.assertEqual(tuple(len(frames[k]) for k in ("request", "response", "receipt")), (1081,46,32))
                    self.assertEqual(summary["readiness"]["bit"], int(admitted))
                    self.assertEqual(summary["client_exit"], int(not admitted))
                    self.assertEqual(summary["staged_publication"]["bytes"], 3 if admitted else 0)
                    if role == "cover":
                        self.assertIs(json.loads(read("candidate-owner.json"))["prompt_accepted"], admitted)
                        self.assertEqual(json.loads(read("addressed-reference.json"))["answer"], "2 +" if admitted else "")
                    else:
                        self.assertEqual(summary["answer"], "2 +" if admitted else "")
                    challenges.add(frames["challenge"])
                    modules.add(pair["signed_modules"][role])
        return challenges, modules

    def test_exchange_and_decode_roles_share_framed_exchange_widths(self):
        exchange, decode = [self.check_exchange_outcomes(family) for family in ("exchange", "decode")]
        for left, right in zip(exchange, decode):
            self.assertEqual((len(left), len(right), len(left | right)), (4, 4, 8))

    def test_post_checkpoint_archives_match_their_supervisor_provenance(self):
        import hashlib
        manifests = []
        for case in ("admitted", "refused"):
            folder = HERE / f"uniform-decode-{case}-fixture"
            pair = load(folder / "pair.json")
            for role in ("genuine", "cover"):
                p = load(folder / f"{role}-supervisor.json")
                self.assertEqual(p["archive_sha256"], hashlib.sha256((folder / f"{role}.tar.gz").read_bytes()).hexdigest())
                self.assertEqual(p["signed_module"], pair["signed_modules"][role])
                self.assertEqual((p["role"], p["profile"]), (role, pair["profile"]))
                manifests.append((p["supervisor_revision"], p["source_sha256"]))
        self.assertEqual(manifests, [manifests[0]] * 4)

    def test_prompt_and_cutoff_are_distinct(self):
        self.check_owner()
        for key,value in [('prompt_accepted',False),('request_cue_ns',None),('request_cue_ns',self.exchange['eof_ns']),
                          ('reply_buffer','unknown'),('pid',1),('prompt_decision_ns',self.exchange['eof_ns']),('ticket_observed_ns',1)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                owner(dict(self.exchange,**{key:value}),self.enrolled,self.ticket,self.stream,self.endpoint,self.event)
        self.enrolled['stdin_inode'] += 1
        with self.assertRaises(ValueError):
            self.check_owner()

    def test_semantic_refusal_requires_authenticated_request_cue_and_zero_ticket(self):
        from canonical_candidate_profile import UNIFORM_EXCHANGE_RECIPIENT
        name = UNIFORM_EXCHANGE_RECIPIENT
        self.exchange.update(profile=name, prompt_accepted=False)
        self.enrolled["profile"] = name
        self.ticket.update(bit=0, local_receipt=0)
        self.stream["bit"] = self.event["bit"] = 0
        def replay():
            owner(self.exchange, self.enrolled, self.ticket, self.stream, self.endpoint, self.event,
                  name, refused=True)
        replay()
        for record, key, value in ((self.exchange, "prompt_accepted", True),
                                   (self.exchange, "request_cue_ns", None),
                                   (self.ticket, "local_receipt", 1), (self.event, "bit", 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                from unittest.mock import patch
                with patch.dict(record, {key:value}):
                    replay()

    def test_zero_allows_missing_or_late_cue(self):
        self.ticket.update(bit=0,local_receipt=0)
        self.stream['bit']=self.event['bit']=0
        for cue in (None,self.exchange['eof_ns']):
            self.exchange['request_cue_ns']=cue
            self.check_owner()
        self.ticket['local_receipt']=self.stream['bit']=1
        with self.assertRaises(ValueError):
            self.check_owner()

    def test_live_credentialed_owner(self):
        for phase in ('early', 'late', 'absent'):
            with self.subTest(phase=phase), tempfile.TemporaryDirectory() as tmp:
                run=Path(tmp)
                subprocess.run(['strace','-ff','-qq','-e','trace=recvmsg,recvfrom,sendto,sendmsg,sendmmsg,write,writev,clone,clone3,close,exit',
                                '-e','raw=recvfrom,sendto,sendmsg,sendmmsg,write,writev','-o',str(run/'checkpoint.timer'),sys.executable,
                                __file__,'--capture-owner',str(run),phase],check=True,timeout=15)
                row,reader,local=load(run/'sample.json')
                owner_receives(run,row,reader,local)
                trace=run/f"checkpoint.timer.{row['owner_tid']}"
                original=trace.read_text()
                port = row["port_fd"]
                first, second = [line for line in original.splitlines() if line.startswith(f"sendto({port:#x},")]
                retry = first.split("=")[0] + "= -1 EINTR (Interrupted system call)"
                trace.write_text(original.replace(first, retry + "\n" + first, 1))
                owner_receives(run,row,reader,local)
                before, after = original.rsplit(second,1)
                for replacement in ("", second + "\n" + second,
                                    re.sub(r", 0x[0-9a-f]+,", ", 0x1,", second, count=1),
                                    second.replace(", 0x1, 0,", ", 0x2, 0,"),
                                    second.replace("sendto(", "writev(")):
                    trace.write_text(before + replacement + after)
                    with self.assertRaises(ValueError):
                        owner_receives(run,row,reader,local)
                for changed in (original.replace('iov_base="P"', 'iov_base="A"'),
                                original.replace(f"pid={row['pid']},", "pid=0,"),
                                original.replace('SCM_PIDFD','SCM_RIGHTS')):
                    trace.write_text(changed)
                    with self.assertRaises(ValueError):
                        owner_receives(run,row,reader,local)

    def test_genuine_zero_retains_transport_and_failure_exit(self):
        genuine = HERE/'dispatcher-genuine-absolute-wait-fixture'
        summary = load(genuine/'summary.json')
        ids = check_dispatcher(genuine,summary)
        pid, worker, sender = summary['checkpoint_client_pid'],ids['worker_tid'],ids['dispatcher_tid']
        summary.update(client_sha256=CLIENT,answer='',client_exit=1)
        summary['readiness'].update(bit=0,joined_handoff='direct-slot-v1')
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            session = run/'session'
            session.mkdir()
            for name in ('timer-entry.json','dispatcher-entry.json'):
                shutil.copyfile(genuine/name,session/name)
            parent = (genuine/'prearmed.trace').read_text().replace('BUF','0x123').replace('ADDR','0x123')
            terminal = 'write(0x2, 0x123, 0x1d) = 0x1d\nexit_group(1) = ?\n'
            (run/f'checkpoint.timer.{sender}').write_text((genuine/'dispatcher.trace').read_text().replace('BUF','0x123')+'exit(0) = ?\n')
            transfer = ('sendto(0x3, 0x123, 0x43d, 0x4000, 0, 0) = 0x43d\n'
                        'sendto(0x3, 0x123, 0x24, 0x4000, 0, 0) = 0x4\n'
                        'sendto(0x3, 0x127, 0x20, 0x4000, 0, 0) = 0x20\nclose(3) = 0\nexit(0) = ?\n')
            (run/f'checkpoint.timer.{worker}').write_text(transfer)
            coordinator = run/f'checkpoint.timer.{pid}'
            coordinator.write_text(parent+terminal)
            archive(coordinator,session)
            archive_dispatcher(session,pid)
            dispatcher(run,session,'genuine',summary,None)
            for changed in (terminal.replace('0x2,','0x1,'),terminal.replace('exit_group(1)','exit_group(0)'),
                            'exit_group(1) = ?\n'):
                coordinator.write_text(parent+changed)
                archive(coordinator,session)
                with self.assertRaises(ValueError):
                    dispatcher(run,session,'genuine',summary,None)
            coordinator.write_text(parent+terminal)
            archive(coordinator,session)
            for changed in (transfer.replace('0x24,','0x4,'),transfer.replace('close(3)','close(4)'), ''):
                (run/f'checkpoint.timer.{worker}').write_text(changed)
                with self.assertRaises(ValueError):
                    dispatcher(run,session,'genuine',summary,None)

    def test_public_launch_and_instrumentation_match(self):
        from canonical_candidate_profile import ENCLAVE_NAME
        run = load(ARCHIVE/'result.json')
        run['launch']['EnclaveName'] = ENCLAVE_NAME
        setup = launch_settings(run,'instance-a')
        arm = dict(module='a',challenge=b'a',setup=setup,cutoff_seconds=30,clock=True,measured=False,
                   counted=False,receipt=0,writer_bytes=0,delivered='')
        other = dict(arm,module='b',challenge=b'b')
        with self.assertRaisesRegex(ValueError, "different host departure"):
            paired_result(dict(arm,enclave_departure={}),other)
        from canonical_candidate_profile import SPECIALIZED_WORKER
        threshold = 300_000_000_000
        left = dict(arm, enclave_departure=dict(first_absence_upper_ns_from_launch=threshold,
                                               final_query_completed_ns_from_launch=threshold))
        right = dict(other, enclave_departure=dict(first_absence_upper_ns_from_launch=None,
                                                  final_query_completed_ns_from_launch=threshold+1))
        checked = paired_result(left, right, SPECIALIZED_WORKER)
        self.assertTrue(checked["same_observed_outcome"])
        projection = checked["readiness_and_absence"]
        self.assertEqual(projection["threshold_ns_from_host_launch"], threshold)
        self.assertNotEqual(projection["genuine"], projection["cover"])
        self.assertTrue(paired_result(arm,other)['same_observed_outcome'])
        self.assertFalse(paired_result(arm,dict(other,receipt=1))['same_observed_outcome'])
        for key,value in [('cutoff_seconds',31),('counted',True),('clock',False),('measured',True),
                          ('setup',launch_settings(run,'instance-b'))]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                paired_result(arm,dict(other,**{key:value}))
        run['launch']['CPUIDs'] = [2,34]
        with self.assertRaises(ValueError):
            paired_result(arm,dict(other,setup=launch_settings(run,'instance-a')))
        for key,value in [('MemoryMiB',5120),('NumberOfCPUs',3),('CPUIDs',[0,0]),('EnclaveName','role-cover')]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                launch_settings(dict(run,launch=dict(run['launch'],**{key:value})),'instance-a')
        with self.assertRaises(ValueError):
            launch_settings(dict(run,allocated_small_hugepages=99),'instance-a')

    def test_raw_dispatcher_and_both_owner_exchanges(self):
        # Reconstruct a synthetic candidate sequence from actual timer/transport
        # metadata. This exercises the parser, without asserting a target launch.
        pid = self.enrolled['pid']
        baseline = load(ARCHIVE/'summary.json')
        outcome = check_dispatcher(ARCHIVE,baseline)
        tid, sender = outcome['worker_tid'],outcome['dispatcher_tid']
        self.event['joined_handoff']='direct-slot-v1'
        with tempfile.TemporaryDirectory() as tmp:
            run=Path(tmp)
            session=run/'session'
            session.mkdir()
            for filename in ('timer-entry.json','dispatcher-entry.json','local-ticket.json',
                             'worker-transport.json','ticket-endpoint.json'):
                shutil.copyfile(ARCHIVE/filename,session/filename)
            prefix='write(0xa, 0x123, 0x1) = 0x1\nread(0xa, 0x123, 0x1) = 0x1\nclose(10) = 0\n'
            parent=(ARCHIVE/'prearmed.trace').read_text().replace('BUF','0x123').replace('ADDR','0x123')
            (run/f'checkpoint.timer.{pid}').write_text(prefix+parent+'exit_group(0) = ?\n')
            (run/f'checkpoint.timer.{sender}').write_text((ARCHIVE/'dispatcher.trace').read_text().replace('BUF','0x123')+'exit(0) = ?\n')
            worker=(ARCHIVE/'cover-worker.trace').read_text().replace('BUF','0x123').replace('recvfrom(',
                'write(0xa, 0x123, 0x1) = 0x1\nclose(10) = 0\nrecvfrom(')+'exit(0) = ?\n'
            worker=worker.replace('sendto(0x3, 0x123, 0x4, 0x4000, 0, 0) = 0x4\n'
                                  'sendto(0x3, 0x123, 0x439, 0x4000, 0, 0) = 0x439',
                                  'sendto(0x3, 0x123, 0x43d, 0x4000, 0, 0) = 0x4\n'
                                  'sendto(0x3, 0x123, 0x439, 0x4000, 0, 0) = 0x439')
            worker=worker.replace('sendto(0x3, 0x123, 0x4, 0x4000, 0, 0) = 0x4\n'
                                  'sendto(0x3, 0x123, 0x20, 0x4000, 0, 0) = 0x20',
                                  'sendto(0x3, 0x123, 0x24, 0x4000, 0, 0) = 0x24')
            trace=run/f'checkpoint.timer.{tid}'
            trace.write_text(worker)
            archive(run/f'checkpoint.timer.{pid}',session)
            archive_dispatcher(session,pid)
            archive_worker(run,session,pid,tid)
            checked=dispatcher(run,session,'cover',self.report,True)
            self.assertEqual(checked['worker_tid'],tid)
            with self.assertRaises(ValueError):
                dispatcher(run,session,'cover',self.report,False)
            for changed in (worker.replace('0x43d, 0x4000','0x4, 0x4000'),worker.replace('close(10)','close(3)'),worker.replace('0xa, 0x123, 0x1','0x3, 0x123, 0x1')):
                trace.write_text(changed)
                with self.assertRaises(ValueError):
                    dispatcher(run,session,'cover',self.report,True)
                archive_worker(run,session,pid,tid)
                with self.assertRaises(ValueError):
                    dispatcher(run,session,'cover',self.report,True)


def capture_owner(run, phase):
    from candidate_owner_handoff import CandidateOwnerReference
    encoder=run/'fixture-encoder'
    encoder.write_text("#!/usr/bin/env python3\nimport os\nos.write(1,b'V3Q1'+bytes(1048))\n")
    encoder.chmod(0o700)
    ref=CandidateOwnerReference(run/'notify',3,None,direct_joined_handoff=True,
                                encoder=encoder,private_prompt=b'hello')
    program = """import os,sys,signal
signal.alarm(4)
os.write(0,b'P')
assert os.read(0,1)==bytes([1])
phase=sys.argv[1]
os.write(0,b'A'+bytes([1]) if phase=='early' else bytes([0]))
assert os.read(0,1)==bytes([int(phase=='early')])
if phase=='late': os.write(0,b'A')
"""
    with ExitStack() as cleanup:
        child=cleanup.enter_context(subprocess.Popen([sys.executable,'-c',program,phase],stdin=ref.client_end))
        cleanup.callback(child.kill)
        ref.client_pid=child.pid
        with os.fdopen(os.pidfd_open(child.pid),'rb',buffering=0) as process:
            ref.enrolled_inode=os.fstat(process.fileno()).st_ino
        ref._qualify_ticket_endpoint(child.pid,ref.enrolled_inode)
        ref.client_end.close()
        def exchange():
            ticket = ref.receive_ticket()
            ref.send_owner_bit(ticket[0])
        worker=threading.Thread(target=exchange)
        worker.start()
        worker.join(10)
        assert not worker.is_alive() and child.wait(timeout=3)==0
        ref.check_ticket_eof()
        row=dict(pid=child.pid,ticket_observed_ns=ref.ticket_receipt['observed_ns'],**ref.owner_events)
        # This scoped probe only checks the owner thread and its parent.
        reader=dict(pid=os.getpid(),tid=0,fd=ref.socket.fileno())
        (run/'sample.json').write_text(json.dumps([row,reader,ref.ticket_receipt['bit']]))
    ref.port.close()
    ref.socket.close()


if __name__=='__main__':
    if len(sys.argv)==4 and sys.argv[1]=='--capture-owner':
        capture_owner(Path(sys.argv[2]),sys.argv[3])
    else:
        unittest.main()
