from contextlib import ExitStack, nullcontext
import ast
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import canonical_candidate_profile as profile
with patch.object(sys,"path",list(sys.path)):
    import session
from candidate_owner_handoff import CandidateOwnerReference
from checkpoint_observer import DispatcherObserver
from development_profiles import DISPATCH_REAL, DISPATCH_COVER, PROFILES
from mailbox_placement import image_pins


class Assembled(Exception):
    pass


class CandidateCaptureTest(unittest.TestCase):
    def setUp(self):
        # The launcher imports its historical capture template by short name.
        # Limit that search path to this test so V3 replay imports its own module.
        search = patch.object(sys,"path",[str(session.BASE),*sys.path])
        search.start()
        self.addCleanup(search.stop)

    def test_explicit_selector_preserves_archives_and_checks_pins(self):
        args = ["genuine",profile.CLIENT,profile.ENCODER,profile.SEPARATE_DEADLINES_POLICY,210,True,True,None]
        self.assertEqual(profile.select(*args), DISPATCH_REAL)
        self.assertEqual(profile.select("cover",*args[1:-1],Path("reference")), DISPATCH_COVER)
        self.assertNotIn(profile.CLIENT, {p.client for p in PROFILES})
        for index, change in enumerate(["other","wrong","wrong","wrong",0,False,False,Path("reference")]):
            changed=args.copy()
            changed[index]=change
            with self.assertRaises(ValueError):
                profile.select(*changed)

    def test_canonical_and_supervised_capture_pins_cannot_be_mixed(self):
        old=profile.candidate()
        supervised=profile.candidate(profile.SUPERVISED)
        for pins,other in ((old,supervised),(supervised,old)):
            args=[pins.client,pins.encoder,pins.policy]
            self.assertEqual(profile.select("cover",*args,210,True,True,Path("ref"),pins.name),DISPATCH_COVER)
            self.assertNotEqual(pins.image,other.image)
            self.assertNotEqual(pins.client,other.client)
            for i,alternate in enumerate((other.client,other.encoder,other.policy)):
                if alternate != args[i]:
                    mixed=args.copy()
                    mixed[i]=alternate
                    with self.assertRaises(ValueError):
                        profile.select("cover",*mixed,210,True,True,Path("ref"),pins.name)
        with self.assertRaisesRegex(ValueError,"explicit candidate role"):
            session.launch(None,None,None,candidate_profile=profile.SUPERVISED)

    def test_fixed_round_reference_is_bound_to_its_profile(self):
        from addressed_reference import REFERENCE, FIXED_ROUND_REFERENCE, reference_allowed
        name = profile.FIXED_ROUND_RECIPIENT
        self.assertEqual(profile.supervised_evidence(name)["reference"]["sha256"], FIXED_ROUND_REFERENCE)
        self.assertTrue(reference_allowed(FIXED_ROUND_REFERENCE, name))
        self.assertFalse(reference_allowed(REFERENCE, name))
        self.assertFalse(reference_allowed(FIXED_ROUND_REFERENCE, profile.SPECIALIZED_WORKER))
        self.assertFalse(reference_allowed(FIXED_ROUND_REFERENCE))

    def test_preloaded_recipient_binds_helper_and_prompt_format(self):
        from addressed_reference import FIXED_ROUND_REFERENCE, helper_input, reference_allowed
        selected = profile.PRELOADED_RECIPIENT
        old = profile.FIXED_ROUND_RECIPIENT
        pin = profile.supervised_evidence(selected)["reference"]["sha256"]
        self.assertTrue(reference_allowed(pin, selected))
        self.assertFalse(reference_allowed(pin, old))
        self.assertFalse(reference_allowed(FIXED_ROUND_REFERENCE, selected))
        self.assertEqual(profile.candidate(selected).image, profile.candidate(old).image)
        for prompt in (b"", b"hello", b"a"*64, b"a"*65):
            self.assertEqual(helper_input(prompt, old), prompt)
            record = helper_input(prompt, selected)
            self.assertEqual(len(record), 65)
            self.assertEqual(record[0], len(prompt))
            self.assertEqual(record[1:], prompt[:64].ljust(64, b"\0"))

    def test_exchange_enrolls_new_client_on_same_guest_and_bounds_private_input(self):
        from addressed_reference import private_input
        new = profile.candidate(profile.UNIFORM_EXCHANGE_RECIPIENT)
        old = profile.candidate(profile.UNIFORM_UNPACK_RECIPIENT)
        self.assertEqual((new.image, new.policy, new.encoder), (old.image, old.policy, old.encoder))
        self.assertNotEqual(new.client, old.client)
        with self.assertRaises(ValueError):
            profile.select("genuine", old.client, new.encoder, new.policy, 210, True, True, None, new.name)
        for prompt in (b"x"*66, b"\xff"):
            self.assertEqual(private_input(prompt, new.name), prompt[:65])
            with self.assertRaises(ValueError):
                private_input(prompt, old.name)

    def test_uniform_decode_requires_its_own_client(self):
        from addressed_reference import private_input
        previous = profile.candidate(profile.UNIFORM_EXCHANGE_RECIPIENT)
        current = profile.candidate(profile.UNIFORM_DECODE_RECIPIENT)
        self.assertEqual((previous.encoder,previous.policy,previous.image),
                         (current.encoder,current.policy,current.image))
        self.assertNotEqual(previous.client,current.client)
        with self.assertRaises(ValueError):
            profile.select("genuine",previous.client,current.encoder,current.policy,210,True,True,None,current.name)
        for raw in (b"",b"x"*66,b"\xff"):
            self.assertEqual(private_input(raw,current.name),raw[:65])

    def test_fixture_records_preserve_all_enrolled_inputs(self):
        from trusted_mailbox_epoch import FIXTURE_PROMPT_RECORDS
        self.assertEqual(FIXTURE_PROMPT_RECORDS.keys(), session.FIXTURE_CASES.keys())
        for name, (prompt, _) in session.FIXTURE_CASES.items():
            raw = prompt.encode()
            self.assertEqual(FIXTURE_PROMPT_RECORDS[name], bytes([min(len(raw),65)])+raw[:64].ljust(64,b"\0"))

    def test_balanced_gate_is_enrolled_only_with_its_profile(self):
        from unittest.mock import patch
        from addressed_reference import BALANCED_GATE, GATED_EXIT, check_exit_selection
        from genuine_frame_decoder import check_image
        path = Path("sidecar")
        for pin, current, other in ((BALANCED_GATE,profile.BALANCED_FRAME_RECIPIENT,profile.DIRECT_FRAME_RECIPIENT),
                                    (GATED_EXIT,profile.DIRECT_FRAME_RECIPIENT,profile.BALANCED_FRAME_RECIPIENT)):
            with patch("addressed_reference.digest", return_value=pin):
                for role in ("genuine","cover"):
                    reference = role=="cover"
                    self.assertEqual(check_exit_selection(path,current,role,reference,True),pin)
                    with self.assertRaises(ValueError):
                        check_exit_selection(path,other,role,reference,True)
                if pin == BALANCED_GATE:
                    with self.assertRaises(ValueError):
                        check_exit_selection(path,profile.COMMON_REFUSAL_RECIPIENT,"cover",True,True)
        with self.assertRaises(ValueError):
            check_image({"pid":1,"status":0}, BALANCED_GATE)
        with self.assertRaises(ValueError):
            check_image({"pid":1,"status":0,"image_sha256":BALANCED_GATE}, GATED_EXIT)

    def test_withheld_profiles_reject_swapped_clients(self):
        from itertools import permutations
        profiles = list(map(profile.candidate, profile.UNIFORM_DECODE_PROFILES))
        self.assertEqual(len({(p.encoder,p.policy,p.image) for p in profiles}),1)
        for expected, other in permutations(profiles,2):
            pair = {expected.name, other.name}
            shared = pair == {profile.JOINED_FRAMED_RECIPIENT, profile.POSTFORK_RECIPIENT} or pair <= set(profile.DIRECT_FRAME_PROFILES)
            self.assertEqual(expected.client == other.client, shared)
            for role in ("genuine", "cover"):
                args = (expected.encoder, expected.policy, 210, True, True, role == "cover", expected.name)
                profile.select(role, expected.client, *args)
                if shared:
                    profile.select(role, other.client, *args)
                else:
                    with self.assertRaises(ValueError):
                        profile.select(role, other.client, *args)

    def test_owner_encoder_pipe_is_one_fixed_record_for_uniform_decode(self):
        from contextlib import ExitStack
        import sys
        from trusted_mailbox_epoch import start_encoder, preloaded_record
        # A child captures the actual pipe contents under the normal encoder invocation.
        with tempfile.TemporaryDirectory() as work:
            reader = Path(work)/"encoder"
            reader.write_text(f"#!{sys.executable}\nimport sys\nsys.stdout.buffer.write(sys.stdin.buffer.read())\n")
            reader.chmod(0o700)
            for raw in (b"", b"x", b"x"*64, b"x"*65, b"x"*80, b"\xff"):
                for name in profile.UNIFORM_EXCHANGE_PROFILES:
                    with self.subTest(name=name,length=len(raw)), ExitStack() as resources:
                        child = start_encoder(resources,reader,lambda: raw,candidate_profile=name)
                        data, _ = child.communicate(timeout=10)
                        self.assertEqual(child.returncode, 0)
                        expected = preloaded_record(raw) if name in profile.UNIFORM_DECODE_PROFILES else raw[:65]
                        self.assertEqual(data, expected)

    def test_exchange_owner_compares_both_fixed_fields_for_every_complete_reply(self):
        import hmac
        from candidate_owner_handoff import exchange_decision
        for body, expected in ((bytes(1052), False), (b"V3Q1" + bytes(1048), True), (b"?" * 1052, None)):
            with self.subTest(expected=expected), patch("candidate_owner_handoff.compare_digest", wraps=hmac.compare_digest) as compare:
                if expected is None:
                    with self.assertRaises(ValueError):
                        exchange_decision(body)
                else:
                    self.assertIs(exchange_decision(body), expected)
                self.assertEqual([tuple(map(len, call.args)) for call in compare.call_args_list], [(4,4), (1052,1052)])
        with self.assertRaises(ValueError):
            exchange_decision(b"")

    def test_verified_recipient_requires_its_own_proof_binary(self):
        from addressed_reference import helper_input, reference_allowed
        selected = profile.VERIFIED_RECIPIENT
        verified = profile.supervised_evidence(selected)["reference"]["sha256"]
        previous = profile.supervised_evidence(profile.PRELOADED_RECIPIENT)["reference"]["sha256"]
        self.assertNotEqual(verified, previous)
        self.assertTrue(reference_allowed(verified, selected))
        self.assertFalse(reference_allowed(previous, selected))
        self.assertFalse(reference_allowed(verified, profile.PRELOADED_RECIPIENT))
        for prompt in (b"", b"\xff", b"x"*65):
            self.assertEqual(helper_input(prompt, selected), helper_input(prompt, profile.PRELOADED_RECIPIENT))

    def test_recipient_profiles_reject_each_others_artifacts(self):
        from addressed_reference import helper_input, reference_allowed
        profiles = [profile.candidate(name) for name in (
            profile.VERIFIED_RECIPIENT, profile.FIXED_POSITION_RECIPIENT, profile.UNIFORM_PUBLICATION_RECIPIENT)]
        prompt = b"<|im_end|>"
        for active in profiles:
            helper = profile.supervised_evidence(active.name)["reference"]["sha256"]
            self.assertTrue(reference_allowed(helper, active.name))
            for other in profiles:
                if active == other:
                    continue
                with self.subTest(active=active.name, other=other.name):
                    self.assertNotEqual(active.image, other.image)
                    self.assertEqual(helper_input(prompt, active.name), helper_input(prompt, other.name))
                    self.assertFalse(reference_allowed(helper, other.name))
                    pins = [active.client, active.encoder, active.policy]
                    for i, wrong in enumerate((other.client, other.encoder, other.policy)):
                        mixed = pins.copy()
                        mixed[i] = wrong
                        with self.assertRaises(ValueError):
                            profile.select("cover", *mixed, 210, True, True, Path("ref"), active.name)

    def test_uniform_qualification_uses_its_own_client_and_image(self):
        from addressed_reference import reference_allowed
        from itertools import combinations
        profiles = [profile.candidate(name) for name in (
            profile.UNIFORM_PUBLICATION_RECIPIENT, profile.UNIFORM_QUALIFICATION_RECIPIENT,
            profile.UNIFORM_UNPACK_RECIPIENT)]
        for old, new in combinations(profiles, 2):
            self.assertNotEqual(new.image, old.image)
            self.assertNotEqual(new.client, old.client)
            self.assertNotEqual(new.policy, old.policy)
            self.assertEqual(new.encoder, old.encoder)
            reference = profile.supervised_evidence(old.name)["reference"]["sha256"]
            self.assertTrue(reference_allowed(reference, new.name))
            for pins, other in ((old, new), (new, old)):
                for client, policy in ((other.client, pins.policy), (pins.client, other.policy)):
                    with self.assertRaises(ValueError):
                        profile.select("cover", client, pins.encoder, policy, 210, True, True, Path("ref"), pins.name)

    def test_public_lifetime_policy_binds_the_distinct_service(self):
        bounded = profile.candidate(profile.PUBLIC_LIFETIME)
        original = profile.candidate(profile.SUPERVISED)
        self.assertEqual((bounded.client, bounded.encoder), (original.client, original.encoder))
        self.assertNotEqual(bounded.image, original.image)
        self.assertNotEqual(bounded.policy, original.policy)
        for selected, other in ((bounded, original), (original, bounded)):
            args = (selected.client, selected.encoder, selected.policy, 210, True, True, None)
            self.assertEqual(profile.select("genuine", *args, selected.name), DISPATCH_REAL)
            with self.assertRaises(ValueError):
                profile.select("genuine", selected.client, selected.encoder, other.policy,
                               210, True, True, None, selected.name)

    def test_specialized_image_requires_its_own_policy(self):
        pins = profile.candidate(profile.SPECIALIZED_WORKER)
        for old in (profile.candidate(profile.PUBLIC_LIFETIME), profile.candidate(profile.SUPERVISED)):
            self.assertEqual((pins.client, pins.encoder), (old.client, old.encoder))
            self.assertNotEqual(pins.image, old.image)
            for role, addressed in (("genuine", None), ("cover", Path("ref"))):
                for selected, other in ((pins, old), (old, pins)):
                    with self.assertRaises(ValueError):
                        profile.select(role, selected.client, selected.encoder, other.policy,
                                       210, True, True, addressed, selected.name)
        self.assertEqual(profile.public_lifetime_seconds(pins.name), 300)

    def test_candidate_completion_requires_actual_transport_close(self):
        from addressed_reference import witness_close
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            out=root/"session"
            out.mkdir()
            (root/"checkpoint.timer.101").write_text("clone(flags=CLONE_THREAD) = 102\n")
            worker=root/"checkpoint.timer.102"
            worker.write_text("sendto(0x7, 0xbbb, 0x4, 0x4000, 0, 0) = 0x4\nclose(8) = 0\n")
            witness_close(101,out,time.monotonic_ns()+10_000_000,require_transport=True).join()
            self.assertFalse((out/"completed-response.json").exists())
            with worker.open("a") as trace:
                trace.write("close(7) = 0\nexit(0) = ?\n")
            witness_close(101,out,time.monotonic_ns()+100_000_000,require_transport=True).join()
            self.assertEqual(json.loads((out/"completed-response.json").read_bytes())["transport_fd"],7)

    def test_actual_executable_role_and_stdin_binding(self):
        with ExitStack() as stack:
            folder = Path(stack.enter_context(tempfile.TemporaryDirectory()))
            sleep = Path("/usr/bin/sleep")
            helper = stack.enter_context(sleep.open("rb"))
            digest = profile.digest(sleep)
            stack.enter_context(patch.multiple(profile, CLIENT=digest, ENCODER=digest))
            for role in ("genuine","cover"):
                ends = [stack.enter_context(s) for s in socket.socketpair()]
                child = stack.enter_context(subprocess.Popen([sleep,"60"], env=dict(V3_TRUSTED_CLIENT_ROLE=role,
                                                  EXTRA_PRIVATE_ENV="test-only-secret"),
                                                  stdin=ends[0] if role=="cover" else subprocess.PIPE))
                stack.callback(child.kill)
                with os.fdopen(os.pidfd_open(child.pid),"rb",buffering=0) as handle:
                    inode = os.fstat(handle.fileno()).st_ino
                observer = SimpleNamespace(client_pid=child.pid,enrolled_inode=inode,client_end=ends[0],
                                           deadline=time.monotonic_ns()+1_000_000_000)
                profile.record_enrollment(folder,child,observer,role,helper.fileno())
                raw=(folder/"candidate-enrollment.json").read_bytes()
                self.assertNotIn(b"test-only-secret",raw)
                self.assertEqual(json.loads(raw)["stdin_kind"], "socket" if role=="cover" else "pipe")
                with self.assertRaises(ValueError):
                    profile.record_enrollment(folder,child,observer,"cover" if role=="genuine" else "genuine",helper.fileno())
                if role=="cover":
                    observer.client_end=ends[1]
                    with self.assertRaises(ValueError):
                        profile.record_enrollment(folder,child,observer,role,helper.fileno())
                child.kill()

    def test_ordinary_weights_bind_source_is_resolved_host_file(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            packaged=root/"target/padded-successor-image/model.bf16"
            packaged.parent.mkdir(parents=True)
            packaged.write_bytes(b"packaged")
            self.assertEqual(profile.ordinary_weights(root),packaged)
            external=root/"other-mount/weights"
            external.parent.mkdir()
            external.write_bytes(b"installed")
            alias=root/".tools/qwen3/weights.bf16"
            alias.parent.mkdir(parents=True)
            alias.symlink_to(external)
            self.assertEqual(profile.ordinary_weights(root),external)

    def test_both_observer_programs_compile_and_construct_selected_supervisor(self):
        self.check_observer(None)
        self.check_observer(profile.SUPERVISED)

    def check_observer(self, selected):
        import builtins
        identity=profile.candidate(selected)
        pins = {"client":identity.client,"mailbox-encode":identity.encoder,"policy":identity.policy}
        with ExitStack() as stack:
            tmp = Path(stack.enter_context(tempfile.TemporaryDirectory()))
            stack.enter_context(patch.object(session.native, "sha", lambda p:pins[p.name]))
            stack.enter_context(patch("mailbox_placement.sealed_image", return_value=nullcontext(42)))
            stack.enter_context(patch.object(profile,"ordinary_weights",return_value=tmp/"model.bf16"))
            for role in ("genuine","cover"):
                def inspect_source(source, name, mode):
                    tree=ast.parse(source)
                    [gate] = [node.test for node in ast.walk(tree) if isinstance(node,ast.If)
                              and "child.returncode !=" in ast.unparse(node.test)]
                    validate=compile(ast.Expression(gate),name,"eval")
                    fixture_answer = "" if role=="cover" else "2 +"
                    for bit in (0,1):
                        expected=fixture_answer.encode() if bit else b""
                        for status,stdout,invalid in [(1-bit,expected,False),(bit,expected,True),(1-bit,b"x",True)]:
                            self.assertEqual(eval(validate,{},dict(child=SimpleNamespace(returncode=status),
                                                  stdout=stdout,fixture_answer=fixture_answer,report={"readiness":{"bit":bit}})),invalid)
                    return compile(tree,name,mode)
                def assemble(code, context):
                    builtins.exec(code, context)
                    self.assertIn("record_candidate",context["capture"].__code__.co_names)
                    def inspect(client,policy,port,out,*,client_sha256,launcher):
                        self.assertEqual(client_sha256,identity.client)
                        expected_case="hello" if role=="cover" else "boundary64"
                        self.assertEqual(context["fixture_prompt"],session.FIXTURE_CASES[expected_case][0])
                        self.assertEqual(context["fixture_answer"],"" if role=="cover" else "2 +")
                        signal=context["CheckpointObserver"](out/"notify",10)
                        stack.callback(signal.socket.close)
                        self.assertEqual(signal.env["V3_TRUSTED_CLIENT_ROLE"],role)
                        self.assertTrue(signal._kernel_notification_wait)
                        self.assertIsNotNone(signal._sender_exit_read_set)
                        if role=="cover":
                            self.assertIsInstance(signal,CandidateOwnerReference)
                            self.assertEqual(signal.candidate_profile,identity.name)
                            self.assertEqual(signal.encoder_fd,42)
                            for stream in (signal.client_end,signal.port,signal.forward_reader,signal.forward_writer):
                                stack.callback(stream.close)
                        else:
                            self.assertIsInstance(signal,DispatcherObserver)
                        raise Assembled()
                    context["capture"]=inspect
                out=tmp/role
                out.mkdir()
                with patch.object(session,"exec",assemble,create=True), patch.object(
                        session,"compile",inspect_source,create=True),self.assertRaises(Assembled):
                    session.observe(tmp/"client",tmp/"policy",3333,out,canonical_candidate_role=role,candidate_profile=selected,
                                    checkpoint_seconds=10,gate_publication=True,receipt_gated_output=True,
                                    addressed_reference=Path("reference") if role=="cover" else None)

    def check_preexisting_epoch_is_preserved(self, source, folder, role):
        from unittest.mock import Mock
        pool=folder/("pool-"+role)
        pool.mkdir()
        (pool/"nr_hugepages").write_text("12")
        source=source.replace("/sys/devices/system/node/node0/hugepages/hugepages-2048kB",str(pool))
        out=folder/("already-running-"+role)
        def describe(args,**unused):
            self.assertEqual(args,["sudo","-n","nitro-cli","describe-enclaves"])
            row=dict(EnclaveID="still-running",EnclaveName=profile.ENCLAVE_NAME)
            return subprocess.CompletedProcess(args,0,stdout=json.dumps([row]))
        guard=Mock()
        with patch.object(subprocess,"run",describe), patch.object(socket,"socket",return_value=guard), \
                patch("signal.signal"), patch("builtins.print"), patch.object(sys,"argv",["host.py",str(folder),str(out)]):
            with self.assertRaises(SystemExit) as end:
                exec(compile(source,"generated-host.py","exec"),{})
        self.assertEqual(end.exception.code,1)
        guard.bind.assert_called_once_with(b"\0"+profile.ENCLAVE_NAME.encode())
        report=json.loads((out/"result.json").read_bytes())
        self.assertEqual(report["error"],"another enclave is already present")
        self.assertEqual(report["remaining_enclaves"][0]["EnclaveID"],"still-running")

    def test_host_command_propagates_role_encoder_and_relay_before_launch(self):
        self.check_host_command(None)
        self.check_host_command(profile.SUPERVISED)
        self.check_host_command(profile.PUBLIC_LIFETIME)
        self.check_host_command(profile.SPECIALIZED_WORKER)

    def check_host_command(self, selected):
        from addressed_reference import REFERENCE, WEIGHTS
        identity=profile.candidate(selected)
        pins={"client":identity.client,"mailbox-encode":identity.encoder,"client-policy.json":identity.policy,
              "service.eif":identity.image,"relay":image_pins()["relay"],"reference":REFERENCE,"model.bf16":WEIGHTS}
        with ExitStack() as stack:
            folder=Path(stack.enter_context(tempfile.TemporaryDirectory()))
            stack.enter_context(patch.object(session.native,"sha",lambda path:pins[path.name]))
            stack.enter_context(patch.object(os,"uname",return_value=SimpleNamespace(machine="x86_64")))
            stack.enter_context(patch.object(profile,"ordinary_weights",return_value=folder/"model.bf16"))
            for name in pins:
                (folder/name).touch()
            campaign = None
            if selected == profile.SPECIALIZED_WORKER:
                from audit_campaign import initialize, attempt_id
                campaign = folder/"private-ledger"
                arm = dict(planned=1, alpha="1/40")
                initialize(campaign, dict(histories=[[]], left=arm, right=arm))
            for role in ("genuine","cover"):
                def inspect(command,**unused):
                    source=Path(command[2]).read_text()
                    tree=ast.parse(source)
                    compile(tree,"generated-host.py","exec")
                    self.assertNotIn("'fv-zdr-local-'+out.name",source)
                    self.assertIn(f"'--enclave-name',{profile.ENCLAVE_NAME!r}",source)
                    self.assertIn(f"row.get('EnclaveName')=={profile.ENCLAVE_NAME!r}",source)
                    self.assertIn("if enclave_id is None and launch_attempted:",source)
                    self.assertIn("candidate_guard.bind(",source)
                    watching = selected in (profile.PUBLIC_LIFETIME, profile.SPECIALIZED_WORKER)
                    self.assertIn("launch_attempted=True",source)
                    self.assertEqual("observe(enclaves,enclave_id," in source, watching)
                    if watching:
                        self.assertLess(source.index("observe(enclaves,enclave_id,"), source.index("stopped=nitro("))
                    self.assertIn("'--fixture-case','"+("hello" if role=="cover" else "boundary64")+"'",source)
                    self.assertEqual(str(folder/"model.bf16")+":/candidate-weights.bf16:ro" in source,role=="cover")
                    [passed]=[node.value for node in ast.walk(tree) if isinstance(node,ast.Assign)
                              and ast.unparse(node.targets[0])=="report['passed']" and isinstance(node.value, ast.BoolOp)]
                    test=compile(ast.Expression(passed),"generated-host.py","eval")
                    for bit in (0,1):
                        for status in (0,1,2):
                            self.assertEqual(eval(test,{},dict(report={"relay_exit":0},check={
                                "receipt_matches_observed_response":True,"readiness":{"bit":bit},
                                "client_exit":status})),status==1-bit)
                    self.assertIn(f"'--canonical-candidate-role','{role}'",source)
                    self.assertEqual("'--candidate-profile'," in source,selected is not None)
                    if selected:
                        self.assertIn(f"'--candidate-profile','{selected}'",source)
                    self.assertIn(str(folder/"mailbox-encode")+":/mailbox-encode:ro",source)
                    self.assertIn("'--kernel-notification-wait'",source)
                    self.assertIn(f"relay=Path('{folder}/relay')",source)
                    self.check_preexisting_epoch_is_preserved(source,folder,role)
                    if campaign is None:
                        raise Assembled()
                    self.assertNotIn(str(campaign),source)
                    self.assertNotIn(str(campaign),command)
                    (out/"session").mkdir(parents=True)
                    for file in ("result.json","session/summary.json","session/public-frames.bin"):
                        (out/file).write_bytes(b"host command fixture")
                options=dict(candidate_profile=selected,observe_enclave_departure=selected in (profile.PUBLIC_LIFETIME, profile.SPECIALIZED_WORKER),checkpoint_seconds=10,gate_publication=True,receipt_gated_output=True,
                             addressed_reference=folder/"reference" if role=="cover" else None)
                out = folder/("arbitrary-run-"+role)
                with ExitStack() as launch_stack:
                    launch_stack.enter_context(patch.object(subprocess,"run",inspect))
                    if campaign is None:
                        launch_stack.enter_context(self.assertRaises(Assembled))
                    else:
                        launch_stack.enter_context(patch("direct_joined_trace.extract",return_value={}))
                    session.launch(folder,folder/"client",out,canonical_candidate_role=role,
                                   candidate_relay=folder/"relay",campaign=campaign,**options)
                if campaign is not None:
                    self.assertEqual(attempt_id(campaign,out,candidate_role=role,candidate_profile=selected,
                                                require_completion=True), attempt_id(campaign,out))
                for name in (("service.eif","relay","model.bf16") if role=="cover" else ("service.eif","relay")):
                    with patch.dict(pins,{name:"other"}),patch.object(subprocess,"run") as launch:
                        with self.assertRaises(ValueError):
                            session.launch(folder,folder/"client",folder/("arbitrary-run-"+role),canonical_candidate_role=role,
                                           candidate_relay=folder/"relay",**options)
                        launch.assert_not_called()
