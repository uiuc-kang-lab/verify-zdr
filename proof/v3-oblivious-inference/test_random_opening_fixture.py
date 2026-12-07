from pathlib import Path
import socket
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch

from late_input_control import FLIGHTS, LateInput, MARKER, PROFILE
from private_completion_hardware import collect
from random_opening_fixture import ARMS, SELECTION, draw


class RandomOpening(unittest.TestCase):
    def test_both_bits_after_the_last_forwarded_flight(self):
        for bit, arm in enumerate(ARMS):
            with self.subTest(bit=bit):
                self.run_opening(bit, arm)

    def run_opening(self, bit, arm):
        a,b=socket.socketpair(socket.AF_UNIX,socket.SOCK_SEQPACKET)
        with a,b,patch("random_opening_fixture.randbits",return_value=bit) as coin:
            state=LateInput(a)
            report={"input_boundary":PROFILE}
            def mark(digest):
                coin.assert_not_called()
                self.assertNotIn("public_synthetic_fixture",report)
                report.update({MARKER:11,"public_opening_flights_sha256":digest})
                draw(report)
            records=[bytes([i])*65 for i in (61,93)]
            def read():
                self.assertEqual(report["public_synthetic_fixture"],arm)
                return records[ARMS.index(arm)]
            state.activate()
            self.assertEqual(b.recv(2),b"S")
            for flight in FLIGHTS[:-1]:
                state.forwarded(flight,b"x",mark,read)
                coin.assert_not_called()
            state.forwarded(FLIGHTS[-1],b"y",mark,read)
            coin.assert_called_once_with(1)
            self.assertEqual(report["public_fixture_selection"],SELECTION)
            self.assertEqual(b.recv(66),records[bit])
            self.assertEqual(b.recv(1),b"")
            with self.assertRaisesRegex(ValueError,"already selected"):
                draw(report)
            coin.assert_called_once_with(1)

    def test_native_record_selection_requires_no_files_after_preparation(self):
        from hashlib import sha256
        from tempfile import TemporaryDirectory
        from prepared_fixture_records import IMAGE, PreparedFixtures
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            fixture=[bytes(range(65)),bytes(reversed(range(65)))]
            for name, record in zip(ARMS,fixture):
                (root/name).mkdir()
                (root/name/"private.record").write_bytes(record)
            selectors=[PreparedFixtures(root) for _ in fixture]
            obj=root/"select.o"
            binary=root/"select.so"
            subprocess.run(["as","--64",IMAGE.with_name("fixture_select.S"),"-o",obj],check=True)
            subprocess.run(["ld","-shared","-s","--build-id=none","-z","noexecstack","-o",binary,obj],check=True)
            self.assertEqual(binary.read_bytes(),IMAGE.read_bytes())
        for bit,record in enumerate(fixture):
            report={"input_boundary":PROFILE,MARKER:1,"public_opening_flights_sha256":"hash"}
            prepared=selectors[bit]
            with patch("random_opening_fixture.randbits",return_value=bit), prepared.report_after(report):
                self.assertEqual(prepared.open(report),record)
                self.assertNotIn("public_synthetic_fixture",report)
                self.assertNotIn("public_input_sha256",report)
                with self.assertRaisesRegex(ValueError,"already selected"):
                    prepared.open(report)
            self.assertEqual(report["public_synthetic_fixture"],ARMS[bit])
            self.assertEqual(report["public_input_sha256"],sha256(record).hexdigest())

    def test_deferred_report_on_failed_actions(self):
        from prepared_fixture_records import PreparedFixtures
        from blind_opening_trials import reporting
        from prepared_fixture_records import PIN,PROFILE as PREP, REPORT_PROFILE
        root=Path(__file__).with_name("native-gate-fixture")
        for failure in ("draw","select","submit"):
            prepared=PreparedFixtures(root)
            report={"input_boundary":PROFILE,MARKER:1,"public_opening_flights_sha256":"hash",
                    "public_fixture_record_preparation":PREP,"public_fixture_reporting":REPORT_PROFILE,
                    "public_fixture_selector_sha256":PIN,"public_fixture_draw_preparation":"loaded-before-provision-v1"}
            error=RuntimeError(failure)
            if failure=="select":
                prepared.select=Mock(side_effect=error)
            with self.subTest(failure=failure), self.assertRaisesRegex(RuntimeError,failure):
                with prepared.report_after(report), patch("random_opening_fixture.randbits",return_value=1,
                                                         side_effect=error if failure=="draw" else None):
                    prepared.open(report)
                    raise error
            self.assertEqual("public_synthetic_fixture" in report,failure!="draw")
            self.assertEqual("public_input_sha256" in report,failure=="submit")
            reporting(report,True)
            for change in ({"public_fixture_reporting":"other"},{"public_input_sha256":"bad"},
                           {"public_fixture_selector_sha256":"bad"}):
                with self.assertRaises(ValueError):
                    reporting(dict(report,**change),True)
        reporting({},False)
        with self.assertRaises(ValueError):
            reporting({},True)

    def test_early_draw_and_failed_opening_leave_arm_undrawn(self):
        with patch("random_opening_fixture.randbits") as coin:
            for report in ({},{"input_boundary":PROFILE},{MARKER:5,"input_boundary":PROFILE}):
                with self.assertRaisesRegex(ValueError,"completed input-opening"):
                    draw(report)
            a,b=socket.socketpair(socket.AF_UNIX,socket.SOCK_SEQPACKET)
            with a,b:
                state=LateInput(a)
                mark=Mock(side_effect=RuntimeError("marker failed"))
                read=Mock(side_effect=lambda:draw({}))
                state.activate()
                with self.assertRaisesRegex(ValueError,"order"):
                    state.forwarded("second",b"",mark,read)
                for flight in FLIGHTS[:-1]:
                    state.forwarded(flight,b"",mark,read)
                with self.assertRaisesRegex(RuntimeError,"marker failed"):
                    state.forwarded(FLIGHTS[-1],b"",mark,read)
                read.assert_not_called()
            coin.assert_not_called()

    def test_cli_forbids_preselection_and_old_modes_are_explicit(self):
        script=Path(__file__).with_name("private_completion_hardware.py")
        argv=[sys.executable,"-B",str(script),"collect","s","g","c","o","--extra-cpus","29,61"]
        for choices in ([],["--fixture","refused","--random-fixture-at-opening"]):
            run=subprocess.run(argv+choices,capture_output=True,text=True)
            self.assertEqual(run.returncode,2)
        with patch("private_completion_hardware.pins") as pins:
            with self.assertRaisesRegex(ValueError,"preselected arm"):
                collect(None,None,None,None,[], "admitted",random_fixture_at_opening=True)
            pins.assert_not_called()

    def test_low_level_collector_rejects_early_or_preselected_draw(self):
        from hashlib import sha256
        from tempfile import TemporaryDirectory
        from private_ingress_hardware import CLIENT,collect_profile
        identity={"components":{"/usr/bin/v3-recipient-origin":{"sha256":"origin"},
                                "/opt/v3/nitro-framed-client":{"sha256":CLIENT}}}
        with TemporaryDirectory() as tmp,patch("random_opening_fixture.randbits") as coin:
            path=Path(tmp)/"public-test-caller"
            path.write_bytes(b"test")
            for late,arm in ((False,None),(True,"refused")):
                with self.assertRaisesRegex(ValueError,"late opening without a preselected arm"):
                    collect_profile(None,None,path,[],arm,Path(tmp),identity,sha256(b"test").hexdigest(),
                                    "origin",[],input_after_handshake=late,random_fixture_at_opening=True)
            coin.assert_not_called()

    def test_random_mode_implies_late_handshake_and_counter_enrollment(self):
        with patch("private_completion_hardware.collect_profile") as collector:
            collect(None,None,None,None,[],None,random_fixture_at_opening=True)
            args,opts=collector.call_args
            self.assertIsNone(args[4])
            for key in ("input_after_handshake","count_detached","prepared_caller","input_at_proxy","receipt_cuts",
                        "response_prefix_cut","random_fixture_at_opening"):
                self.assertTrue(opts[key],key)


if __name__=="__main__":
    unittest.main()
