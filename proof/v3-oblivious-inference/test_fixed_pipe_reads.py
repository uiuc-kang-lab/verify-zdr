import ast
import copy
from contextlib import ExitStack
import json
import os
from pathlib import Path
import signal
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

from fixed_pipe_reads import DEMANDS, IMAGE, DeferredReads, capture, check_trace, collect_stream, load, replay_report


def closed_pipe(data,count=True,deadline=None):
    read,write=os.pipe()
    with os.fdopen(read,"rb",buffering=0) as reader:
        with os.fdopen(write,"wb",buffering=0) as writer:
            writer.write(data)
        report={}
        body=collect_stream(reader,time.monotonic()+2 if deadline is None else deadline,report,count)
        return body,report


class FixedPipeReads(unittest.TestCase):
    def test_all_atomic_widths(self):
        for n in range(1025):
            data=bytes((x%251 for x in range(n)))
            result,report=closed_pipe(data,n%2==0)
            self.assertEqual(result,data)
            self.assertEqual(replay_report(report),data)
            physical=report["fixed_pipe_physical_reads"]
            self.assertEqual([s["demand"] for s in physical],list(DEMANDS))
            lengths=[len(bytes.fromhex(row["data"])) for row in physical]
            self.assertEqual(len(report["private_output_reads"]),lengths.index(0)+1)
            self.assertEqual(sum(lengths),n)

    def test_expired_and_shutdown(self):
        self.assertEqual(closed_pipe(b"x",True,deadline=0)[0],b"x")
        read,write=os.pipe()
        with os.fdopen(read,"rb",buffering=0) as reader, os.fdopen(write,"wb",buffering=0) as writer:
            writer.write(b"x")
            fixed=DeferredReads(True)
            with self.assertRaises(TimeoutError):
                fixed.take(reader,time.monotonic()+0.01)
            with self.assertRaisesRegex(ValueError,"unavailable"):
                fixed.finish({})
            with self.assertRaisesRegex(ValueError,"already consumed"):
                fixed.take(reader,time.monotonic()+1)
        with self.assertRaises(ValueError):
            closed_pipe(b"x"*1025)

    def test_sigchld_is_blocked_only_inside_call_and_mask_is_restored(self):
        read,write=os.pipe()
        with os.fdopen(read,"rb",buffering=0) as file, os.fdopen(write,"wb",buffering=0):
            initial=signal.pthread_sigmask(signal.SIG_BLOCK,set())
            try:
                for already_masked in (False,True):
                    before=(initial|{signal.SIGCHLD,signal.SIGUSR2}) if already_masked else ((initial|{signal.SIGUSR2})-{signal.SIGCHLD})
                    signal.pthread_sigmask(signal.SIG_SETMASK,before)
                    for fail in (False,True):
                        fixed=DeferredReads(True)
                        def inspect(*_):
                            self.assertEqual(signal.pthread_sigmask(signal.SIG_BLOCK,set()),before|{signal.SIGCHLD})
                            if fail:
                                raise RuntimeError("injected adapter failure")
                            return 0
                        fixed.fn=inspect
                        if fail:
                            with self.assertRaisesRegex(RuntimeError,"injected"):
                                fixed.take(file,time.monotonic()+1)
                        else:
                            fixed.take(file,time.monotonic()+1)
                        self.assertEqual(signal.pthread_sigmask(signal.SIG_BLOCK,set()),before)
            finally:
                signal.pthread_sigmask(signal.SIG_SETMASK,initial)

    def test_signalled_poll_reuses_deadline(self):
        load()
        read,write=os.pipe()
        stop=threading.Event()
        def close_pipe():
            stop.wait(.12)
            os.close(write)
        thread=threading.Thread(target=close_pipe)
        thread.start()
        old=signal.signal(signal.SIGALRM,lambda *_:None)
        try:
            with os.fdopen(read,"rb",buffering=0) as reader:
                signal.setitimer(signal.ITIMER_REAL,.01,.01)
                slots=capture(reader,time.monotonic()+1,True)
                self.assertGreater(slots[0].poll_eintr,0)
                self.assertEqual([s.used for s in slots],[0]*4)
        finally:
            signal.setitimer(signal.ITIMER_REAL,0)
            signal.signal(signal.SIGALRM,old)
            stop.set()
            thread.join()

    def test_reject_inconsistent_physical_and_logical_histories(self):
        _,base=closed_pipe(b"x")
        for field,value in (("data","01"),("poll_mask",1),("queued_before_wait",1),
                            ("demand",1),("end_ns",0),("poll_eintr",-1)):
            with self.subTest(field=field):
                report=copy.deepcopy(base)
                report["fixed_pipe_physical_reads"][-1][field]=value
                with self.assertRaises(ValueError):
                    replay_report(report)
        report=copy.deepcopy(base)
        report["private_output_reads"]=report["private_output_reads"][:1]
        with self.assertRaises(ValueError):
            replay_report(report)
        _,report=closed_pipe(b"abcdef",False)
        # A second short positive read cannot precede the third positive
        # return from a single atomic write to an exclusively consumed pipe.
        report["fixed_pipe_physical_reads"][1]["data"]="62"
        with self.assertRaises(ValueError):
            replay_report(report)

    @unittest.skipUnless(shutil.which("strace"),"requires a local strace binary")
    def test_trace_checks_four_kernel_reads_and_clocks(self):
        # Trace only the child process created for this smoke test.
        with tempfile.TemporaryDirectory() as tmp:
            trace=Path(tmp)/"trace"
            for n in (0,3,8):
                code=("import json\nfrom test_fixed_pipe_reads import closed_pipe\n"
                      f"print(json.dumps(closed_pipe(bytes({n}))[1]))")
                run=subprocess.run(["strace","-qq","-e","trace=read,ioctl,poll,clock_gettime","-e","raw=read",
                                    "-o",trace,sys.executable,"-B","-c",code],
                                   cwd=IMAGE.parent,check=True,capture_output=True,text=True)
                report=json.loads(run.stdout)
                lines=trace.read_text().splitlines()
                self.assertEqual(check_trace(report,lines)["physical_read_calls"],4)
                prefix=f"read({report['fixed_pipe_binding']['fd']:#x}, {report['fixed_pipe_binding']['slot_base']+3360:#x},"
                changed=[line for line in lines if not line.startswith(prefix)]
                with self.assertRaises(ValueError):
                    check_trace(report,changed)

    def test_v8_formatter_follows_all_capture_contexts(self):
        import canonical_candidate_profile as profiles
        import fixed_pipe_reads
        import session
        class Reached(Exception):
            pass
        identity=profiles.candidate(profiles.FIXED_READER_RECIPIENT)
        digest={"client":identity.client,"mailbox-encode":identity.encoder,"policy":identity.policy}
        original=fixed_pipe_reads.defer_formatting
        def inspect(source,role):
            src=original(source,role)
            tree=ast.parse(src)
            compile(tree,"generated-reader-observer","exec")
            capture_fn,=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=="capture"]
            key="fixed_reader.finish" if role=="genuine" else "signal.finish_fixed_reads"
            finish,=[stmt for stmt in capture_fn.body if key in ast.unparse(stmt)]
            self.assertTrue(all(ctx.end_lineno<finish.lineno for ctx in ast.walk(capture_fn) if isinstance(ctx,ast.With)))
            raise Reached
        for role in ("genuine","cover"):
            with ExitStack() as scope:
                scope.enter_context(patch.object(sys,"path",[str(session.BASE),*sys.path]))
                scope.enter_context(patch.object(session.native,"sha",lambda q:digest[q.name]))
                scope.enter_context(patch("addressed_reference.check_exit_selection",return_value="gate"))
                scope.enter_context(patch.object(fixed_pipe_reads,"defer_formatting",inspect))
                with self.assertRaises(Reached):
                    session.observe(Path("/tmp/client"),Path("/tmp/policy"),3333,Path("/tmp/result"),
                                    canonical_candidate_role=role,candidate_profile=profiles.FIXED_READER_RECIPIENT,
                                    checkpoint_seconds=10,gate_publication=True,receipt_gated_output=True,
                                    addressed_reference=Path("reference") if role=="cover" else None,
                                    addressed_exit_helper=Path("/tmp/gate"))

    def test_sealed_libraries_in_both_load_orders(self):
        preamble="from fixed_pipe_reads import DeferredReads; from native_closed_stage import NativeClosedStage; "
        for calls in ("NativeClosedStage(); DeferredReads(False)","DeferredReads(False); NativeClosedStage()"):
            subprocess.run([sys.executable,"-B","-c",preamble+calls],cwd=IMAGE.parent,check=True)

    def test_rebuild_sections(self):
        with tempfile.TemporaryDirectory() as raw:
            tmp=Path(raw)
            obj,elf=tmp/"read.o",tmp/"read.so"
            subprocess.run(["as","--64",IMAGE.with_name("fixed_pipe_reads.S"),"-o",obj],check=True)
            subprocess.run(["ld","-shared","-z","noexecstack","--build-id=none","-s","-o",elf,obj],check=True)
            for section in (".text",".rodata"):
                def dump(binary,name):
                    data=tmp/name
                    subprocess.run(["objcopy","--dump-section",f"{section}={data}",binary,tmp/(name+".elf")],check=True)
                    return data.read_bytes()
                self.assertEqual(dump(IMAGE,"candidate"),dump(elf,"rebuilt"))


if __name__=="__main__":
    unittest.main()
