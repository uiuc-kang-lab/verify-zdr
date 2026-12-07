import ast
import ctypes
import os
import subprocess
import sys
import unittest

from check_native_stage_ffi import WRAPPERS, check_source, check_sources, check_types, method
from native_closed_stage import NativeClosedStage
from staged_dispatch import StagedDispatch


class RecordingCalls:
    def __init__(self,library):
        self.log = []
        for name,slot in (("stage_read",1),("stage_forbidden",0),("stage_write",1)):
            setattr(self,name,self.record(getattr(library,name),name,slot))

    def record(self,call,name,slot):
        def invoke(*args):
            words = list(args)
            words[slot] = ctypes.cast(words[slot],ctypes.c_void_p).value
            self.log.append((name,*words))
            status = call(*args)
            self.log.append(("return",status))
            return status
        return invoke


class StageFFITest(unittest.TestCase):
    def test_normal_wrapper_opcodes_and_actual_ctypes_arguments(self):
        stage = NativeClosedStage()
        check_types(stage)
        stage.library = RecordingCalls(stage.library)
        methods = {getattr(NativeClosedStage,name).__code__:name for name in WRAPPERS}
        signatures = {}
        address = ctypes.addressof(stage.state)
        with open(os.devnull,"wb",buffering=0) as sink:
            for n in range(1025):
                for receipt in (0,1):
                    source,writer = os.pipe()
                    data = bytes([n % 251])*n
                    try:
                        self.assertEqual(os.write(writer,data),n)
                    finally:
                        os.close(writer)
                    opcodes = []
                    def trace(frame,event,arg):
                        if frame.f_code not in methods:
                            return None
                        frame.f_trace_opcodes = True
                        if event=="opcode":
                            opcodes.append((methods[frame.f_code],frame.f_lasti))
                        return trace
                    stage.library.log.clear()
                    previous = sys.gettrace()
                    try:
                        sys.settrace(trace)
                        stage.read(source)
                        rejected = stage.forbidden(bytes([receipt]))
                        if not rejected:
                            released = stage.publish(sink.fileno())
                    finally:
                        sys.settrace(previous)
                        os.close(source)
                    outcome = bool(n and not receipt)
                    self.assertEqual(bool(rejected),outcome)
                    expected = [("stage_read",source,address),("return",0),
                                ("stage_forbidden",address,receipt),("return",int(outcome))]
                    if not outcome:
                        expected.extend((("stage_write",sink.fileno(),address),("return",0)))
                        self.assertEqual(released,n)
                    self.assertEqual(stage.library.log,expected)
                    self.assertTrue(opcodes)
                    self.assertEqual(opcodes,signatures.setdefault(outcome,opcodes))

    def test_return_conversion_is_checked(self):
        stage=NativeClosedStage()
        read=stage.library.stage_read
        original=read.restype
        try:
            read.restype=ctypes.c_uint
            with self.assertRaisesRegex(ValueError,"different ctypes"):
                check_types(stage)
        finally:
            read.restype=original

    def test_projected_dispatch_and_width_controls(self):
        check_source()
        variants = (
            ("read","self.library.stage_read(fd, self.pointer)","self.library.stage_read(self.state.used, self.pointer)"),
            ("forbidden","bit[0]","self.state.used"),
            ("publish","if self.library.stage_write", "n = self.state.used\n    if self.library.stage_write"),
            ("dispatch","self.native_stage.read(self.raw_source.fileno())",
             "self.native_stage.read(self.raw_source.fileno())\n            if self.native_stage.state.used:\n                return"),
        )
        for where,old,new in variants:
            with self.subTest(where=where):
                wrappers={name:method(getattr(NativeClosedStage,name)) for name in WRAPPERS}
                dispatch=method(StagedDispatch.publish)
                code=ast.unparse(dispatch if where=="dispatch" else wrappers[where])
                self.assertIn(old,code)
                mutant=ast.parse(code.replace(old,new)).body[0]
                if where=="dispatch":
                    dispatch=mutant
                else:
                    wrappers[where]=mutant
                with self.assertRaisesRegex(ValueError,"different native stage"):
                    check_sources(wrappers,dispatch)

    def test_marshalling_with_inaccessible_payload_pages(self):
        # Keep an unexpected payload access from terminating the test runner.
        run=subprocess.run([sys.executable,"-B",__file__,"protected"],capture_output=True)
        self.assertEqual(run.returncode,0,run.stderr.decode(errors="replace"))


def protected():
    import mmap
    import resource
    from native_closed_stage import State
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    stage=NativeClosedStage()
    with mmap.mmap(-1,2*mmap.PAGESIZE) as pages:
        base=ctypes.addressof(ctypes.c_char.from_buffer(pages))
        p=base+mmap.PAGESIZE-State.used.offset
        stage.state=State.from_address(p)
        stage.pointer=ctypes.pointer(stage.state)
        protect=ctypes.CDLL(None,use_errno=True).mprotect
        protect.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.c_int]
        if protect(base,mmap.PAGESIZE,0)!=0:
            raise OSError(ctypes.get_errno(),"mprotect")
        # The first page contains the whole payload and EOF byte. The width
        # is on the second page. Empty input and /dev/null touch no payload.
        with open(os.devnull,"rb",buffering=0) as source, open(os.devnull,"wb",buffering=0) as sink:
            stage.read(source.fileno())
            for n in (0,1,256,1024):
                stage.state.used=n
                if stage.forbidden(b"\1")!=0 or stage.forbidden(b"\0")!=int(n!=0):
                    raise ValueError("different guarded stage gate")
                if stage.publish(sink.fileno())!=n:
                    raise ValueError("different guarded stage write")
            reader,writer=os.pipe()
            try:
                stage.state.used=0
                if stage.publish(writer)!=0:
                    raise ValueError("empty pipe write accessed guarded source")
                stage.state.used=1
                if stage.library.stage_write(writer,stage.pointer)!=1:
                    raise ValueError("kernel accepted inaccessible payload")
                os.write(writer,b"x")
                if stage.library.stage_read(reader,stage.pointer)!=-1:
                    raise ValueError("kernel wrote a byte into inaccessible payload")
            finally:
                os.close(reader)
                os.close(writer)
            if protect(base+mmap.PAGESIZE,mmap.PAGESIZE,0)!=0:
                raise OSError(ctypes.get_errno(),"mprotect")
            if stage.library.stage_read(-1,stage.pointer)!=-1:
                raise ValueError("different read error on inaccessible state")


if __name__=="__main__":
    if sys.argv[1:]==["protected"]:
        protected()
    else:
        unittest.main()
