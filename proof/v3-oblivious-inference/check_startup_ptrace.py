"""Check the enrolled x86 guest kernel's tracing dispatch before a live census."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from build_recipient_origin_eif import bootstrap
from canonical_candidate_profile import FIXED_READER_RECIPIENT, candidate
from check_guest_perf_dispatch import dispatch, require
from check_guest_sleep_remainder import enrolled_elf, text_symbol
from check_packet_clock_kernel import instructions


def check(service):
    packed=bootstrap(service,candidate(FIXED_READER_RECIPIENT).image)[1][0][1]
    with tempfile.TemporaryDirectory() as directory:
        image=Path(directory)/"bzImage"
        image.write_bytes(packed)
        elf=enrolled_elf(image)
        image=Path(directory)/"vmlinux"
        image.write_bytes(elf)
        switch=text_symbol(elf,34,"x64_sys_call")
        ptrace=text_symbol(elf,5929,"__x64_sys_ptrace")
        trace_me=text_symbol(elf,5911,"ptrace_traceme")
        info=text_symbol(elf,5899,"ptrace_get_syscall_info")
        require(dispatch(image,switch,101)==ptrace,"ptrace syscall missing")
        require(instructions(image,ptrace+0x21,ptrace+0x2a)==[
            "test %r15,%r15",f"je {ptrace+0xd5:#x}"],"different TRACEME branch")
        require(instructions(image,ptrace+0xd5,ptrace+0xda)==[f"call {trace_me:#x}"],"missing TRACEME")
        require(instructions(image,0xffffffff8109116c,0xffffffff81091179)==[
            "cmp $0x420e,%rsi","je 0xffffffff8109143e"],"different PTRACE_GET_SYSCALL_INFO operation")
        block=instructions(image,0xffffffff8109143e,0xffffffff8109144c)
        require(block[-1]==f"call {info:#x}","missing syscall information handler")
    return {"kernel":sha256(packed).hexdigest(),"vmlinux":sha256(elf).hexdigest(),"ptrace":hex(ptrace),
            "traceme":hex(trace_me),"get_syscall_info":hex(info)}


if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("service",type=Path)
    print(json.dumps(check(args.parse_args().service),indent=2))
