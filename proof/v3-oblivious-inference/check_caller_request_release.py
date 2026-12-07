"""Extend a proved sender state through availability of its 154-byte outer request."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_outer_request_setup import trace
from check_private_caller_read import LIBC, LIBC_PIN, read_trace
from check_private_caller_stdin import require
from triton import EXCEPTION, Instruction


def check(path, reserved):
    ready = not reserved
    root = Path(__file__).resolve().parent
    witness = json.loads((root / ("reserved-caller-read.json" if reserved else
                                  "ready-caller-read.json")).read_bytes())
    library = LIBC.read_bytes()
    require(sha256(library).hexdigest() == witness["libc_sha256"] == LIBC_PIN and
            sha256(path.read_bytes()).hexdigest() == witness["caller_sha256"],
            "sender or libc identity differs")
    traces = []
    def advance(m, raw, image, stream, ciphertext, first, valid):
        # Caller and libc have separate normalized address spaces. The sentinel
        # stands for the enrolled live send GOT binding in the read certificate.
        send = 0x71000000
        m.put(witness["readiness_send_got"], 8, send)
        pcs, sends = [], []
        pc = first
        while len(pcs) < 300:
            if pc == send:
                n = (4,154)[len(sends)]
                address = m.get("rsi")
                require(m.get("rdi") == 17 and m.get("rdx") == n and m.get("rcx") == 0x4000,
                        "unexpected outbound send arguments")
                valid(address,n,False)
                if sends:
                    require(address == ciphertext, "different ciphertext span")
                else:
                    require(m.fixed(m.mem(address,4)) == 0x9a000000, "different length prefix")
                frame_base = m.get("rsp")+64
                after, _, rows = read_trace(m, m.a.bv(frame_base,64), m.a.bv(address,64), n,
                                            library, witness["live_read"], sending=True, send_fd=17,
                                            send_width=n, frame_base=frame_base, tls_base=0x62000000)
                libc_pcs = [("libc",p) for p,_ in rows]
                # The receiving peer may see the last request byte before the
                # sending thread retires that syscall or returns to userspace.
                if sends:
                    pcs.extend(libc_pcs[:libc_pcs.index(("libc",witness["syscall_offset"]))])
                    traces.append(pcs)
                    return
                sends.append(n)
                pcs.extend(libc_pcs)
                pc = after
                continue
            require(0 <= pc < len(raw)-15, "unmodeled caller transfer")
            pcs.append(("caller",pc))
            ins=Instruction(pc,raw[pc:pc+15])
            m.setreg("rip",pc)
            require(m.cpu.processing(ins)==EXCEPTION.NO_FAULT, "unsupported outbound instruction")
            for write,cells in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
                for cell,_ in cells:
                    if cell.getLeaAst() is not None:
                        m.fixed(cell.getLeaAst())
                    valid(cell.getAddress(),cell.getSize(),write)
            pc=m.get("rip")
        raise ValueError("outbound request did not reach the second send")
    for stack in (8,24):
        for mask in range(16):
            trace(path,ready,stack_residue=stack,heap_mask=mask,reserved=reserved,at_write=advance)
    require(len(traces)==32 and all(t==traces[0] for t in traces),"placement-dependent release trace")
    seq=traces[0]
    return dict(caller_sha256=witness["caller_sha256"],first_tcp_write=seq[0][1],
                send_lengths=[4,154],prior_full_send_grant=4,
                through_before_body_syscall=len(seq),caller_instructions=sum(k=="caller" for k,_ in seq),
                libc_instructions=sum(k=="libc" for k,_ in seq),public_placements=len(traces),
                pc_sha256=sha256(json.dumps(seq,separators=(",",":")).encode()).hexdigest())


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("caller",type=Path)
    cli.add_argument("--reserved",action="store_true")
    a=cli.parse_args()
    print(json.dumps(check(a.caller,a.reserved),indent=2))
