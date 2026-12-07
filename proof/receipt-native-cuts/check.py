#!/usr/bin/env python3
"""Check the selected and revised ARM64 client receipt cuts, using the actual linked instructions."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from importlib.metadata import version
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = (HERE.parents[1] if (HERE.parents[1]/"proof/model-decoder").is_dir()
        else Path(os.environ.get("ZDR_ROOT", Path.cwd())).resolve())
DECODER = ROOT / "proof/model-decoder"
PRIOR = DECODER / "client_application_verdict_evidence.json"
LOCAL = ROOT / "proof/v2-arm64/local-receipt.json"
PINS = {PRIOR: "bb1dd507a57e50a743987d2200de329e055b74a5e1feae7bd358898537d14216",
        LOCAL: "436d4357e6195c734e6f06cb6f8de27d6bd4eead6d0bbec1f7392283b611fd32"}
ORIGINAL = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
REVISED = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
ELF_OFFSETS = {
    "first_flight_client.py": {
        '0x56D9BC': '0x56D9DC', '0x56D86C': '0x56D88C',
        '0x54453C': '0x544560', '0x544550': '0x544574', '0x544558': '0x54457C',
        '0x609368': '0x609388', '0x5F1630': '0x5F1650', '0x5F3DA8': '0x5F3DC8',
    },
    "machine.py": {'0x56D824:': '0x56D844:'},
    "client_application_verdict.py": {'SEND = 0x533B48': 'SEND = 0x533B6C'},
    "client_application_verdict_write.py": {},
}


def digest(data):
    return sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def stage(tmp):
    (tmp/'model-decoder').mkdir()
    (tmp/'offer-wire').mkdir()
    (tmp/'client-approval').symlink_to(ROOT/'proof/client-approval', target_is_directory=True)
    pins = {}
    for name, changes in ELF_OFFSETS.items():
        folder = 'offer-wire' if name == 'machine.py' else 'model-decoder'
        text = (ROOT/'proof'/folder/name).read_text()
        for old, new in changes.items():
            require(text.count(old) == 1, 'different verifier relocation ' + old)
            text = text.replace(old, new)
        (tmp/folder/name).write_text(text)
        pins[name] = digest(text.encode())
    return pins


def segment(elf, address, length):
    off = struct.unpack_from('<Q',elf,32)[0]
    stride,count = struct.unpack_from('<HH',elf,54)
    for i in range(count):
        kind,flags,start,base,_,size,_,_ = struct.unpack_from('<IIQQQQQQ',elf,off+i*stride)
        if kind == 1 and flags & 1 and base <= address <= address+length <= base+size:
            return elf[start+address-base:start+address-base+length]
    raise ValueError("missing executable segment at " + hex(address))


def callsites(binary, elf):
    symbols = {}
    for row in subprocess.check_output(['nm','-nSC',binary], text=True).splitlines():
        cols = row.split(maxsplit=3)
        if len(cols)==4 and cols[2] in ('t','T'):
            symbols[int(cols[0],16)] = (cols[3], int(cols[1],16))
    chain = [(0x38a354,'nitro_client::main',0x38aa98,0x389ff4,'confined_nitro::protocol::request::<'),
             (0x389ff4,'confined_nitro::protocol::request::<',0x38a104,0x383ef8,'confined_boundary::effects::request::<'),
             (0x383ef8,'confined_boundary::effects::request::<',0x384344,0x38efa4,'<confined_nitro::protocol::ReceiptHash as'),
             (0x383ef8,'confined_boundary::effects::request::<',0x384350,0x382964,'confined_boundary::effects::write_frame::<')]
    for start,cname,site,target,tname in chain:
        name,size = symbols[start]
        require(name.startswith(cname) and start <= site < start+size and symbols[target][0].startswith(tname),
                'different linked application caller or callee')
        ins = int.from_bytes(segment(elf,site,4),'little')
        displacement = (ins & ((1<<26)-1)) << 2
        if displacement & (1<<27):
            displacement -= 1<<28
        require(ins>>26 == 0b100101 and site+displacement==target, 'different direct call at '+hex(site))
    # Once the final body progress reaches the bound, the success return contains
    # only a constant and register restores. This is the complete sequence.
    tail = segment(elf,0x382a14,24)
    words = struct.unpack('<6I',tail)
    require(words==(0x52801fe0,0xa9434ff4,0xf9400bf7,0xa94257f6,0xa8c47bfd,0xd65f03c0),'different receipt success epilogue')
    return {'linked_calls':{hex(p):hex(t) for _,_,p,t,_ in chain},'success_epilogue_sha256':digest(tail),
            'epilogue_first_pc':'0x382a14','return_pc':'0x382a28','native_flush_syscalls':0}


def verify_case(job):
    root,elf_file,name,args = job
    sys.path.insert(0,str(root/'model-decoder'))
    import client_application_verdict as verdict
    import client_application_verdict_write as writer
    elf = elf_file.read_bytes()
    if name=='writer':
        import first_flight_client as machine

        class Observed(machine.FirstFlight):
            def until(self,*stops,**options):
                result=super().until(*stops,**options)
                if len(stops)==1 and stops[0] in machine.SVC.values():
                    require(not hasattr(self,'pending') and self.word('pc').evaluate()==stops[0],
                            'writer did not reach exactly its selected send trap')
                    self.pending=(stops[0],len(self.steps))
                return result

            def result(self):
                trap,position=self.pending
                # The inherited checker samples the single kernel return at
                # trap+4. Every other instruction was executed or decoded.
                for pc in self.steps:
                    word=int.from_bytes(self.static(pc,4,5),'little')
                    require(word & 0xffe0001f != 0xd4000001,'additional SVC in receipt path')
                return {**super().result(),'pending_trap_pc':hex(trap),
                        'instructions_to_pending':position,'other_svc_instructions':0}

        writer.FirstFlight=Observed
        phase,mode,event,callbacks=args
        result=writer.write_step(elf,phase,event,mode,callbacks)
    else:
        result=verdict.decision(elf,*args)
    require(result['obligations']>0 and set(result['unsat_batches'])=={'Z3','Bitwuzla'}
            and min(result['unsat_batches'].values())>0,'missing symbolic verification')
    return name,'/'.join(args),result


def capture_check(archive, record):
    # These are the relay observer's own recv/send calls. The earlier acquisition
    # independently validated the offer and checked client socket ownership.
    from importlib.util import spec_from_file_location, module_from_spec
    spec=spec_from_file_location('local_receipt', ROOT/'proof/v2-arm64/local_receipt.py')
    local=module_from_spec(spec)
    spec.loader.exec_module(local)
    raw=archive.read_bytes()
    require(digest(raw)==record['archive_sha256'],'different local acquisition')
    sample=json.loads(raw)
    names=[p['name'] for p in sample['phases']]
    require(names==list(local.observer.PHASE_NAMES),'different phase order')
    bodies=[bytes.fromhex(sample['payloads'][n]) for n in local.observer.PAYLOAD_FIELDS]
    frames=[{'phase':n,'direction':d,'wire_hex':(len(v).to_bytes(4,'big')+v).hex()}
            for n,d,v in zip(names,local.sessions.DIRECTIONS,bodies,strict=True)]
    actual=local.tcp.replay(sample['tcp'],frames)
    require(bodies[-1].hex()==digest(bodies[-2])==record['receipt_hex']
            and actual['total_calls']==record['observer_socket_returns']
            and sample['tcp']['calls_and_public_bytes_sha256']==record['calls_and_public_bytes_sha256'],'different receipt or return journal')
    return {'archive_sha256':digest(raw),'observer_socket_returns':actual['total_calls'],'receipt_phase':actual['phases'][-1]}


def run(original,revised,archive):
    for path,pin in PINS.items():
        require(digest(path.read_bytes())==pin,'different predecessor '+str(path))
    prior=json.loads(PRIOR.read_bytes())
    local=json.loads(LOCAL.read_bytes())
    for name,pin in {**prior['source_inputs_sha256'],**local['source_sha256']}.items():
        require(digest((ROOT/name).read_bytes())==pin,'different source '+name)
    a,b=original.read_bytes(),revised.read_bytes()
    require(digest(a)==prior['client_elf_sha256']==ORIGINAL and digest(b)==local['client_sha256']==REVISED,
            'different selected client identity')
    require(version('triton-library')==prior['triton'],'different Triton build')
    observed = capture_check(archive,local) if archive else None
    # Reuse the exact 32 positive transition families checked on the original.
    cases=list(prior['receipt_write_steps'])
    require(len(cases)==32,'different baseline case coverage')
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        transformed=stage(root)
        jobs=[(root,revised,'writer',case.split('/')) for case in cases]
        jobs.extend((root,revised,'accepted',[status]) for status in ('complete','status'))
        with ProcessPoolExecutor(max_workers=2) as workers:
            results=list(workers.map(verify_case,jobs))
    receipt={
        'schema':'selected-arm64-returned-receipt-cuts-v1',
        'original':{'elf_sha256':ORIGINAL,**callsites(original,a),'writer_proof_sha256':PINS[PRIOR]},
        'revised':{'elf_sha256':REVISED,**callsites(revised,b),
                   'writer_steps':{k:v for n,k,v in results if n=='writer'},
                   'accepted_application_paths':{k:v for n,k,v in results if n=='accepted'},
                   'trap_pc':{'noncancelled':'0x56d9dc','cancellation_disabled':'0x56d88c'}},
        'source_inputs_sha256':{str(p.relative_to(ROOT)):pin for p,pin in PINS.items()},
        'relocated_verifiers_sha256':transformed,'triton':prior['triton'],
        'software_cuts':{'header':'00000020','body_bytes':32,'positive':'advance by the returned count',
                         'EINTR':'retry the same suffix','zero_or_other_errno':'return I/O error',
                         'write_attempt':'sendto(fd, suffix, remaining, MSG_NOSIGNAL, NULL, 0)',
                         'after_complete_body':'unconditional local success, zero additional socket calls'},
    }
    if observed is not None:
        receipt['relay_capture']=observed
    return receipt


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('original',type=Path)
    parser.add_argument('revised',type=Path)
    parser.add_argument('--capture',type=Path,help='also replay the retained public application-session archive')
    args=parser.parse_args()
    print(json.dumps(run(args.original.resolve(),args.revised.resolve(),args.capture),sort_keys=True,indent=2))
