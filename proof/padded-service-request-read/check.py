"""Check the ARM64 Ready::serve request-read decision and gated response writes."""
import argparse
import importlib.util
import json
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
from loop import compare

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
spec=importlib.util.spec_from_file_location('padded_entropy',PROOF/'padded-entropy-provider/check.py')
arm=importlib.util.module_from_spec(spec)
spec.loader.exec_module(arm)
need,expect,sha=arm.need,arm.expect,arm.sha
READ='<vsock::VsockStream as alloc::io::read::Read>::read'
WRITE='<vsock::VsockStream as core::io::write::Write>::write'
STEP='confined_nitro::protocol::io_step'
CONVERT='<core::io::error::Error as core::convert::From<nix::errno::consts::Errno>>::from'

def unique(elf,prefix,contains=''):
    values=[name for name in elf.names if name.startswith(prefix) and contains in name]
    need(len(values)==1,(prefix,values))
    return values[0]

def guest(elf,clang,lld,qemu):
    with tempfile.TemporaryDirectory() as tmp:
        runner=arm.vectors.build_linked_runner(elf.path,Path(tmp),clang,lld,elf.layout,(HERE/'adapter.S').read_text(),sha(elf.path))
        for mode,n,want in [(0,11,0),(0,0,0),(1,0,1),(2,0,2),(3,0,255),(4,16425,0),(5,11,0)]:
            remote,local=socket.socketpair()
            with remote,local:
                remote.sendall(bytes([mode])+bytes(i%256 for i in range(n)));remote.shutdown(socket.SHUT_WR)
                result=subprocess.run([qemu,str(runner)],stdin=local,capture_output=True,timeout=15)
                need(result.returncode==0 and len(result.stdout)==8,('adapter',mode,n,result.stderr,result.returncode))
                tag,amount=struct.unpack('<II',result.stdout)
                need(tag==want and (mode not in (0,4) or amount==n) and (mode!=5 or amount==0),(mode,tag,amount))
                if mode==3:
                    local.close()
                    with remote.makefile('rb') as source:
                        need(source.read()==bytes([0,0,0,11])+b'public data','frame writer output')
    return 7

def check(service,solver,clang,lld,qemu):
    receipt=PROOF/'padded-arm64/evidence.json'
    provider=PROOF/'padded-entropy-provider/evidence.json'
    source=PROOF/'padded-server-read/evidence.json'
    native=PROOF/'padded-socket-request-stop/native-evidence.json'
    interleaved=PROOF/'padded-interleaved-starts/native-evidence.json'
    inputs=[receipt,provider,source,native,interleaved,HERE/'loop.py',HERE/'adapter.S',HERE/'check.py',PROOF/'padded-entropy-provider/check.py',
        ROOT/'tee/boundary/src/stream.rs',ROOT/'tee/nitro/src/protocol.rs',PROOF/'padded-arm64/service.in']
    for p in (receipt,provider,source,native,interleaved):
        for f,h in json.loads(p.read_bytes())['inputs_sha256'].items():need(sha(ROOT/f)==h,f)
    dev=json.loads(receipt.read_bytes())['artifacts']['nitro-service']
    need(service.stat().st_size==dev['bytes'] and sha(service)==dev['sha256'],'service candidate identity')
    need(sha(solver)==json.loads(provider.read_bytes())['solver_sha256'],'solver identity')
    elf=arm.Elf(service)
    start=unique(elf,'confined_nitro::protocol::serve_model::<')
    serve=unique(elf,'<confined_boundary::issued::Ready<','>>::serve::<')
    writer=unique(elf,'confined_boundary::effects::write_frame::<','VsockStream')
    confirm=unique(elf,'confined_boundary::receipt::confirm::<','VsockStream')
    handler=unique(elf,'<confined_producer::Producer<','Handler>::invoke')
    op=unique(elf,'confined_boundary::operations::open::<')
    send=unique(elf,'confined_boundary::operations::send::<')
    for label,sym in [('start',start),('serve',serve),('writer',writer),('vs_read',READ),('vs_write',WRITE),('io_step',STEP),('convert',CONVERT)]:
        elf.bind(label,sym)
    s=elf.ops('serve');pc=elf.images['serve'][0]
    start_calls=[off for off,(ins,arg) in elf.ops('start').items() if ins=='bl' and arg==f'#{pc:#x}']
    need(len(start_calls)==1,'routed service entry')
    elf.targets('serve',{0x11c:READ,0x120:STEP,0x204:op,0x284:handler,0x324:send,0x350:writer,0x3ac:confirm})
    elf.targets('vs_read',{0x18:'nix::sys::socket::recv',0x28:CONVERT})
    elf.targets('vs_write',{0x18:'nix::sys::socket::send',0x28:CONVERT})
    expect(s,0xd0,'ldr w8, [x24, #0x128]','add x9, x8, #0x21','cmp x20, x9','mov w9, #0xf001',
        'ccmp x8, x9, #2, eq',f'b.hs #{pc+0x1b4:#x}')
    expect(s,0xf8,'mov x22, xzr',f'b #{pc+0x110:#x}')
    expect(s,0x110,'add x1, x26, x22','sub x2, x20, x22','mov x0, x25')
    expect(s,0x1bc,'mov w20, #5','mov x0, x24')
    elf.targets('serve',{0x1c4:unique(elf,'core::ptr::drop_glue::<confined_boundary::noise_nk::Channel<')})
    expect(s,0x1c8,f'b #{pc+0x374:#x}')
    expect(s,0x374,'mov w0, w20','add sp, sp, #0x4f0','ldp x20, x19, [sp, #0x50]',
        'ldp x22, x21, [sp, #0x40]','ldp x24, x23, [sp, #0x30]','ldp x26, x25, [sp, #0x20]',
        'ldp x28, x27, [sp, #0x10]','ldp x29, x30, [sp], #0x60','ret')
    expect(s,0x1f0,'mov x3, x26','mov x4, x20')
    expect(s,0x330,f'bl #{elf.names[unique(elf,"core::ptr::drop_glue::<confined_boundary::noise_nk::Channel<")][0]:#x}',
        f'tbz w20, #0, #{pc+0x398:#x}','subs x2, x21, #4',f'b.lo #{pc+0x418:#x}')
    expect(s,0x344,'add x1, x23, #4','mov x3, x2','mov x0, x20')
    expect(s,0x354,'mov w8, #0xff','bics wzr, w8, w0',f'b.eq #{pc+0x3a0:#x}','mov w20, #1',f'b #{pc+0x3bc:#x}')
    expect(s,0x208,'cmp x0, #1',f'b.ne #{pc+0x368:#x}')
    # Explore every intraprocedural successor of the complete symbol. Calls
    # use their ordinary returning ABI. Each removed node/edge is a necessary
    # gate for every path to the downstream operation.
    def reachable(blocked=None,edge=None):
        seen=set();pending=[0]
        while pending:
            pos=pending.pop()
            if pos in seen or pos==blocked:continue
            seen.add(pos)
            op,arg=s[pos];nxt=[]
            if op=='b' or op.startswith('b.') or op in ('cbz','cbnz','tbz','tbnz'):
                target=int(arg.split('#')[-1],0)-pc
                if target in s:nxt.append(target)
            if op not in ('ret','br','b') and pos+4 in s:nxt.append(pos+4)
            need(op!='br','unclassified indirect branch on service path')
            pending.extend(x for x in nxt if (pos,x)!=edge)
        return seen
    all_ops={0x204,0x284,0x324,0x350,0x3ac}
    need(all_ops<=reachable(),'missing normal path')
    need(all_ops.isdisjoint(reachable(blocked=0x138)),'bypass full request before processing')
    need({0x284,0x324,0x350,0x3ac}.isdisjoint(reachable(edge=(0x20c,0x210))),'bypass authenticated open')
    need({0x350,0x3ac}.isdisjoint(reachable(edge=(0x334,0x338))),'bypass successful seal')
    need(0x3ac not in reachable(edge=(0x35c,0x3a0)),'bypass completed response write')
    w=elf.ops('writer');wp=elf.images['writer'][0]
    expect(w,0x38,'ldr x21, [x0]','mov x20, x1','mov x22, xzr','rev w8, w19','mov w23, #4',
        'sub x24, x29, #4','stur w8, [x29, #-4]',f'b #{wp+0x68:#x}')
    expect(w,0x68,'add x1, x24, x22','sub x2, x23, x22','mov x0, x21')
    expect(w,0x90,f'cbz x19, #{wp+0xd4:#x}','mov x22, xzr',f'b #{wp+0xac:#x}')
    expect(w,0xac,'add x1, x20, x22','sub x2, x19, x22','mov x0, x21')
    expect(w,0xd4,'mov w0, #0xff');expect(w,0xf0,'mov w0, #3')
    elf.targets('writer',{0x74:WRITE,0x78:STEP,0xb8:WRITE,0xbc:STEP})
    proved={};rejected=[]
    for name,ops,entry,post,repeat,done,stop,reg,length in [
        ('request',s,pc,0x124,0x110,0x138,0x1bc,'x20',16425),
        ('response_header',w,wp,0x7c,0x68,0x90,0xf0,'x23',4),
        ('response_ciphertext',w,wp,0xc0,0xac,0xd4,0xf0,'x19',61470)]:
        ok,count=compare(solver,ops,entry,post,repeat,done,stop,reg,length)
        need(ok=='unsat',(name,ok));proved[name]={'bytes':length,'decoded_transition_instructions':count}
        op0,operands=ops[post+4];need(op0=='cbz','EOF branch')
        bad,_=compare(solver,ops,entry,post,repeat,done,stop,reg,length,(post+4,'cbz',f'x1, #{entry+done:#x}'))
        need(bad=='sat','EOF mutation undetected');rejected.append(name+'_accept_zero_progress')
    cases=guest(elf,clang,lld,qemu)
    return dict(service_sha256=sha(service),solver_sha256=sha(solver),loops=proved,rejected_changes=rejected,
        linked_adapter_cases=cases,required_service_gates=['full read','authenticated open','successful seal','completed framed write before receipt'],request_example={'first_positive':11,'remaining':16414,'on_eof':'ShortRead',
        'on_remaining_positive':'enter processing'},symbols=elf.layout,
        inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in inputs})

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--service',type=Path,default=ROOT/'target/padded-arm64/nitro-service')
    p.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    p.add_argument('--clang',default='clang-19');p.add_argument('--qemu',default='qemu-aarch64')
    p.add_argument('--lld',default=str(ROOT/'.tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld'))
    args=p.parse_args();print(json.dumps(check(args.service,args.solver,args.clang,args.lld,args.qemu),sort_keys=True,indent=2))
