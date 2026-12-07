"""Rebind both ARM64 seed consumers and their distinct provider progress rules."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from unittest.mock import patch

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
OLD=HERE.parent/'client-entropy'
sys.path.insert(0,str(OLD))
import check_rng as rng
import check_sampling as sample
import vectors

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def need(b,why):
    if not b:raise ValueError(why)

def read_symbols(path,demangle):
    rows={}
    for line in subprocess.check_output(['nm','-nS'+('C' if demangle else ''),path],text=True).splitlines():
        row=line.split(maxsplit=3)
        if len(row)==4:rows.setdefault(row[3],(int(row[0],16),int(row[1],16)))
    return rows

class Elf:
    def __init__(self,path):
        self.path=path
        self.data=path.read_bytes()
        self.symbols=read_symbols(path,False)
        self.names=read_symbols(path,True)
        self.layout={}
        self.images={}

    def bind(self,label,name):
        pc,n=(self.names if name in self.names else self.symbols)[name]
        matches=[s for s,v in self.symbols.items() if v==(pc,n)]
        need(len(matches)==1,name)
        raw=rng.integration.native.elf._linked_data(self.data,pc,n,5)
        self.layout[label]=dict(symbol=matches[0],pc=hex(pc),bytes=n,sha256=hashlib.sha256(raw).hexdigest())
        self.images[label]=(pc,raw)

    def ops(self,label):
        pc,code=self.images[label]
        return {inst.address-pc:(inst.mnemonic,inst.op_str) for inst in Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN).disasm(code,pc)}

    def table(self,pc,n):
        return struct.unpack('<'+'Q'*n,rng.integration.native.elf._linked_data(self.data,pc,8*n,6,relro=True))

    def targets(self,label,calls):
        pc,_=self.images[label]
        for off,name in calls.items():
            rng.bl(self.images[label],pc+off,self.names[name][0])

SECRET='<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::generate'
RNG='<snow::resolvers::default::OsRng as snow::types::Random>::try_fill_bytes'
RESOLVER='<snow::resolvers::default::DefaultResolver as snow::resolvers::CryptoResolver>::resolve_rng'
NSM='<confined_nitro::nsm::Nsm as snow::types::Random>::try_fill_bytes'
NSM_RESOLVER='<confined_nitro::nsm::NsmResolver as snow::resolvers::CryptoResolver>::resolve_rng'
CHALLENGE='<confined_tee::channel::ClientStart>::new'

def expect(ops,off,*ins):
    for i,op in enumerate(ins):
        mnemonic,args=ops[off+4*i]
        need((mnemonic+' '+args).strip()==op,f'{off+4*i:#x}: expected {op}, got {mnemonic} {args}')

def client_checks(elf,old,solver,clang,lld,qemu):
    frozen=json.loads((OLD/'layout.json').read_bytes())
    for name in ['osrng','file_fill','init','last_error','libc_getrandom','libc_read','resolver']:
        elf.bind(name,frozen[name]['symbol'])
    connect='confined_nitro::protocol::connect_nitro::<std::net::tcp::TcpStream>'
    write='<confined_boundary::noise_nk::Handshake<confined_tee::noise::Primitives> as confined_boundary::handshake::Crypto>::write_empty'
    for name,sym in [('secret',SECRET),('challenge',CHALLENGE),('connect',connect),('entry','nitro_client::main'),('handshake',write)]:
        elf.bind(name,sym)
    primitive='<confined_tee::noise::Primitives>::new'
    builder='<confined_tee::channel::NoiseInitiator as confined_boundary::nitro_client::Initiator>::build_initiator'
    elf.bind('primitives',primitive);elf.bind('builder',builder)
    elf.targets('builder',{0x38:primitive})
    expect(elf.ops('primitives'),0x20,'ldr x9, [x1, #0x18]','mov x19, x1','mov x20, x0','mov x25, x8','blr x9')
    def raw(label):
        return (int(frozen[label]['pc'],16),elf.images[label][1])
    rng.verify_consumers(raw('challenge'),raw('secret'))
    rules=sample.machine_predicates((OLD/'sampling.rs').read_text())
    rejected=[]
    for name in ['osrng','file_fill']:
        img=raw(name);file=name=='file_fill'
        rng.solver_check(solver,rng.loop_vcs(img,file,*rules))
        for label,a,b in [('retry_unrelated_errno','c.errno == 4','c.errno == 5'),('exclude_short_progress','0 < c.returned <= need','1 < c.returned <= need')]:
            changed=sample.replace_one((OLD/'sampling.rs').read_text(),a,b);bad=sample.machine_predicates(changed)
            try:rng.solver_check(solver,rng.loop_vcs(img,file,*bad))
            except ValueError as ex:
                if str(ex)!='native transition admits a counterexample: sat':raise
            else:raise ValueError(label)
            rejected.append(name+'_'+label)
    # Validate the external calls abstracted by those transition VCs and
    # the native producer/consumer return tags. Control-flow displacements
    # internal to a routine are unchanged under the local PC coordinate map.
    elf.targets('file_fill',{0x48:'read',0x70:'__errno_location'})
    elf.targets('osrng',{0x68:elf_name(elf,'last_error'),0x78:elf_name(elf,'init'),0x90:elf_name(elf,'file_fill')})
    elf.targets('last_error',{8:'__errno_location'})
    elf.targets('init',{0x14:'getrandom',0x1c:'__errno_location'})
    for name in ('libc_getrandom','libc_read'):elf.targets(name,{0x28:'__syscall_cp'})
    rng.words(raw('last_error'),0x5179c8,'b9400009 320083e8 7100013f 5a89d500 a8c17bfd d65f03c0')
    rng.words(raw('file_fill'),0x51776c,'b9400008 7100011f 5a88d6c0')
    rng.words(raw('osrng'),0x513fb4,'52801fe0 a9424ff4 f9400bf5 a8c37bfd d65f03c0')
    rng.words(raw('osrng'),0x513fa0,'528000e0 a9424ff4 f9400bf5 a8c37bfd d65f03c0')
    rng.words(raw('challenge'),0x513390,'f9400c28 aa0103f7 910003e1 52800402 aa0003f6 d63f0100')
    rng.words(raw('secret'),0x513b00,'910003e1 a9402000 52800402 ad0003e0 f9400d08 d63f0100')
    elf.targets('entry',{0x83c:connect});elf.targets('connect',{0x3c:CHALLENGE});elf.targets('handshake',{0x154:SECRET})
    expect(elf.ops('connect'),0x34,'mov x0, x2','mov x1, x3')
    entry=elf.ops('entry')
    pair=elf.images['entry']
    resolver=rng.adr(pair,pair[0]+0x820,3,page=True)
    word=rng.word(pair,pair[0]+0x824)
    need(word & ~(4095<<10)==0x91000063,'resolver address')
    resolver+=(word>>10)&4095
    expect(entry,0x828,'add x8, sp, #0x2d0','add x0, sp, #0x19c','add x1, sp, #0xe8','mov w2, #1','add x25, sp, #0x2d0')
    need(elf.table(resolver,4)==(0,0,1,elf.images['resolver'][0]),'resolver selection')
    addr=rng.adr(elf.images['resolver'],elf.images['resolver'][0]+4,1)
    need(elf.table(addr,4)==(0,0,1,elf.images['osrng'][0]),'RNG selection')
    g='_RNvNtNtCsfYUMVmCqfG4_9getrandom8backends27linux_android_with_fallback12GETRANDOM_FN'
    cache,n=elf.symbols[g];need(n==8,'cache')
    img=elf.images['osrng'];load=rng.word(img,img[0]+0x20)
    need(load & ~(4095<<10)==0xf9400108,'cache slot load')
    got=rng.adr(img,img[0]+0x14,8,page=True)+8*((load>>10)&4095)
    need(elf.table(got,1)==(cache,),'cache slot')
    probe=elf.images['init'];base=probe[0]
    need(rng.adr(probe,base+0x60,0)==elf.images['libc_getrandom'][0], 'initial native method')
    need(all(rng.adr(probe,base+off,8)==cache for off in (0x4c,0x68)),'cache assignments')
    ip=elf.ops('init')
    expect(ip,0x20,'ldr w9, [x0]','mov w8, #0x10001','cmp w9, #0','csneg w8, w8, w9, le',
        f'tbz w8, #0x1f, #{base+0x5c:#x}','cmn w8, #1',f'b.eq #{base+0x44:#x}','cmn w8, #0x26',
        f'b.ne #{base+0x5c:#x}','mov x0, #-1')
    fd=elf.symbols['_RNvNtNtCsfYUMVmCqfG4_9getrandom8backends8use_file2FD'][0]
    file_img=elf.images['file_fill']
    need(rng.adr(file_img,file_img[0]+0x14,8)==fd,'fallback descriptor')
    # Keep the original case generator. Only its fixture's own address constants
    # and its descriptor-lookup PC move to the selected layout.
    regs={'resolver':hex(resolver),'rng':hex(addr),'cache':hex(cache)}
    asm=(OLD/'vectors.S').read_text()
    for key,v in regs.items():asm=sample.replace_one(asm,old['resolved_slots'][0][key],v)
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d);(tmp/'layout.json').write_text(json.dumps(elf.layout));(tmp/'vectors.S').write_text(asm)
        def relocated(image,pc,reg):
            need(pc==0x51770c and image==file_img and reg==8,'fixture unexpected descriptor lookup')
            return rng.adr(image,file_img[0]+0x14,8)
        with patch.object(vectors,'HERE',tmp),patch.object(vectors,'CLIENT',sha(elf.path)),patch.object(vectors,'adr',relocated):
            cases=vectors.run(elf.path,clang,lld,qemu)
    need(cases==147,'case inventory')
    return dict(linked_cases=cases,consumer_cuts=4,loop_vcs_unsat=2,progress_prefix_updates=rng.history_closure(),
        rejected_classifiers=rejected,resolver_slots=regs)

def elf_name(elf,label):
    pc=elf.images[label][0]
    names=[n for n,(p,_) in elf.names.items() if p==pc]
    need(len(names)==1,'ambiguous function')
    return names[0]

def server_checks(elf,client,solver,clang,lld,qemu):
    for key,name in [('nsm',NSM),('resolver',NSM_RESOLVER),('secret',SECRET),('clear','confined_tee::memory::clear_bytes')]:
        elf.bind(key,name)
    old=json.loads((OLD/'layout.json').read_bytes())
    rng.verify_consumers((int(old['challenge']['pc'],16),client.images['challenge'][1]),
                         (int(old['secret']['pc'],16),elf.images['secret'][1]))
    rng.words((int(old['secret']['pc'],16),elf.images['secret'][1]),0x513b00,'910003e1 a9402000 52800402 ad0003e0 f9400d08 d63f0100')
    pc=elf.images['nsm'][0]
    ops=elf.ops('nsm')
    def target(off):return f'#{pc+off:#x}'
    clear='confined_tee::memory::clear_bytes'
    protocol='confined_nitro::protocol::serve_model::<nitro_service::run::{closure#1}, vsock::VsockStream, confined_nitro::nsm::Nsm>'
    primitive='<confined_tee::noise::Primitives>::new'
    elf.bind('model',protocol);elf.bind('primitives',primitive)
    img=elf.images['model']
    dispatch=rng.adr(img,img[0]+0x54,1)
    need(elf.table(dispatch,4)==(0,0,1,elf.images['resolver'][0]),'selected model resolver')
    elf.targets('model',{0x5c:primitive})
    expect(elf.ops('primitives'),0x20,'ldr x9, [x1, #0x18]','mov x19, x1','mov x20, x0','mov x25, x8','blr x9')
    clear_pc=elf.images['clear'][0]
    expect(elf.ops('clear'),0,f'cbz x1, #{clear_pc+20:#x}','subs x1, x1, #1','strb wzr, [x0]',
        'add x0, x0, #1',f'b.ne #{clear_pc+4:#x}','ret')
    elf.targets('resolver',{0xc:'<confined_nitro::nsm::Nsm>::open'})
    img=elf.images['resolver']
    static=rng.adr(img,img[0]+0x58,1)
    need(elf.table(static,4)[1:]==(8,4,pc),'NSM resolver RNG method')
    expect(ops,0x20,'ldrb w8, [x0, #4]','mov x19, x2','mov x20, x1',f'tbnz w8, #0, {target(0x10c)}',
        f'cbz x19, {target(0xf4)}','ldr w22, [x0]','mov x28, #6','mov x25, xzr','mov x27, x0',
        'movk x28, #0x8000, lsl #48',f'b {target(0x58)}')
    expect(ops,0x4c,'cmp x24, x19','mov x25, x24',f'b.hs {target(0xf4)}',
        'add x8, sp, #8','add x1, sp, #0x48','mov w0, w22','str x28, [sp, #0x48]')
    driver='aws_nitro_enclaves_nsm_api::driver::nsm_process_request'
    elf.targets('nsm',{0x68:driver,0xb0:'memcpy',0xbc:clear,0xec:'__rustc::__rust_dealloc',
        0x100:'core::ptr::drop_glue::<aws_nitro_enclaves_nsm_api::api::Response>',0x114:clear,0x144:clear,
        0x174:clear,0x188:'__rustc::__rust_dealloc'})
    expect(ops,0x6c,'ldr x8, [sp, #8]','cmp x8, x28',f'b.ne {target(0xfc)}',
        'ldr x21, [sp, #0x10]','cmn x21, #1',f'b.eq {target(0x104)}','ldp x23, x26, [sp, #0x18]')
    expect(ops,0x88,'sub x8, x19, x25','cmp x26, x8')
    # Decode the actual CSEL condition for the unsigned chunk/remaining choice.
    # The solver checks exact count, advance, overflow and loop-vs-return decision.
    mnemonic,operands=ops[0x90]
    need(mnemonic=='csel' and operands.startswith('x2, x26, x8, '),'copy count operands')
    expect(ops,0x94,f'cbz x2, {target(0x13c)}','adds x24, x2, x25',f'b.hs {target(0x190)}',
        'cmp x24, x19',f'b.hi {target(0x190)}','add x0, x20, x25','mov x1, x23')
    def progress(condition):
        which={'lo':'bvult','hi':'bvugt'}[condition]
        code=f'''(set-logic QF_BV)
(declare-const src (_ BitVec 64))(declare-const offset (_ BitVec 64))(declare-const dest (_ BitVec 64))
(define-fun total () (_ BitVec 64) (_ bv32 64))
(assert (bvult offset total))
(define-fun remain () (_ BitVec 64) (bvsub total offset))
(define-fun taken () (_ BitVec 64) (ite ({which} src remain) src remain))
(define-fun advance () (_ BitVec 64) (bvadd offset taken))
(assert (not (and (= (= taken (_ bv0 64)) (= src (_ bv0 64)))
    (= taken (ite (bvult src remain) src remain)) (bvuge advance offset) (bvule advance total)
    (= (= advance total) (bvuge src remain))
    (=> (and (distinct src (_ bv0 64)) (bvult src remain)) (and (bvugt advance offset) (= taken src))))))
(check-sat)'''
        return subprocess.check_output([solver,'-in'],input=code,text=True).strip()
    need(progress(operands.split(', ')[-1])=='unsat' and progress('hi')=='sat','NSM native selected prefix')
    expect(ops,0xb4,'mov x0, x23','mov x1, x26')
    expect(ops,0xc0,'subs x8, x21, x26',f'b.eq {target(0xdc)}','add x9, x23, x26','subs x8, x8, #1',
        'strb wzr, [x9]','add x9, x9, #1',f'b.ne {target(0xcc)}',f'cbz x21, {target(0x4c)}',
        'mov x0, x23','mov x1, x21','mov w2, #1')
    expect(ops,0xf0,f'b {target(0x4c)}','mov w0, #0xff',f'b {target(0x11c)}','add x0, sp, #8')
    expect(ops,0x104,'mov w8, #1','strb w8, [x27, #4]','mov x0, x20','mov x1, x19')
    expect(ops,0x118,'mov w0, #7','ldp x20, x19, [sp, #0xe0]','ldp x22, x21, [sp, #0xd0]',
        'ldp x24, x23, [sp, #0xc0]','ldp x26, x25, [sp, #0xb0]','ldp x28, x27, [sp, #0xa0]',
        'ldp x29, x30, [sp, #0x90]','add sp, sp, #0xf0','ret')
    expect(ops,0x13c,'mov x0, x23','mov x1, x26')
    expect(ops,0x148,'subs x8, x21, x26',f'b.eq {target(0x164)}','add x9, x23, x26','subs x8, x8, #1',
        'strb wzr, [x9]','add x9, x9, #1',f'b.ne {target(0x154)}','mov w8, #1','mov x0, x20','mov x1, x19',
        'strb w8, [x27, #4]')
    expect(ops,0x178,f'cbz x21, {target(0x118)}','mov x0, x23','mov x1, x21','mov w2, #1')
    expect(ops,0x18c,f'b {target(0x118)}')
    # No invocation reaches the NSM driver here. Check the unmodified linked
    # method with a failed resolver over every destination length through 32.
    with tempfile.TemporaryDirectory() as tmp:
        guest=vectors.build_linked_runner(elf.path,Path(tmp),clang,lld,elf.layout,(HERE/'server.S').read_text(),sha(elf.path))
        for poisoned,length in [(0,0),*((1,n) for n in range(33))]:
            result=subprocess.check_output([qemu,str(guest)],input=bytes([poisoned,length]),timeout=10)
            want=bytes([7 if poisoned else 255,poisoned])+bytes(length)+bytes([201])*(32-length)
            need(result==want,'linked NSM result status/output')
    return dict(linked_poisoned_cases=33,linked_empty_unpoisoned_cases=1,chunk_count_vc='unsat',
        rejected_maximum_chunk_count='sat',resolver_method_table=hex(static),selected_service_resolver_table=hex(dispatch),typed_GetRandom_tag=hex(0x8000000000000006),
        driver_call=hex(pc+0x68),poisoned_error_wipe=hex(pc+0x114),empty_chunk_wipe=hex(pc+0x174))


def qualify(client,service,solver,clang,lld,qemu):
    arm=HERE.parent/'padded-arm64/evidence.json'
    previous=HERE.parent/'v2-client-entropy/evidence.json'
    draws=HERE.parent/'padded-service-draws/evidence.json'
    sampling=OLD/'sampling-evidence.json'
    old=json.loads(previous.read_bytes())
    for file in (arm,previous,draws):
        for path,pin in json.loads(file.read_bytes())['inputs_sha256'].items():need(sha(ROOT/path)==pin,path)
    for file,root in [(sampling,ROOT),(OLD/'evidence.json',OLD)]:
        for path,pin in json.loads(file.read_bytes())['inputs'].items():need(sha(root/path)==pin,path)
    hashes=json.loads(arm.read_bytes())['artifacts']
    for name,path in [('nitro-client',client),('nitro-service',service)]:
        need(sha(path)==hashes[name]['sha256'] and path.stat().st_size==hashes[name]['bytes'],name)
    need(sha(solver)==old['solver_sha256'],'solver')
    c=Elf(client);s=Elf(service)
    first=client_checks(c,old,solver,clang,lld,qemu)
    second=server_checks(s,c,solver,clang,lld,qemu)
    files=[arm,previous,draws,sampling,OLD/'evidence.json',HERE/'check.py',HERE/'server.S',
           ROOT/'tee/nitro/src/nsm.rs',ROOT/'tee/boundary/src/entropy.rs',ROOT/'tee/src/noise.rs',
           OLD/'vectors.py',OLD/'vectors.S',OLD/'consumer.py',OLD/'check_rng.py',OLD/'transition.py',OLD/'check_sampling.py',OLD/'sampling.rs',
           ROOT/'experiments/static-sha256/check_primitive_vectors.py',ROOT/'experiments/static-sha256/check_integration.py']
    return dict(artifacts=hashes,client=first,service=second,client_symbols=c.layout,service_symbols=s.layout,
        inputs_sha256={str(f.relative_to(ROOT)):sha(f) for f in files},solver_sha256=sha(solver))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['client','service']:
        p.add_argument('--'+name,type=Path,default=ROOT/'target/padded-arm64'/('nitro-'+name))
    p.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    p.add_argument('--clang',default='clang-19')
    p.add_argument('--lld',default=str(ROOT/'.tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld'))
    p.add_argument('--qemu',default='qemu-aarch64')
    a=p.parse_args();print(json.dumps(qualify(a.client,a.service,a.solver,a.clang,a.lld,a.qemu),indent=2,sort_keys=True))
