"""Trace real scratch borrow returns inside the direct and archived verifier invocations."""
import hashlib
import importlib.util
import subprocess

from execution import require
from frames import SERVICES, schedule
from import_replay import trace_rows

INV, RETURN = 0x3c7b3c, 0x3c7c28
AFTER_BORROW, BEFORE_DIGEST = 0x3cb9e0, 0x3cbbf0


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def run(args, runner, path, cpu, routes, scalars, wire, archive):
    eventlists = [schedule(routes,(s.bit_length()+63)//64) for s in scalars]
    pairs = {int(site,16):name for events in eventlists for name,site in events}
    gets = {site+4 for site,name in pairs.items() if name=="BN_CTX_get"}
    pcs = {INV,RETURN,*pairs,*gets}
    if archive:
        pcs.update((AFTER_BORROW,BEFORE_DIGEST))
    out = subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                          ",".join(f"{p:#x}+4" for p in sorted(pcs)),"-D",path,runner],input=wire,
                         capture_output=True,timeout=150)
    n=int("ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",16)
    want=b"" if archive else b"".join(pow(s,-1,n).to_bytes(48,"big") for s in scalars)
    require((out.returncode,out.stdout,out.stderr)==(1 if archive else 0,want,b""),"real inverse numerical results")
    done=0; active=False; caller_base=None; digest_sites=0
    observed=[]
    for pc,regs in trace_rows(path):
        if pc==AFTER_BORROW:
            require(archive and caller_base is None and regs[22]+24==regs[26] and regs[26]+24==regs[24],
                    "archive four-scratch handoff")
            caller_base=regs[22]
        elif pc==BEFORE_DIGEST:
            require(archive and not active and regs[2]==caller_base+48 and regs[1]==48,"same original digest at import")
            digest_sites+=1
        elif pc==INV:
            require(not active and done<len(scalars),"unique routine invocation")
            base=regs[1]-24
            if archive:require(base==caller_base,"archive inversion output")
            ctx=regs[3]; used=4; frames=[0]; events=[]; borrowed=[]; active=True
        elif active:
            if pc==RETURN:
                require(regs[0]==1 and frames==[0] and used==4 and events==eventlists[done],
                        f"native successful context sequence: {done}, {regs[0]}, {used}, {frames}, {events} vs {eventlists[done]}")
                observed.append(borrowed)
                done+=1; active=False
            elif pc in gets:
                require(regs[0]==base+24*(used-1),"actual returned pool pointer")
            else:
                name=pairs[pc]
                require(regs[0]==(0 if name=="BN_CTX_free" else ctx),"actual context pointer")
                events.append((name,hex(pc)))
                if name=="BN_CTX_start":frames.append(used)
                if name=="BN_CTX_get":borrowed.append(used);used+=1
                if name=="BN_CTX_end":used=frames.pop()
    require(not active and done==len(scalars) and digest_sites==int(archive),"complete native observations")
    return dict(cases=done,inverse_outputs_sha256=sha(want) if not archive else None,
                borrow_sequence_sha256=sha(bytes(v for case in observed for v in case)))


def fixtures(args,root,here,work,routes,client):
    from check_primitive_vectors import build_linked_runner
    spec=importlib.util.spec_from_file_location("public_signature_archive",root/"proof/client-p384/vectors.py")
    vectors=importlib.util.module_from_spec(spec);spec.loader.exec_module(vectors)
    data,names,pinned=vectors.selected(args.elf)
    from dispatch import integration,N
    symbols,_=integration.native.elf.machine.symbols(data)
    def entry(name):
        [rec]=[r for r in symbols if r['symbol']==name]
        pc,n=rec['address'],rec['size']
        return dict(symbol=name,pc=hex(pc),bytes=n,sha256=sha(integration.native.elf._linked_data(data,pc,n,5)),
                    aliases=[r['symbol'] for r in symbols if r['address']==pc and r['symbol']!=name])
    template=(root/"proof/client-p384/fixture.S").read_text()
    public=work/"public";public.mkdir()
    subprocess.run([args.clang,"-target","aarch64-linux","-ffreestanding","-Os","-fno-stack-protector",
                    "-fno-vectorize","-fno-slp-vectorize","-fno-asynchronous-unwind-tables","-S",
                    here/"public.c","-o",public/"test.s"],check=True)
    syms={n:entry(n) for n in ("EC_GROUP_new_by_curve_name","EC_GROUP_free","BN_CTX_new","BN_CTX_start",
             "BN_CTX_get","BN_CTX_end","BN_CTX_free","BN_bin2bn","BN_free","BN_bn2binpad",
             "ossl_ec_group_do_inverse_ord","read","write")}
    syms["libc_start"]=entry("__libc_start_main")
    runner=build_linked_runner(args.elf,public,args.clang,args.lld,syms,
                               template.split("run_case:\n",1)[0]+(public/"test.s").read_text(),client)
    archive=work/"archive";archive.mkdir()
    archived=build_linked_runner(args.elf,archive,args.clang,args.lld,
                   {"verify_sig":entry(names["nitro"]),"libc_start":syms["libc_start"]},template,client)
    scalars=[1,2,3,N-1,N-2]+[1<<(64*i) for i in range(1,6)]
    scalars+=[1+int.from_bytes(hashlib.sha384(f'P-384 public scalar {i}'.encode()).digest(),'big')%(N-1) for i in range(32)]
    wire=b"".join(x.to_bytes(48,'big') for x in scalars)
    output={}
    for cpu in ("cortex-a53","max"):
        actual=run(args,runner,work/"trace",cpu,routes,scalars,wire,False)
        signatures=[]
        for key,digest,sig in vectors.historical_signatures():
            signed=key+digest+sig
            trace=run(args,archived,work/"trace",cpu,routes,[int.from_bytes(sig[48:],"big")],signed,True)
            signatures.append(dict(input_sha256=sha(signed),borrows_sha256=trace["borrow_sequence_sha256"]))
        output[cpu]=dict(public=actual,archived_signatures=signatures)
    return dict(public_inputs_sha256=sha(wire),profiles=output)
