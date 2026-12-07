"""Independent public coordinate fixtures and unmodified archived signature calls."""
import hashlib
import importlib.util
import subprocess

from execution import require
from import_replay import trace_rows

P = 2**384-2**128-2**96+2**32-1


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def coordinates(args, runner, cpu, trace):
    # Observe each load following the original import, including its leading-zero
    # scan. The loaded byte and its effective address remain in registers at
    # these precise successor PCs. Other imports and operations are ignored.
    loads={0x3a69fc:(8,10),0x3a6a98:(23,11),0x3a6abc:(23,14),0x3a6aec:(23,15),
           0x3a6b1c:(23,15),0x3a6b4c:(23,15),0x3a6b7c:(23,15),0x3a6bac:(23,15),0x3a6bd8:(23,12)}
    sites={*loads,0x3ac6b0,0x445688,0x3ac800,0x3ac804,0x3aca0c,0x3d4e1c}
    result=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain",
                           "-dfilter",",".join(f"{pc:#x}+4" for pc in sorted(sites)),"-D",trace,runner],
                          capture_output=True,timeout=150)
    require((result.returncode,result.stderr)==(0,b"") and len(result.stdout)==5*290,"real coordinate fixture")
    phase="idle"; values=[]
    for pc,r in trace_rows(trace):
        if pc==0x3ac6b0:
            require(phase=="idle" and (r[2],r[3])==(48,0),"private draw setup")
            buf=r[1]; phase="provider"
        elif pc==0x445688 and phase=="provider":
            require(tuple(r[j] for j in range(1,7))==(buf,48,0,0,0,0),"ordinary private DRBG")
            phase="delivered"
        elif pc==0x3ac800:
            require(phase=="delivered" and (r[0],r[1])==(buf,48),"private bytes to same import")
            phase="import"; seen={}
        elif pc in loads and phase=="import":
            addr,value=loads[pc]
            i=r[addr]-buf; b=r[value]
            require(0<=i<48 and 0<=b<256 and seen.get(i,b)==b,"stable byte at original address")
            seen[i]=b
        elif pc==0x3ac804:
            require(phase=="import" and r[0]!=0 and len(seen)==48,"all original draw octets")
            value=int.from_bytes(bytes(seen[i] for i in range(48)),"big")
            phase="comparison"
        elif pc==0x3aca0c and phase=="comparison":
            accepted=bool(r[0] & (1<<31))
            require(accepted==(value<P),"real field comparison")
            phase="retained" if accepted and value else "idle"
        elif pc==0x3d4e1c:
            require(phase=="retained", "coordinate draw without successful nonzero sample")
            values.append(value); phase="idle"
    require(phase=="idle" and len(values)==5,"complete five native draws")
    for i,value in enumerate(values):
        row=result.stdout[290*i:290*i+290]
        for j,exp in enumerate((2,3,1)):
            start=48*j
            orig=int.from_bytes(row[start:start+48],"big")
            out=int.from_bytes(row[145+start:145+start+48],"big")
            require(orig<P and out==orig*pow(value,exp,P)%P,"projective result from actual original bytes")
        require(row[144] in (0,1) and row[289]==0,"native unit-Z flag")
    return dict(cases=5,observed_actual_import_bytes_per_case=48,
                same_draw_satisfies_coordinate_equations=["X*l^2","Y*l^3","Z*l"])


def archive(args,runner,cpu,trace,wire):
    # Only the observer's ordered cuts and projected public call shape are
    # recorded. Random bytes, register contents and temporary addresses are omitted.
    sites=(0x3ac61c,0x3ac6b0,0x445688,0x3ac800,0x3ac820,0x3ac9f4)
    run=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                        ",".join(f"{pc:#x}+4" for pc in sites),"-D",trace,runner],
                       input=wire,capture_output=True,timeout=150)
    require((run.returncode,run.stdout,run.stderr)==(1,b"",b""),"archived NativeVerifier verdict")
    pos=0;completed=0
    for pc,r in trace_rows(trace):
        if pc==sites[0]:
            require(r[30]==0x3ac9f4 and [r[i] for i in (0,2,3,4,5)]==[2,384,0xffffffff,0,0],"private mode and width")
            dst=r[1]
        require(pc==sites[pos],"unexpected default RNG route")
        if pos==1:
            require((r[2],r[3])==(48,0),"private buffer size")
            buf=r[1]
        elif pos==2:
            require(tuple(r[j] for j in range(1,7))==(buf,48,0,0,0,0),"built-in private DRBG arguments")
        elif pos==3:
            require((r[0],r[1],r[2])==(buf,48,dst),"same RNG bytes enter original import")
        elif pos==4:
            require((r[0],r[1])==(buf,48),"same temporary enters clearing")
        elif pos==5:
            require(r[0]==1,"completed numerical import");completed+=1
        pos=(pos+1)%len(sites)
    require(pos==0 and completed>0,"archived call contains no complete private draw")
    return dict(input_sha256=digest(wire),private_DRBG_to_same_buffer=True,signature_verified=True)


def fixtures(args,root,here,work,client):
    from dispatch import selected,integration
    from check_primitive_vectors import build_linked_runner
    data,names,_=selected(args.elf)
    symbols,_=integration.native.elf.machine.symbols(data)
    def entry(name):
        [r]=[s for s in symbols if s['symbol']==name]
        pc,n=r['address'],r['size']
        return dict(symbol=name,pc=hex(pc),bytes=n,sha256=digest(integration.native.elf._linked_data(data,pc,n,5)),
                    aliases=[s['symbol'] for s in symbols if s['address']==pc and s['symbol']!=name])
    vec=importlib.util.spec_from_file_location("public_signature_archive",root/"proof/client-p384/vectors.py")
    vectors=importlib.util.module_from_spec(vec);vec.loader.exec_module(vectors)
    prefix=(root/"proof/client-p384/fixture.S").read_text()
    entries={n:entry(n) for n in ("EC_GROUP_new_by_curve_name","EC_GROUP_free","EC_GROUP_get0_generator",
        "BN_CTX_new","BN_CTX_free","EC_POINT_new","EC_POINT_free","EC_POINT_copy","BN_bn2binpad","EC_POINT_set_to_infinity","EC_POINT_dbl","EC_POINT_invert",
        "ossl_ec_point_blind_coordinates","write")}
    entries["libc_start"]=entry("__libc_start_main")
    public=work/"public";public.mkdir()
    subprocess.run([args.clang,"-target","aarch64-linux","-ffreestanding","-Os","-fno-stack-protector",
        "-fno-vectorize","-fno-slp-vectorize","-fno-asynchronous-unwind-tables","-S",root/"proof/client-p384-point-blind/public.c",
        "-o",public/"test.s"],check=True)
    a=build_linked_runner(args.elf,public,args.clang,args.lld,entries,prefix.split("run_case:\n",1)[0]+(public/"test.s").read_text(),client)
    signed=work/"archive";signed.mkdir()
    b=build_linked_runner(args.elf,signed,args.clang,args.lld,
                          {"libc_start":entries["libc_start"],"verify_sig":entry(names["nitro"])},prefix,client)
    result={}
    for cpu in ("cortex-a53","max"):
        result[cpu]=dict(coordinates=coordinates(args,a,cpu,public/"draw.trace"), archive=[
            archive(args,b,cpu,signed/"draw.trace",key+dg+sig) for key,dg,sig in vectors.historical_signatures()])
    require(result["max"]==result["cortex-a53"],"native CPU profile disagreement")
    return result
