"""Close the ordinary transport codec and workspace schedules on the enrolled ELFs."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

from addressed_reference import digest
from check_chacha_payload_count import pins
from check_poly1305_count import Executable
from check_poly1305_schedule import PRIOR, Symbols

SRC,DST,KIND,STACK,END=0x54000000,0x55000000,0x56000000,0x57001008,0x58000000


class Codec:
    def __init__(self,path,role):
        from native_poly1305 import Image
        self.image=Image(path)
        self.role=role
        symbols=Symbols(path)
        def find(test):
            pc,=[p for p,names in symbols.exact.items() if any(test(n) for n in names)]
            return pc
        self.starts={}
        for name in ("accepts","pack","unpack","padding_valid","fixed_header_valid","copy_payload"):
            self.starts[name]=find(lambda n:n=="confined_boundary::operations::"+name)
        self.starts["validate_response"]=find(lambda n:n.endswith("::records::validate_response"))
        self.starts["wipe"]=find(lambda n:n.endswith("as confined_boundary::noise_nk::Primitives>::wipe"))
        self.starts["clear_bytes"]=find(lambda n:n=="confined_tee::memory::clear_bytes")
        self.starts["memcpy"]=find(lambda n:n in ("memcpy","__new_memcpy_ifunc"))
        self.starts["memset"]=find(lambda n:n in ("memset","memset_ifunc"))
        self.code={}
        self.slots={}
        for name,pc in self.starts.items():
            if name in ("memcpy","memset") and role=="client":
                continue
            end=pc+({"memcpy":0x32,"memset":0xc4}[name] if name in ("memcpy","memset") else self.image.sizes[pc])
            for addr,raw,asm in self.image.code(pc,end):
                self.code[addr]=(name,raw)
                if "[rip" in asm and "#" in asm:
                    slot=int(asm.split("#")[1].split()[0],16)
                    target=self.image.relative.get(slot,self.image.irelative.get(slot))
                    if target is not None:
                        self.slots[slot]=target

    def execute(self,label,args,source,dest_width,alignment=0,kind=0,abstract_libc=False,
                symbolic_header=False):
        from chacha_block import Machine
        from decrypt_decision import step
        m=Machine(Executable(self.image))
        dest=DST+alignment
        # With arbitrary input bytes existing check_uniform_unpack establishes
        # the public trace. For the short sender validation independently make
        # tag, identifier, status and payload bytes symbolic where applicable.
        m.cpu.setConcreteMemoryAreaValue(SRC,source)
        m.cpu.setConcreteMemoryAreaValue(dest,bytes([0x7d])*dest_width)
        m.cpu.setConcreteMemoryAreaValue(KIND,bytes([kind])+bytes(8))
        if symbolic_header:
            for i in range(min(len(source),10)):
                m.arbitrary(SRC+i)
            for i in range(8):
                m.arbitrary(KIND+1+i)
        for slot,target in self.slots.items():
            m.put(slot,8,target)
        for name in ("rax","rbx","rcx","rdx","rsi","rdi","rbp",*(f"r{i}" for i in range(8,16))):
            m.cpu.symbolizeRegister(getattr(m.r,name))
        m.setreg("df",0)
        m.put(STACK,8,END)
        m.setreg("rsp",STACK)
        for name,value in zip(("rdi","rsi","rdx","rcx","r8","r9"),args):
            m.setreg(name,value)
        pc=self.starts[label]
        calls=[]
        counts={}
        repeats=0
        steps=0
        stores=((STACK-512,STACK),(dest,dest+dest_width))
        while pc!=END:
            if steps>40000:
                raise ValueError("codec exceeded instruction bound")
            steps+=1
            if abstract_libc and pc in (self.starts["memset"],self.starts["memcpy"]):
                dst,arg,n=(m.get(r) for r in ("rdi","rsi","rdx"))
                if not dest<=dst<=dest+dest_width-n:
                    raise ValueError("codec write outside destination")
                if pc==self.starts["memset"] and arg==0:
                    fn="memset"
                    value=bytes(n)
                elif pc==self.starts["memcpy"] and SRC<=arg<=SRC+len(source)-n:
                    fn="memcpy"
                    value=m.cpu.getConcreteMemoryAreaValue(arg,n)
                else:
                    raise ValueError("unexpected codec primitive arguments")
                calls.append([fn,n,dst-dest])
                m.cpu.setConcreteMemoryAreaValue(dst,value)
                pc=m.ret()
                m.setreg("rax",dst)
                continue
            name,raw=self.code[pc]
            if raw in (bytes.fromhex("f348ab"),bytes.fromhex("f348a5")):
                # Each repetition has the same PC under single stepping.
                # Count the macro-instruction once. Audit every store and
                # record the initial public RCX separately.
                n=m.get("rcx")
                repeats+=n
                rep=pc
                for _ in range(n+1):
                    pc=step(m,pc,stores)
                    if pc!=rep:
                        break
                else:
                    raise ValueError("repeat count exceeded")
            else:
                pc=step(m,pc,stores)
            counts[name]=counts.get(name,0)+1
        return counts,calls,repeats,bytes(m.cpu.getConcreteMemoryAreaValue(dest,dest_width)),m

    def unpack(self,kind):
        from check_uniform_unpack import check_unpack
        from compare_response_decoder import Image
        # The prior symbolic loop/value proof establishes an identical native
        # trace for every input, including oversized encoded lengths.
        check_unpack(Image(self.image.path,pins()[self.role]))
        n=26 if kind else 1061
        expected=None
        for enc in (0,n,0xffffffff):
            record=bytes([2 if kind else 1])+bytes(n-1)
            source=enc.to_bytes(4,"big")+record
            counts,_,_,out,m=self.execute("unpack",(KIND,16 if kind else 1052,SRC,n+4,DST,n),source,n,kind=kind)
            if expected is not None and counts!=expected:
                raise ValueError("different unpack cost")
            good=enc==n
            if m.get("rax")!=int(good) or m.get("rdx")!=enc or out!=(record if good else bytes(n)):
                raise ValueError("unexpected unpack result")
            expected=counts
        return expected

    def sender(self,kind):
        cap=16 if kind else 1052
        n=cap+13+kind
        lengths=range(10,27) if kind else [1061]
        rows={}
        for k in lengths:
            record=bytes([2 if kind else 1])+bytes(k-1)
            args=(KIND,cap,SRC,k)
            checks,_,_,_,_=self.execute("accepts",args,record,0,kind=kind,symbolic_header=True)
            _,_,_,_,m=self.execute("accepts",args,record,0,kind=kind)
            if m.get("al")!=1:
                raise ValueError("ordinary record rejected")
            packed,calls,_,out,_=self.execute("pack",(*args,DST,n),record,n,abstract_libc=True)
            if out!=k.to_bytes(4,"big")+record+bytes(n-4-k) or calls!=[["memset",n,0],["memcpy",k,4]]:
                raise ValueError("different packed frame or copy width")
            rows[k]=dict(validation=checks,pack=packed,libc=calls)
        return rows

    def cleanup(self,width):
        counts,_,_,out,_=self.execute("wipe",(KIND,DST,width),b"",width)
        if out!=bytes(width):
            raise ValueError("wrong failed-open wipe")
        return counts

    def libc(self,fn,n):
        rows=[]
        source=bytes((i%251 for i in range(n)))
        for a in range(16 if fn=="memset" else 8):
            args=(DST+a,0 if fn=="memset" else SRC,n)
            counts,_,rep,out,m=self.execute(fn,args,source,n,alignment=a)
            if out!=(bytes(n) if fn=="memset" else source) or m.get("rax")!=DST+a:
                raise ValueError("wrong linked libc byte result")
            rows.append([sum(counts.values()),rep])
        return rows


def selected_service_record(model):
    """Bind the masked selector's return to the actual response send operand."""
    from chacha_block import Machine
    from check_supervised_selector import selector
    from decrypt_decision import step
    selector(model.image.path)
    m=Machine(Executable(model.image))
    image=model.image
    symbols=Symbols(image.path)
    def has(pc,name):
        return any(name in alias for alias in symbols.exact[pc])
    # The sole transport send site in the enrolled service is in the scoped
    # service exchange. Prior stage invariants provide running gate, a 26-byte
    # output allocation, a complete authenticated request and disjoint buffers.
    selector_site,encoder_site,send_site=0x20dc3,0x20de9,0x20e93
    def target(pc):
        raw=image.load(pc,6,5)
        if raw[:2]!=bytes.fromhex("ff15"):
            raise ValueError("different service call")
        return image.relative[pc+6+int.from_bytes(raw[2:],"little",signed=True)]
    if not has(target(selector_site),"AtCutoff as confined_boundary::composition::Handler>::invoke"):
        raise ValueError("different response selector")
    encoder=target(encoder_site)
    if not has(encoder,"confined_boundary::composition::encode_response"):
        raise ValueError("different response encoder")
    code={pc for pc,_,_ in image.code(selector_site+6,send_site+5)}
    for pc,_,asm in image.code(encoder,encoder+image.sizes[encoder]):
        code.add(pc)
        if asm.startswith("lea") and "rax,[rip" in asm:
            address=int(asm.split("#")[1].split()[0],16)
            m.cpu.setConcreteMemoryAreaValue(address,image.load(address,16,4))
    for slot,value in image.relative.items():
        m.put(slot,8,value)
    sp=STACK-8
    for name in ("rax","rbx","rcx","rdx","rsi","rdi","rbp",*(f"r{i}" for i in range(8,16))):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    for r,v in (("r12",DST),("r13",SRC),("r15",26),("r14",1061),("rbx",1061),
                ("rax",0),("rdx",16),("rsp",sp)):
        m.setreg(r,v)
    m.put(sp+0x5f8,1,2)
    m.put(sp+0x2b8,8,16)
    for i in range(26):
        m.arbitrary(DST+i)
    for i in range(9):
        m.arbitrary(SRC+i)
    stores=((sp-512,sp+0xa00),(DST,DST+26))
    pc=selector_site+6
    outer=0
    inner=0
    while pc!=send_site:
        if outer+inner>300:
            raise ValueError("service encode-to-send exceeded bound")
        if pc in (model.starts["memset"],model.starts["memcpy"]):
            args=tuple(m.get(r) for r in ("rdi","rsi","rdx"))
            expected=(SRC,0,1061) if pc==model.starts["memset"] else (sp+0x190,sp+0x720,0x123)
            if args!=expected:
                raise ValueError("different service caller memory operation")
            pc=m.ret()
            m.setreg("rax",args[0])
            continue
        if pc not in code:
            raise ValueError("uncovered service encode continuation")
        if pc==encoder:
            if tuple(m.get(r) for r in ("rdi","rsi","rdx","rcx","r8","r9"))!=(sp+0x5f8,DST,26,SRC,1061,0):
                raise ValueError("different Complete encoder arguments")
            if m.fixed(m.mem(m.get("rsp")+8,8))!=16:
                raise ValueError("different Complete width")
        if encoder<=pc<encoder+image.sizes[encoder]:
            inner+=1
        else:
            outer+=1
        pc=step(m,pc,stores)
    if (m.get("r8")!=26 or m.get("rcx")!=DST or m.get("rdx")!=16
            or m.fixed(m.mem(m.get("rsi")))!=1 or m.fixed(m.mem(DST))!=2 or m.fixed(m.mem(DST+9))!=0):
        raise ValueError("selected response did not send the complete 26-byte record")
    send=step(m,pc,stores)
    if not has(send,"confined_boundary::operations::send::<"):
        raise ValueError("unexpected transport sender")
    return dict(response_record_bytes=26,complete_body_bytes=16,encode_response=inner,
                from_handler_return_to_send_entry_excluding_callees=outer+1)


def replay(path,role):
    if digest(path)!=pins()[role]:
        raise ValueError("unexpected transport codec ELF")
    sys.path.append(str(PRIOR))
    model=Codec(path,role)
    receiving=int(role=="client")
    receive_width=30 if receiving else 1065
    out=dict(unpack=model.unpack(receiving),send=model.sender(1-receiving),failed_open_wipe=model.cleanup(receive_width))
    if role=="service":
        out["selected_service_record"]=selected_service_record(model)
        # Include the ordinary wrapper calls as well as the packer's own clear
        # and tail copy. Receive scratch and record capacity are distinct.
        out["musl_memset_mod16"]={n:model.libc("memset",n) for n in (30,50,1061,1065)}
        out["musl_memcpy_mod8"]={n:model.libc("memcpy",n) for n in range(10,27)}
        # Feed the actual transport send a wrong length register. The
        # classifier must reject this even though the original ELF is enrolled.
        start=model.image.offset(0x20e77,3,5)
        original=model.image.data
        if original[start:start+3]!=bytes.fromhex("4989d8"):
            raise ValueError("missing response width control")
        altered=bytearray(original)
        altered[start:start+3]=bytes.fromhex("4d89f8")
        with tempfile.TemporaryDirectory() as tmp:
            changed=Path(tmp)/"nitro-service"
            changed.write_bytes(altered)
            try:
                selected_service_record(Codec(changed,role))
            except ValueError as err:
                if str(err)!="selected response did not send the complete 26-byte record":
                    raise
            else:
                raise ValueError("accepted a changed response width")
    out["ordinary_costs"]=ordinary_costs(role,out)
    return out


def ordinary_costs(role,out):
    """Compose the exact call ledger at operations entry, including the provider."""
    here=Path(__file__).resolve().parent
    wrappers=json.loads((here/"noise-transport-count-evidence.json").read_bytes())[role]
    providers=json.loads((here/"noise-aead-count-evidence.json").read_bytes())[role]["widths"]
    cases={}
    for kind in ("request","response"):
        opening=(role=="service")== (kind=="request")
        n=1065 if kind=="request" else 30
        for route in (("ok","auth_error") if opening else ("ok",)):
            row=wrappers[kind][route]
            op=("match" if route=="ok" else "mismatch") if opening else "seal"
            provider=providers[kind][op]
            count=sum(row["instructions"].values())
            body=[]
            # The two dimensions are public addresses: (scratch, record) on
            # open and (scratch, wire) on send. Store the destination operand
            # separately from width to preserve aliasing across calls.
            expect=([f"clear_{n}",f"clear_{n-4}","install","decrypt","reset",
                     "unpack" if route=="ok" else "wipe",f"clear_{n}"] if opening else
                    [f"clear_{n}",f"clear_{n+20}","accepts","pack","install","encrypt","reset",f"clear_{n}"])
            if row["calls"]!=expect:
                raise ValueError("different transport primitive schedule")
            if opening:
                count+=sum((out["unpack"] if route=="ok" else out["failed_open_wipe"]).values())
                body=[("memset",n,0,0),("memset",n-4,1,0),("memset",n,0,0)]
            else:
                record_width=n-4
                packed=out["send"][record_width]
                count+=sum(packed["validation"].values())+sum(packed["pack"].values())
                if packed["libc"]!=[["memset",n,0],["memcpy",record_width,4]]:
                    raise ValueError("unexpected pack libc operands")
                body=[("memset",n,0,0),("memset",n+20,1,0),
                      ("memset",n,0,0),("memcpy",record_width,0,4),("memset",n,0,0)]
            key=f"{kind}_{op}"
            if role=="client":
                cases[key]=dict(excluding_glibc=count+provider["total_excluding_libc"],
                                codec_and_wrapper_libc=body,provider_libc=provider["libc"])
            else:
                table=[]
                reps=[]
                for a in range(16):
                    for b in range(16):
                        coords=(a,b)
                        dest=a if opening else b+4
                        inner=provider["including_musl_by_output_mod_8"][dest%8]
                        total=count+inner["instructions"]
                        iterations=inner["rep_qwords"]
                        for fn,size,which,offset in body:
                            mod=16 if fn=="memset" else 8
                            ledger=out[f"musl_{fn}_mod{mod}"][size]
                            ins,rep=ledger[(coords[which]+offset)%mod]
                            total+=ins
                            iterations+=rep
                        table.append(total)
                        reps.append(iterations)
                cases[key]=dict(instruction_range=[min(table),max(table)],rep_qwords_range=[min(reps),max(reps)],
                                both_bases_mod16_zero=[table[0],reps[0]])
    return cases


def inputs():
    d=Path(__file__).resolve().parent
    names=("check_transport_codec_count.py","check_uniform_unpack.py","check_supervised_selector.py",
           "check_noise_transport_count.py","noise-transport-count-evidence.json","noise-aead-count-evidence.json")
    return {n:digest(d/n) for n in names}


def check_enrolled(path,role,receipt_pin):
    p=Path(__file__).with_name("noise-transport-codec-evidence.json")
    if digest(p)!=receipt_pin or json.loads(p.read_bytes())["inputs_sha256"]!=inputs() or digest(path)!=pins()[role]:
        raise ValueError("different transport codec evidence")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    parser.add_argument("client",type=Path)
    args=parser.parse_args()
    result={role:replay(getattr(args,role),role) for role in ("service","client")}
    result["inputs_sha256"]=inputs()
    print(json.dumps(result,indent=2))
