"""Count the enrolled fixed-profile NK send/open wrappers through the Snow AEAD boundary."""
import argparse
import json
from pathlib import Path
import sys

from addressed_reference import digest
from check_noise_aead_count import check_enrolled as provider_receipt
from check_poly1305_count import Executable
from check_poly1305_schedule import PRIOR, Symbols


class Transport:
    def __init__(self,path):
        from native_poly1305 import Image
        self.image=Image(path)
        symbols=Symbols(path)
        def find(test):
            address,=[pc for pc,names in symbols.exact.items() if any(test(n) for n in names)]
            return address
        operation="confined_boundary::operations::"
        primitive="<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::"
        provider="<snow::resolvers::default::CipherChaChaPoly as snow::types::Cipher>::"
        self.pc={}
        for name in ("open","send"):
            self.pc[name]=find(lambda n:n.startswith(operation+name+"::<"))
        for name in ("open","seal","wipe"):
            self.pc["adapter_"+name]=find(lambda n:n==primitive+name)
        for name in ("set","encrypt","decrypt"):
            self.pc[name]=find(lambda n:n==provider+name)
        for name in ("accepts","unpack","pack"):
            self.pc[name]=find(lambda n:n==operation+name)
        self.pc["memset"]=find(lambda n:n in ("memset","memset_ifunc"))
        resolver=find(lambda n:"DefaultResolver as snow::resolvers::CryptoResolver>::resolve_cipher" in n)
        # The actual linked resolver returns this dispatch table in RDX.
        tables={int(asm.split("#")[1].split()[0],16) for _,_,asm in self.code(resolver)
                if asm.startswith("lea") and "rdx,[rip" in asm}
        self.table,=tables
        if [self.image.relative[self.table+i] for i in (32,40,48)]!=[
                self.pc[name] for name in ("set","encrypt","decrypt")]:
            raise ValueError("different resolved cipher dispatch")
        self.known={}
        for name in ("send","open","adapter_seal","adapter_open","set"):
            for pc,raw,asm in self.code(self.pc[name]):
                self.known[pc]=name
                if name.startswith("adapter_") and asm.startswith("lea") and "rsi,[rip" in asm:
                    location=int(asm.split("#")[1].split()[0],16)
                    if self.image.load(location,32,4)!=bytes(32):
                        raise ValueError("different zeroization key")

    def code(self,pc):
        return self.image.code(pc,pc+self.image.sizes[pc])

    def replay(self,opening,cap,route):
        from chacha_block import Machine,STACK
        from decrypt_decision import step
        m=Machine(Executable(self.image))
        channel,kind,record,wire,scratch,obj=[0x57000000+i*0x10000 for i in range(6)]
        sp,end=STACK,0x60000000
        ident=int(cap==16)
        width=cap+13+ident
        dest_size=width-4
        scratch_size=width-int(route=="scratch_short")
        wire_size=width+20-int(route=="wire_short")
        for slot,target in {**self.image.relative,**self.image.irelative}.items():
            m.put(slot,8,target)
        for addr,size in ((channel,0x128),(sp-512,512),(obj,32),(scratch,width),(wire,width+20),(record,dest_size),(kind,9)):
            for i in range(size):
                m.arbitrary(addr+i)
        for name in ("rax","rbx","rcx","rdx","rsi","rdi","rbp",*(f"r{i}" for i in range(8,16))):
            m.cpu.symbolizeRegister(getattr(m.r,name))
        for i in (0,1,2):
            value=int((i==int(opening) and route=="used") or (i==2 and route=="failed"))
            m.put(channel+0x120+i,1,value)
        m.put(channel+0xb0,8,obj)
        m.put(channel+0xb8,8,self.table)
        m.put(kind,1,ident)
        prefix=(width+16-int(route=="prefix")).to_bytes(4,"big")
        if opening:
            m.cpu.setConcreteMemoryAreaValue(wire,prefix)
        m.put(sp,8,end)
        record_size=dest_size
        for i,value in enumerate((scratch_size,record if opening else wire,dest_size if opening else wire_size)):
            m.put(sp+8*(i+1),8,value)
        args=(channel,kind,cap,wire if opening else record,wire_size if opening else record_size,scratch)
        for name,value in zip(("rdi","rsi","rdx","rcx","r8","r9"),args):
            m.setreg(name,value)
        m.setreg("rsp",sp)
        if not opening:
            # Record length flows unchanged into the two codec summaries. The
            # pack summary applies only when validation accepted that record.
            record_length=m.a.variable(m.cpu.symbolizeRegister(m.r.r8))
        delivered_length=None
        stores=((sp-512,sp),(channel+0x120,channel+0x123),(obj,obj+32),(wire,wire+width+20))
        pc=self.pc["open" if opening else "send"]
        counts={"operation":0,"adapter":0,"set":0}
        calls=[]
        def registers(*names):
            return tuple(m.get(x) for x in names)
        def require(ok,label):
            if not ok:
                raise ValueError(label)
        while pc!=end:
            require(sum(counts.values())<400,"transport wrapper exceeded instruction bound")
            name=self.known.get(pc)
            if name is not None:
                if pc==self.pc["set"]:
                    rdi,rsi=registers("rdi","rsi")
                    require(rdi==obj,"cipher object changed")
                    if "install" in calls:
                        require(self.image.load(rsi,32,4)==bytes(32),"wrong key reset")
                        m.cpu.setConcreteMemoryAreaValue(rsi,bytes(32))
                        calls.append("reset")
                    else:
                        require(rsi==channel+32*int(opening),"wrong directional key")
                        calls.append("install")
                counts["set" if name=="set" else "adapter" if name.startswith("adapter_") else "operation"]+=1
                pc=step(m,pc,stores)
                continue
            label,=[n for n,v in self.pc.items() if v==pc]
            if label=="memset":
                dst,value,size=registers("rdi","rsi","rdx")
                require(value==0 and (dst,size) in ((scratch,scratch_size),(record,dest_size),(wire,wire_size)),"unexpected transport clear")
                m.cpu.setConcreteMemoryAreaValue(dst,bytes(size))
                calls.append(f"clear_{size}")
                pc=m.ret()
                m.setreg("rax",dst)
            elif label in ("accepts","pack","unpack"):
                if label=="unpack":
                    require(registers("rdi","rsi","rdx","rcx","r8","r9")==(kind,cap,scratch,width,record,dest_size),"wrong unpack")
                else:
                    require(registers("rdi","rsi","rdx")==(kind,cap,record),"wrong pack input")
                    m.require(m.cpu.getRegisterAst(m.r.rcx)==record_length,"wrong private record length")
                    if label=="pack":
                        require(registers("r8","r9")==(scratch,width),"wrong pack output")
                        for i in range(width):
                            m.arbitrary(scratch+i)
                calls.append(label)
                pc=m.ret()
                if label=="accepts":
                    m.setreg("al",int(route!="record_rejected"))
                elif label=="unpack":
                    m.setreg("rax",int(route!="record_rejected"))
                    delivered_length=m.a.variable(m.cpu.symbolizeRegister(m.r.rdx))
            elif label=="adapter_wipe":
                require(registers("rdi","rsi","rdx")==(channel+0x80,scratch,width),"wrong workspace wipe")
                calls.append("wipe")
                pc=m.ret()
            elif label in ("encrypt","decrypt"):
                require(label==("decrypt" if opening else "encrypt"),"wrong provider direction")
                pos=m.get("rsp")
                if opening:
                    result=m.get("rdi")
                    require(sp-512<=result<=sp-16,"wrong provider result")
                    require(registers("rsi","rdx","r8","r9")== (obj,0,0,wire+4),"wrong open nonce/AD/input")
                    expected=(width+16,scratch,width)
                    m.put(result,1,int(route=="auth_error"))
                    m.put(result+8,8,width)
                else:
                    require(registers("rdi","rsi","rcx","r8","r9")==(obj,0,0,scratch,width),"wrong seal nonce/AD/input")
                    expected=(wire+4,width+16)
                require(tuple(m.fixed(m.mem(pos+8*(i+1),8)) for i in range(len(expected)))==expected,"wrong AEAD lengths or destination")
                direction=channel+0x120+int(opening)
                require(m.fixed(m.mem(direction))==1 and m.fixed(m.mem(channel+0x122))==0,"nonce direction not consumed")
                m.equal(obj,[m.mem(channel+32*int(opening)+i) for i in range(32)],"wrong installed key bytes")
                if not opening or route!="auth_error":
                    start,count=(scratch,width) if opening else (wire+4,width+16)
                    for i in range(count):
                        m.arbitrary(start+i)
                calls.append(label)
                pc=m.ret()
                if not opening:
                    m.setreg("rax",width+16)
            else:
                raise ValueError(f"uncovered call {label}")
        success=route=="ok"
        require(m.get("al" if not opening else "rax")==int(success),"wrong wrapper result")
        entered=route in ("ok","auth_error") or opening and route=="record_rejected"
        consumed=entered or route in ("failed","used")
        require(m.fixed(m.mem(channel+0x120+int(opening)))==int(consumed),"wrong final use flag")
        require(m.fixed(m.mem(channel+0x121-int(opening)))==0,"other direction changed")
        require(m.fixed(m.mem(channel+0x122))==int(route in ("failed","used","auth_error")),"wrong final failure flag")
        if entered:
            expected=["install","decrypt" if opening else "encrypt","reset"]
            require([c for c in calls if c in ("install","encrypt","decrypt","reset")]==expected,"unexpected cipher sequence")
            m.equal(obj,[m.a.bv(0,8)]*32,"cipher key remained")
        else:
            require("install" not in calls,"unexpected AEAD call on rejection")
        if success and opening:
            m.require(m.cpu.getRegisterAst(m.r.rdx)==delivered_length,"different delivered record length")
        if opening and route in ("used","failed","auth_error"):
            require("wipe" in calls,"missing failed-open wipe")
        if success and not opening:
            require(bytes(m.fixed(m.mem(wire+i)) for i in range(4))==prefix,"wrong sealed frame prefix")
        return dict(instructions=counts,calls=calls)


def check(path,role):
    from check_admitted_ordering import NOISE_AEAD_RECEIPT
    provider_receipt(path,role,NOISE_AEAD_RECEIPT)
    sys.path.append(str(PRIOR))
    model=Transport(path)
    out={}
    for kind,cap in (("request",1052),("response",16)):
        opening=(role=="service")== (kind=="request")
        routes=["ok","used","failed","wire_short","scratch_short","record_rejected"]
        if opening:
            routes+=["prefix","auth_error"]
        out[kind]={r:model.replay(opening,cap,r) for r in routes}
    # Replace the transport caller's XOR EDX,EDX with MOV DL,1. Both
    # still fit in two bytes. The wrapper must reject the altered nonce.
    for name,offset,opening,cap in (("send",0x112,False,16),("open",0x11e,True,1052)):
        address=model.pc[name]+offset
        start=model.image.offset(address,2,5)
        original=model.image.data
        if original[start:start+2]!=bytes.fromhex("31d2"):
            raise ValueError("missing nonce control site")
        changed=bytearray(original)
        changed[start:start+2]=bytes.fromhex("b201")
        model.image.data=bytes(changed)
        try:
            model.replay(opening,cap,"ok")
        except ValueError as err:
            if str(err) not in ("data-dependent address or control flow","wrong open nonce/AD/input","wrong seal nonce/AD/input"):
                raise
        else:
            raise ValueError("accepted a changed transport nonce")
        finally:
            model.image.data=original
    return out


def inputs():
    here=Path(__file__).resolve().parent
    return {name:digest(here/name) for name in ("check_noise_transport_count.py","noise-aead-count-evidence.json")}


def check_enrolled(path,role,receipt_pin,provider_pin):
    from check_chacha_payload_count import pins
    receipt=Path(__file__).with_name("noise-transport-count-evidence.json")
    if digest(receipt)!=receipt_pin:
        raise ValueError("different replayed Noise transport receipt")
    data=json.loads(receipt.read_bytes())
    if data["inputs_sha256"]!=inputs() or digest(path)!=pins()[role]:
        raise ValueError("different enrolled transport inputs")
    provider_receipt(path,role,provider_pin)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("service",type=Path)
    p.add_argument("client",type=Path)
    args=p.parse_args()
    result={role:check(getattr(args,role),role) for role in ("service","client")}
    result["inputs_sha256"]=inputs()
    print(json.dumps(result,indent=2))
