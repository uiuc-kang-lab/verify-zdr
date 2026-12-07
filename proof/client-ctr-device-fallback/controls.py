"""Each mutation changes one original instruction and must fail its semantic check."""
from execution import Slice, require
import gates,devices,issue

def native(raw):
    cases=[
        ("lower Linux minor cutoff",0x4f7e70,"1f200071","1f1c0071",lambda b:gates.version(b,"four early",True),"pc at step"),
        ("lose readiness when attachment fails",0x4f7e14,"b6623539","bf623539",lambda b:gates.ready(b,"marker attachment refused"),"pc at step"),
        ("accept zero readiness result",0x4f7f5c,"ff060071","ff020071",lambda b:gates.qualify(b,False),"pc at step"),
        ("admit different file type",0x4f8008,"1f010871","1f011071",lambda b:devices.select(b,1,"mode"),"wrong descriptor admission"),
        ("credit bytes as bits",0x4f80a0,"c2f27dd3","e20316aa",lambda b:devices.step(b,"partial"),"updated pool bit count"),
        ("reduce device progress retry allowance",0x4f80b4,"7c008052","5c008052",lambda b:devices.step(b,"partial"),"x28 at step"),
        ("omit last device path",0x4f8174,"1f0f00f1","1f0b00f1",lambda b:devices.next_device(b,2,False),"pc at step"),
        ("replace address XOR after device success",0x446ef8,"8b010b4a","8b010b2a",lambda b:issue.joined(b,"split device suffix"),"seed from joined source"),
    ]
    seg=Slice(raw,gates.COLD).segments
    out={}
    for name,pc,old,new,fn,want in cases:
        [off]=[o+pc-va for va,_,o,n,f in seg if f==5 and va<=pc and pc+4<=va+n]
        require(raw[off:off+4].hex()==old,"wrong baseline "+name)
        data=bytearray(raw);data[off:off+4]=bytes.fromhex(new)
        try:fn(bytes(data))
        except ValueError as e:
            reason=str(e)
            if reason.startswith("unproved "):
                require("solver status 1:" in reason,"missing mutation counterexample")
                reason=reason.removeprefix("unproved ")
            require(reason.startswith(want),f"incorrect rejection for {name}: {reason[:100]}")
        else:raise ValueError("accepted native mutant "+name)
        out[name]=dict(pc=hex(pc),original=old,replacement=new,diagnosis=want)
    return out
