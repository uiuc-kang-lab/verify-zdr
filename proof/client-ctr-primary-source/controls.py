"""Require independent semantic failures after small changes to the original ARM64 words."""
from execution import Slice, require
import bootstrap
import collection

def run(raw):
    def boot(r):return bootstrap.boot(r,"issued")
    def collect(r):return collection.run(r,"partial")
    cases=[
        ("ready flag is zero",0x4f6d94,"29008052","09008052",lambda r:bootstrap.seed_source(r,"ready"),"ready seed source state"),
        ("change reported strength",0x4f70c0,"01808052","01408052",boot,"x10 at step"),
        ("change syscall number",0x4f7da0,"c0228052","a0228052",collect,"x8 at step"),
        ("request a nonzero syscall flag",0x4f7dac,"e3031f2a","23008052",collect,"x2 at step"),
        ("credit bytes instead of bits",0x4f7d44,"c2f27dd3","e20316aa",collect,"eight accounted bits"),
        ("reset retry budget to two",0x4f7d58,"78008052","58008052",collect,"x24 at step"),
        ("replace address xor by OR",0x446ef8,"8b010b4a","8b010b2a",boot,"unpublished buffer has exact address mask"),
        ("truncate address mix",0x4efebc,"07018052","e7008052",boot,"x7 at step"),
        ("lose the primary generation counter",0x4efb30,"68ba00b9","7fba00b9",boot,"initial generate count"),
    ]
    segments=Slice(raw,bootstrap.START).segments
    out={}
    for name,pc,old,new,check,reason in cases:
        [off]=[o+pc-va for va,_,o,n,f in segments if f==5 and va<=pc<va+n-3]
        require(raw[off:off+4].hex()==old,"control original differs "+name)
        data=bytearray(raw)
        data[off:off+4]=bytes.fromhex(new)
        try:check(bytes(data))
        except ValueError as e:
            diagnostic=str(e)
            if diagnostic.startswith("unproved "):
                require("solver status 1:" in diagnostic,"mutation needs a satisfiable counterexample")
                diagnostic=diagnostic.removeprefix("unproved ")
            require(diagnostic.startswith(reason),"different control diagnostic for "+name+": "+diagnostic[:160])
        else:raise ValueError("accepted control "+name)
        out[name]=dict(pc=hex(pc),original=old,replacement=new,rejection=reason)
    return out
