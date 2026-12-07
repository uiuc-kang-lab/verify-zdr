"""Independently mutate one linked instruction or loaded constant per control."""
import allocation
from execution import Slice,require
import instance,setup_path,cold_key


def controls(raw):
    segments=Slice(raw,instance.ENTRY).segments
    checks=(
        ("change fresh EVP IV-width sentinel",0x402f04,"086c00b9","1f6c00b9",
         lambda r:allocation.run(r,192,16,False,False),"returned EVP/default zero allocation"),
        ("leave an old counter word",0x4f1d50,"4043853c","1f2003d5",instance.run,"initial raw V is all zero"),
        ("start at counter two",0x4f1d7c,"08050011","08090011",instance.run,"first big endian counter"),
        ("use entropy pointer for personalization",0x4f1db0,"e30315aa","e30317aa",instance.run,"x3 at step"),
        ("omit terminal BCC xor",0x4f2dd4,"201c206e","201ca14e",instance.run,"initial BCC 7 input lane"),
        ("install final key twice into ECB",0x4f2c50,"600640f9","600240f9",instance.run,"x0 at step"),
        ("shorten built-in personalization",0x4ef900,"a8038052","88038052",setup_path.common,"x6 at step"),
        ("do not assign first generate count",0x4efb30,"68ba00b9","7fba00b9",setup_path.common,"first generation count"),
        ("read wrong fixed derivation key",0x4f373c,"63d42291","63d02291",lambda r:setup_path.configure(r,7),"x3 at step"),
        ("discard recovered EVP key width",0x40791c,"680200b9","7f0200b9",lambda r:cold_key.run(r,1),"cache holds selected width"),
        ("mutate fixed BCC key byte",0x3058b5,"00","ff",lambda r:setup_path.configure(r,7),"different linked fixed BCC key"),
    )
    out={}
    for name,pc,old,new,check,diagnostic in checks:
        expected=bytes.fromhex(old);replacement=bytes.fromhex(new)
        [off]=[o+pc-base for base,_,o,n,f in segments if f in (4,5) and base<=pc and pc+len(expected)<=base+n]
        require(raw[off:off+len(expected)]==expected,"wrong mutation placement: "+name)
        mutant=bytearray(raw);mutant[off:off+len(expected)]=replacement
        try:check(bytes(mutant))
        except ValueError as e:require(str(e).startswith(diagnostic),"wrong rejection for "+name+": "+str(e))
        else:raise ValueError("accepted mutation "+name)
        out[name]=dict(address=hex(pc),expected=old,replacement=new,rejection=diagnostic)
    return out
