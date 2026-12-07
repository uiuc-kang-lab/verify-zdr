"""Change individual original instructions and require the corresponding semantic failure."""
from execution import Slice,require
import issuance,parent_draw


def native(raw):
    def algorithm(r):return parent_draw.run(r,"ordinary")
    def issued(r):return issuance.run(r,"returned")
    tests=[
        ("wrong address in parent additional input",0x4ef408,"a00f00f9","a10f00f9",issued,"parent address in its caller frame"),
        ("pass seven parent-address bytes",0x4ef458,"06018052","e6008052",issued,"x6 at step"),
        ("lose the successful seed pointer",0x4ef464,"770200f9","7f0200f9",issued,"publish buffer only"),
        ("do not clear failed 48-byte output",0x41f0c0,"1f8400f8","018400f8",lambda r:issuance.run(r,"algorithm failure"),
         "all 48 provisional seed bytes cleared"),
        ("keep address length after common reseed",0x4ef71c,"f5031faa","f50315aa",lambda r:issuance.run(r,"reseed then returned"),
         "x4 at step"),
        ("start parent two counters later",0x4f2000,"08050011","08090011",algorithm,"preincrement at exact update"),
        ("drop the cached-input sentinel",0x4f22e4,"e20317aa","e2031faa",algorithm,"x2 at step"),
        ("omit terminal DF lane xor",0x4f2dd4,"201c206e","201ca14e",algorithm,"BCC 3 original input lane"),
        ("install working key twice into ECB",0x4f2c50,"600640f9","600240f9",algorithm,"x0 at step"),
        ("leave second working-key half unmixed",0x4f2b7c,"201c206e","001ca04e",algorithm,"original working ECB key"),
    ]
    segments=Slice(raw,parent_draw.ENTRY).segments
    out={}
    for label,pc,original,replacement,check,message in tests:
        [at]=[o+pc-va for va,_,o,n,flags in segments if flags==5 and va<=pc and pc+4<=va+n]
        require(raw[at:at+4]==bytes.fromhex(original),"mutation not at original instruction "+label)
        data=bytearray(raw);data[at:at+4]=bytes.fromhex(replacement)
        try:check(bytes(data))
        except ValueError as err:require(str(err).startswith(message),"incorrect rejection "+label+": "+str(err))
        else:raise ValueError("accepted native mutation "+label)
        out[label]=dict(pc=hex(pc),original=original,replacement=replacement,rejection=message)
    return out
