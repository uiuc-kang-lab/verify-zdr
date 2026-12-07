"""Verify the measured initializer's carries and stored squared Poly1305 key."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import struct
import tempfile

from triton import MemoryAccess
from chacha_block import HERE, OUTPUT, STACK, equal
import poly1305_key as key
import poly1305_product as mul

B = 1<<26
P = (1<<130)-5
HELPERS = ((0x55170,0x551de),(0x56b50,0x56be1),(0x57690,0x57850))
RETURN = 0x60000000


def carry_chain(values, parts):
    a,b,c,d,e = values
    a,ca = parts(a)
    b,cb = parts(b)
    c,cc = parts(c)
    d,cd = parts(d+cc)
    return [a,b+ca,c+cb,d,e+cd]


def reduce(values, parts):
    t=carry_chain(values,parts)
    t[4],top=parts(t[4])
    t[0]+=5*top
    return carry_chain(t,parts)


def reduction_bounds():
    # With carries treated as independent integer variables the residual is a
    # linear form. Evaluate each coefficient, including each original digit.
    def value(digits):
        return sum(v*B**i for i,v in enumerate(digits))
    for k in range(14):
        basis=[int(i==k) for i in range(14)]
        carries=iter(basis[5:])
        def split(x):
            q=next(carries)
            return x-B*q,q
        output=reduce(basis[:5],split)
        if list(carries) or value(basis[:5])-value(output)!=basis[9]*P:
            raise ValueError("carry propagation changed the field element")
    if 21*(B-1)**2 >= 1<<57:
        raise ValueError("square coefficient bound")
    caps=reduce([(1<<57)-1]*5,lambda x:(min(x,B-1),x//B))
    if max(caps)>=1<<27 or 5*max(caps)>=1<<32:
        raise ValueError("reduced square exceeds multiplier input bound")
    return caps


def check(raw):
    m,prepared = key.check(raw)
    a = m.a
    add_key = [m.mem(prepared+i,4) for i in range(0,32,4)]
    first = [m.mem(prepared+i,4) for i in range(32,96,4)]
    out = m.get("rdi")
    # A square's five checked product coefficients are each below 2^57.
    # The three spare lanes have no constraints.
    ts=[]
    for i in range(8):
        size=57 if i<5 else 64
        v=a.variable(m.cpu.newSymbolicVariable(size))
        word=a.zx(64-size,v)
        m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(word), MemoryAccess(out+8*i,8))
        ts.append(word)
    pc=m.ret()
    if pc!=0x57002:
        raise ValueError("wrong square continuation")
    m.cpu.setConcreteMemoryAreaValue(0x990120,raw[0x990120:0x990140])
    m.put(0x9b1ec8,8,0xa8023)
    reads=((STACK-1504,STACK+8),(0x990120,0x990140),(0x9b1ec8,0x9b1ed0))
    writes=((STACK-1504,STACK),(OUTPUT,OUTPUT+0x240))
    count,_=mul.execute(m,pc,RETURN,((pc,0x5768e),(0xa8023,0xa8055),*HELPERS),reads,writes)
    if m.get("rax")!=OUTPUT or m.get("rsp")!=STACK+8:
        raise ValueError("incorrect constructor return")
    # Work at double the machine width to check the actual stored value,
    # including carries that could otherwise have been lost before narrowing.
    wide=[a.zx(64,v) for v in ts[:5]]
    reduced=reduce(wide,lambda x:(x&a.bv(B-1,128),a.bvlshr(x,a.bv(26,128))))
    limbs=[a.extract(31,0,x) for x in reduced]
    for x in reduced:
        equal(m,[a.extract(127,27,x)],[a.bv(0,101)],"reduced limb width")
    expected=limbs+[x*5 for x in limbs[2:]]+[limbs[1]*5]*8
    for offset,words,label in ((0x140,add_key,"addition key"),(0x160,first,"first multiplier"),
                               (0x1a0,expected,"squared multiplier")):
        equal(m,[m.mem(OUTPUT+offset+4*i,4) for i in range(len(words))],words,label)
    equal(m,[m.mem(OUTPUT),m.mem(OUTPUT+0x220,8),m.mem(OUTPUT+0x228)],
          [a.bv(0,8),a.bv(0,64),a.bv(0,8)],"initial accumulator and buffer flags")
    tag=OUTPUT+0x1000
    m.setreg("rsp",STACK)
    m.put(STACK,8,RETURN)
    m.setreg("rsi",OUTPUT)
    m.setreg("rdi",tag)
    mul.execute(m,0x55cf0,RETURN,((0x55cf0,0x56936),),
                ((OUTPUT,OUTPUT+0x240),(STACK-600,STACK+8)),
                ((OUTPUT,OUTPUT+0x240),(STACK-600,STACK),(tag,tag+16)))
    equal(m,[m.mem(tag+4*i,4) for i in range(4)],add_key[::2],"empty message tag")
    return count


def native(raw):
    """Exercise the constructor and linked callees together with the cached AVX2 bit."""
    keys=[bytes(32),bytes([255])*32]
    keys.extend((1<<i).to_bytes(32,"little") for i in range(256))
    keys.extend(hashlib.sha256(f"public-poly-key-{i}".encode()).digest() for i in range(32))
    lengths=(0,1,15,16,17,31,32,33,47,48,49,63,64,65,127,128,129,257,16405,61454)
    cases=[(k,hashlib.shake_256(k).digest(lengths[i%len(lengths)])) for i,k in enumerate(keys)]
    cases.append((bytes.fromhex("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b"),
                  b"Cryptographic Forum Research Group"))
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        base=0x55140
        asm=['.text','.balign 64','image:']
        for lo,hi in ((base,0x5804f),(0xa8023,0xa8055),(0xb5340,0xb5370),(0xbaa58,0xbaa68),
                      (0x4ab6e8,0x4ab6f4),(0x98fd20,key.TABLE[1])):
            name=f"section-{lo:x}.bin"
            (work/name).write_bytes(raw[lo:hi])
            asm.extend([f".org image+{lo-base}",f'.incbin "{name}"'])
        for slot,target in ((0x9b1940,mul.ENTRY),(0x9b1ec8,0xa8023)):
            asm.extend([f".org image+{slot-base}",f".quad image+{target-base}"])
        asm.extend([f".org image+{0x9b2029-base}",".byte 1",".global initialize",
                    f".set initialize,image+{0x56ee0-base}",
                    ".global process_block",f".set process_block,image+{0x551e0-base}",
                    ".global finish",f".set finish,image+{0x55cf0-base}",'.section .note.GNU-stack,"",@progbits'])
        (work/"native.S").write_text("\n".join(asm)+"\n")
        (work/"main.c").write_text("""
#include <stdio.h>
#include <string.h>
void *initialize(void *, const unsigned char *);
void process_block(void *, const unsigned char *, unsigned);
void *finish(unsigned char *, void *);
int main(void) {
    _Alignas(32) unsigned char state[0x240], key[32];
    if (!__builtin_cpu_supports("avx2")) return 1;
    unsigned size;
    unsigned char block[16], tag[16];
    while (fread(key, 1, 32, stdin) == 32) {
        if (fread(&size, sizeof(size), 1, stdin) != 1) return 1;
        memset(state, 0xa5, sizeof(state));
        if (initialize(state, key) != state) return 1;
        if (fwrite(state+0x140, 1, 160, stdout) != 160) return 1;
        while (size) {
            unsigned n = size < 16 ? size : 16;
            memset(block, 0, sizeof(block));
            if (fread(block, 1, n, stdin) != n) return 1;
            if (n < 16) block[n] = 1;
            process_block(state, block, n < 16);
            size -= n;
        }
        if (finish(tag, state) != tag || fwrite(tag, 1, 16, stdout) != 16) return 1;
    }
    return ferror(stdin);
}
""")
        subprocess.run(["cc","-no-pie","native.S","main.c","-o","native"],cwd=work,check=True)
        result=subprocess.check_output([work/"native"],input=b"".join(k+struct.pack("<I",len(msg))+msg for k,msg in cases))
    if len(result)!=176*len(cases):
        raise ValueError("wrong native state extent")
    for i,(data,msg) in enumerate(cases):
        cells=struct.unpack_from("<40I",result,i*176)
        r=int.from_bytes(data[:16],"little")&key.CLAMP
        if cells[:8:2]!=struct.unpack("<4I",data[16:]) or any(cells[1:8:2]):
            raise ValueError("native additive key mismatch")
        for off,expected in ((8,r),(24,r*r%P)):
            limbs=cells[off:off+5]
            val=sum(x*B**j for j,x in enumerate(limbs))
            if val%P!=expected or max(limbs)>=1<<27:
                raise ValueError("native multiplier field mismatch")
            if cells[off+5:off+16]!=tuple(5*x for x in limbs[2:])+(5*limbs[1],)*8:
                raise ValueError("native precomputed multiple mismatch")
        acc=0
        for j in range(0,len(msg),16):
            block=int.from_bytes(msg[j:j+16]+bytes([1]),"little")
            acc=((acc+block)*r)%P
        tag=((acc+int.from_bytes(data[16:],"little"))%(1<<128)).to_bytes(16,"little")
        if result[176*i+160:176*i+176]!=tag:
            raise ValueError(f"native tag differs for public case {i}, length {len(msg)}: {result[176*i+160:176*i+176].hex()} expected {tag.hex()}")
    if tag.hex()!="a8061dc1305136c6c22b8baf0c0127a9":
        raise ValueError("RFC 8439 vector mismatch")
    return dict(keys_and_messages=len(cases),message_lengths=sorted({len(msg) for _,msg in cases}),
                rfc8439_tag=tag.hex())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path=parser.parse_args().service
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,dest in ((0x9b1940,0x57a90),(0x9b1ec8,0xa8023)):
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{dest:x}$",relocs,re.M):
            raise ValueError("unexpected constructor relocation")
    square_machine,_=key.check(raw)
    result=dict(key_preparation=key.verify(raw),multiplier=mul.verify(raw),
                square=mul.product(raw,square_machine),service_sha256=digest,instructions_after_square=check(raw),limb_bounds=reduction_bounds(),
                native=native(raw),linear_identity_coefficients=14, empty_message_tag_verified=True)
    # Replacing the modulus fold's left shift by one changes 5*t into 3*t.
    addr=0x55178
    if raw[addr]!=2:
        raise ValueError("wrong carry mutation site")
    changed=bytearray(raw)
    changed[addr]=1
    try:
        check(bytes(changed))
    except ValueError as exc:
        if not str(exc).startswith("squared multiplier word"):
            raise
    else:
        raise ValueError("accepted wrong carry fold")
    result["rejected_mutation"]=hex(addr)
    result["inputs_sha256"]={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in
        ("poly1305_init.py","poly1305_product.py","poly1305_key.py","chacha_block.py","entropy.py","stream_route.py")}
    print(json.dumps(result,indent=2))
