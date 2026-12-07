"""Stream FIPS-padded blocks and recover a compression witness from a submitted pair."""
from itertools import zip_longest
import re
from struct import pack,unpack

IV=bytes.fromhex("6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19")
MASK=(1<<32)-1

def blocks(previous,part):
    if type(previous) is not bytes or len(previous)!=32 or type(part) is not bytes:raise ValueError("invalid public pair")
    n=len(part)+32
    if n>=1<<61:raise ValueError("message too long for FIPS 180-4")
    head=previous+part[:32]
    if len(head)==64:yield head
    cursor=min(32,len(part))
    while cursor+64<=len(part):
        yield part[cursor:cursor+64];cursor+=64
    tail=(part[cursor:] if len(head)==64 else head)+b"\x80"
    tail+=bytes((-n-9)%64)+(8*n).to_bytes(8,"big")
    for i in range(0,len(tail),64):yield tail[i:i+64]

def round_constants(path):
    text=path.read_text().split("let sha256_ch =",1)[0]
    values=[int(z,16) for z in re.findall(r"0x[0-9a-f]{8}",text)]
    if len(values)!=64:raise ValueError("different linked SHA-256 round table")
    return values

def compression(constants,point):
    state,block=point
    a,b,c,d,e,f,g,h=initial=unpack(">8I",state);w=list(unpack(">16I",block))
    def rot(x,n):return ((x>>n)|(x<<(32-n)))&MASK
    for i in range(16,64):
        x=w[i-15];y=w[i-2]
        w.append((w[i-16]+(rot(x,7)^rot(x,18)^(x>>3))+w[i-7]+(rot(y,17)^rot(y,19)^(y>>10)))&MASK)
    for k,word in zip(constants,w,strict=True):
        t1=h+(rot(e,6)^rot(e,11)^rot(e,25))+((e&f)^((~e)&g))+k+word
        t2=(rot(a,2)^rot(a,13)^rot(a,22))+((a&b)^(a&c)^(b&c))
        a,b,c,d,e,f,g,h=(t1+t2)&MASK,a,b,c,(d+t1)&MASK,e,f,g
    return pack(">8I",*((x+y)&MASK for x,y in zip(initial,(a,b,c,d,e,f,g,h))))

def extract(compress,iv,x,y):
    left=right=iv;last_left=last_right=merge=None;calls=0
    for a,b in zip_longest(blocks(*x),blocks(*y)):
        if a is not None:
            last_left=(left,a);left=compress(last_left);calls+=1
        if b is not None:
            last_right=(right,b);right=compress(last_right);calls+=1
        if a is not None and b is not None and last_left!=last_right and left==right:
            merge=(last_left,last_right)
    if left!=right or x==y:return None,calls
    if last_left!=last_right:return (last_left,last_right),calls
    if merge is None:raise ValueError("collision without a distinct compression pair")
    return merge,calls
