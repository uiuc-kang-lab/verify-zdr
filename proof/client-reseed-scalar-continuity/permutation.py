"""A symbolic left inverse for the precise AES forward function used by the native proofs."""
import hashlib
from functools import reduce
from operator import xor
from execution import require
import fips

# FIPS 197, Table 4, ordered by high nibble then low nibble.
SBOX=bytes.fromhex("""
637c777bf26b6fc53001672bfed7ab76 ca82c97dfa5947f0add4a2af9ca472c0
b7fd9326363ff7cc34a5e5f171d83115 04c723c31896059a071280e2eb27b275
09832c1a1b6e5aa0523bd6b329e32f84 53d100ed20fcb15b6acbbe394a4c58cf
d0efaafb434d338545f9027f503c9fa8 51a3408f929d38f5bcb6da2110fff3d2
cd0c13ec5f974417c4a77e3d645d1973 60814fdc222a908846eeb814de5e0bdb
e0323a0a4906245cc2d3ac629195e479 e7c8376d8dd54ea96c56f4ea657aae08
ba78252e1ca6b4c6e8dd741f4bbd8b8a 703eb5664803f60e613557b986c11d9e
e1f8981169d98e949b1e87e9ce5528df 8ca1890dbfe6426841992d0fb054bb16
""")


class LinearBits:
    """One integer mask denotes XOR of distinct formal input bits over GF(2)."""
    def __init__(self):
        self.next_bit=0
        self.by_input={}
        self.inverse={}

    def fresh_byte(self):
        bits=tuple(1<<(self.next_bit+j) for j in range(8))
        self.next_bit+=8
        return bits

    @staticmethod
    def add(*terms):return tuple(reduce(xor,col) for col in zip(*terms))

    @staticmethod
    def times2(x):
        hi=x[7]
        return (hi,x[0]^hi,x[1],x[2]^hi,x[3]^hi,x[4],x[5],x[6])

    def sub(self,x):
        if x not in self.by_input:
            b=self.fresh_byte();self.by_input[x]=b;self.inverse[b]=x
        return self.by_input[x]

    def inv_sub(self,x):
        require(x in self.inverse,"inverse byte lacks an authentic forward S-box producer")
        return self.inverse[x]


def coefficient(a,byte,c):
    powers=[]
    while c:
        if c&1:powers.append(byte)
        byte=a.times2(byte);c>>=1
    return a.add(*powers)


def decode(a,keys,ct,coeffs):
    state=list(ct)
    for j in range(14,0,-1):
        state=[a.add(b,k) for b,k in zip(state,keys[16*j:16*j+16])]
        if j<14:
            mixed=[]
            for i in range(0,16,4):
                col=state[i:i+4]
                for k in range(4):
                    mixed.append(a.add(*(coefficient(a,b,c) for b,c in zip(col[k:]+col[:k],coeffs))))
            state=mixed
        state=[a.inv_sub(state[r+4*((c-r)%4)]) for c in range(4) for r in range(4)]
    return [a.add(b,k) for b,k in zip(state,keys[:16])]


def prove(numeric,forward=None,table=SBOX,coeffs=(14,11,13,9)):
    # Independently connect finite byte substitution and symbolic xtime to the
    # concrete operations from the physical AES parent before using inverse laws.
    require(len(table)==len(set(table))==256,"AES substitution must have 256 distinct images")
    require(bytes(numeric.sub(i) for i in range(256))==table,"different concrete AES substitution")
    for byte in range(256):
        bits=[(byte>>j)&1 for j in range(8)]
        result=sum(v<<j for j,v in enumerate(LinearBits.times2(bits)))
        require(result==fips.double(byte),"different GF(2^8) coefficient")
    a=LinearBits()
    keys=[a.fresh_byte() for _ in range(240)]
    plain=[a.fresh_byte() for _ in range(16)]
    cipher=(forward or fips.encrypt)(a,keys,plain)
    require(decode(a,keys,cipher,coeffs)==plain,"left inverse fails on independent input or key bits")
    return dict(input_bits=128,independent_schedule_bits=1920,rounds=14,inverted_substitutions=len(a.inverse),
                byte_table_cases=256,doubling_cases=256,table_sha256=hashlib.sha256(table).hexdigest(),
                conclusion="left inverse for every input block and every fixed 15-round-key table")
