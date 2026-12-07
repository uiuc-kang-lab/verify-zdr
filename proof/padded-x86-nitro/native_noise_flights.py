"""Replay the measured x86 Noise read, write and Split against independent primitives."""
from contextlib import contextmanager
import ctypes
import hashlib
import hmac
import mmap
import re
import struct

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

from noise_split import SPLIT, TABLE


@contextmanager
def measured_image(raw,relocs,cache_slots):
    # The caller has checked the executable digest. Load its PT_LOAD segments
    # and apply its relative relocations at the same offsets as the ELF loader.
    pos=struct.unpack_from("<Q",raw,32)[0]
    stride,entries=struct.unpack_from("<HH",raw,54)
    segments=[]
    for i in range(entries):
        kind,flags,offset,vaddr,_,filesz,memsz,_=struct.unpack_from("<II6Q",raw,pos+stride*i)
        if kind==1:
            segments.append((vaddr,offset,filesz,memsz,flags))
    extent=max(v+n for v,_,_,n,_ in segments)
    with mmap.mmap(-1,extent,prot=mmap.PROT_READ|mmap.PROT_WRITE) as image:
        base=ctypes.addressof(ctypes.c_char.from_buffer(image))
        for v,offset,n,_,_ in segments:
            image[v:v+n]=raw[offset:offset+n]
        for line in relocs.splitlines():
            if "R_X86_64_" in line:
                match=re.fullmatch(r"\s*([\da-f]+)\s+[\da-f]+\s+R_X86_64_RELATIVE\s+([\da-f]+)\s*",line)
                if match is None:
                    raise ValueError("unsupported service relocation")
                slot,target=(int(x,16) for x in match.groups())
                struct.pack_into("<Q",image,slot,base+target)
        for addr in cache_slots:
            image[addr]=1
        protect=ctypes.CDLL(None,use_errno=True).mprotect
        protect.argtypes=(ctypes.c_void_p,ctypes.c_size_t,ctypes.c_int)
        for v,_,_,n,flags in segments:
            start=v & -mmap.PAGESIZE
            prot=(mmap.PROT_READ if flags&4 else 0)|(mmap.PROT_WRITE if flags&2 else 0)|(mmap.PROT_EXEC if flags&1 else 0)
            if protect(base+start,v+n-start,prot):
                raise OSError(ctypes.get_errno(),"mprotect")
        yield base


def replay(raw,relocs,read_entry,write_entry):
    with measured_image(raw,relocs,(0x9b2028,0x9b2029,0x9b202b)) as base:
        return flights(base,read_entry,write_entry)


def flights(base,read_entry,write_entry):
    ptr,num=ctypes.c_void_p,ctypes.c_size_t
    write=ctypes.CFUNCTYPE(ctypes.c_ubyte,ptr,ptr,ptr,ptr,ptr)(base+write_entry)
    read=ctypes.CFUNCTYPE(None,ptr,ptr,ptr,ptr,ptr,num)(base+read_entry)
    split=ctypes.CFUNCTYPE(None,ptr,ptr,ptr,ctypes.c_uint)(base+SPLIT)
    digest=lambda data: hashlib.sha256(data).digest()
    def expand(ck,data):
        prk=hmac.digest(ck,data,"sha256")
        first=hmac.digest(prk,b"\x01","sha256")
        return first,hmac.digest(prk,first+b"\x02","sha256")
    def public(key):
        return key.public_key().public_bytes(Encoding.Raw,PublicFormat.Raw)
    def provider():
        objects=[ctypes.create_string_buffer(n) for n in (64,112,32)]
        methods=(ptr*8)()
        for i,(obj,table) in enumerate(zip(objects,(0x9ae8f8,TABLE,0x9aea08)),1):
            methods[2*i]=ctypes.addressof(obj)
            methods[2*i+1]=base+table
        return methods,objects

    for seed in range(16):
        left,left_objects=provider()
        right,right_objects=provider()
        private=[digest(bytes([seed,i])) for i in range(3)]
        keys=[X25519PrivateKey.from_private_bytes(s) for s in private]
        ck=b"Noise_NK_25519_ChaChaPoly_SHA256"
        transcript=digest(digest(ck+digest(bytes([seed])))+public(keys[1]))
        initiator=ctypes.create_string_buffer(ck+transcript,64)
        responder=ctypes.create_string_buffer(ck+transcript,64)
        for sender,receiver,w,r,ws,rs,local,remote in (
                (left,right,initiator,responder,private[0],private[1],keys[0],keys[1]),
                (right,left,responder,initiator,private[2],private[0],keys[2],keys[0])):
            ad=digest(transcript+public(local))
            ck,key=expand(ck,local.exchange(remote.public_key()))
            tag=ChaCha20Poly1305(key).encrypt(bytes(12),b"",ad)
            transcript=digest(ad+tag)
            packet=ctypes.create_string_buffer(48)
            if write(sender,w,ws,public(remote),packet)!=1 or packet.raw!=public(local)+tag or w.raw!=ck+transcript:
                raise ValueError("native write flight mismatch")
            result=ctypes.create_string_buffer(33)
            read(result,receiver,r,rs,packet,48)
            if result.raw!=b"\x01"+public(local) or r.raw!=ck+transcript:
                raise ValueError("native read flight mismatch")
        first,second=expand(ck,b"")
        for p,s,role,expected in ((left,initiator,1,first+second),(right,responder,0,second+first)):
            out=ctypes.create_string_buffer(64)
            split(out,p,s,role)
            if out.raw!=expected or s.raw!=bytes(64):
                raise ValueError("native session traffic keys")
    return 16
