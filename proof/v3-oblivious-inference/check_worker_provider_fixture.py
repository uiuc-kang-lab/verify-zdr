"""Evaluate the enrolled ChaChaPoly provider on concrete public regression vectors."""
import ctypes
import mmap
from hashlib import sha256

from check_genuine_entry import DIRECT_CLIENT,require
from check_genuine_entry_copies import TUNING
from check_stack_response_wire import PIN as STACK_CLIENT

ENCRYPT=0xd134d0
DECRYPT=0xd13180


class Provider:
    def __init__(self,image):
        pin=sha256(image.data).hexdigest()
        if pin==DIRECT_CLIENT:
            copy,fill=(0xeacaf8,0xdc04c0,0xdc6210),(0xeacb00,0xdc0e60,0xdc83c0)
            tuning,features,hash_slot=TUNING,0xeb2c84,0xeabb80
            enc,dec,self.prepare_pc=ENCRYPT,DECRYPT,0xa8a1b0
        elif pin==STACK_CLIENT:
            copy,fill=(0xeadb18,0xdc14c0,0xdc7210),(0xeadb20,0xdc1e60,0xdc93c0)
            tuning,features,hash_slot=(0xeb4728,0xeb4738,0xeb9d00),0xeb3ca4,0xeacb80
            enc,dec,self.prepare_pc=0xd144d0,0xd14180,0xa8b1a0
        else:
            raise ValueError("different fixture provider")
        loads=[ph for ph in image.loads if ph[0]==1]
        size=max(base+mem for _,_,_,base,_,_,mem,_ in loads)
        self.mapping=mmap.mmap(-1,size,prot=mmap.PROT_READ|mmap.PROT_WRITE)
        self.base=ctypes.addressof(ctypes.c_char.from_buffer(self.mapping))
        for _,_,off,base,_,n,_,_ in loads:
            self.mapping[base:base+n]=image.data[off:off+n]
        reloc=dict(image.relative)
        for slot,resolver,target in (copy,fill):
            require(image.irelative[slot]==resolver,"different provider memory resolver")
            reloc[slot]=target
        for slot,target in reloc.items():
            self.mapping[slot:slot+8]=(self.base+target).to_bytes(8,"little")
        for slot in tuning:
            self.mapping[slot:slot+8]=(4096).to_bytes(8,"little")
        self.mapping[features:features+2]=bytes([1,1])
        self.mapping[features+3]=1
        libc=ctypes.CDLL(None,use_errno=True)
        for _,flags,_,base,_,_,mem,_ in loads:
            page=base//mmap.PAGESIZE*mmap.PAGESIZE
            prot=((mmap.PROT_READ if flags&4 else 0)|(mmap.PROT_WRITE if flags&2 else 0)
                  |(mmap.PROT_EXEC if flags&1 else 0))
            require(libc.mprotect(ctypes.c_void_p(self.base+page),ctypes.c_size_t(base-page+mem),prot)==0,
                    "unable to protect fixture provider segment")
        self.hash=ctypes.CFUNCTYPE(None,*([ctypes.c_void_p]*3))(self.base+image.relative[hash_slot])
        self.seal=ctypes.CFUNCTYPE(ctypes.c_ulonglong,*([ctypes.c_void_p]*8))(self.base+enc)
        self.open=ctypes.CFUNCTYPE(None,*([ctypes.c_void_p]*9))(self.base+dec)

    def prepare(self,record):
        require(len(record)==65,"different public preparation input")
        body,template,ids=[ctypes.create_string_buffer(n) for n in (1052,136,1044)]
        prepare=ctypes.CFUNCTYPE(ctypes.c_ubyte,*([ctypes.c_void_p]*4))(self.base+self.prepare_pc)
        accepted=prepare(record,body,template,ids)
        require(accepted in (0,1),"different native preparation status")
        return bool(accepted),body.raw,template.raw,ids.raw

    def encrypt(self,key,plain):
        require(len(key)==32 and len(plain) in (30,1065),"different fixture dimensions")
        out=ctypes.create_string_buffer(len(plain)+16)
        n=self.seal(key,0,b"",0,plain,len(plain),out,len(out))
        require(n==len(out),"different native ciphertext length")
        return out.raw

    def decrypt(self,key,cipher):
        require(len(key)==32 and len(cipher)==46,"different fixture dimensions")
        status=ctypes.create_string_buffer(24)
        dest=ctypes.create_string_buffer(30)
        self.open(status,key,0,b"",0,cipher,46,dest,30)
        tag=status.raw[0]
        require(tag==1 or (tag==0 and int.from_bytes(status.raw[8:16],"little")==30),
                "different native authentication result")
        return None if tag else dest.raw


    def receipt(self,cipher):
        require(len(cipher)==46,"different receipt hash input")
        out=ctypes.create_string_buffer(32)
        self.hash(out,cipher,46)
        require(out.raw==sha256(cipher).digest(),"different native receipt digest")
        return out.raw
