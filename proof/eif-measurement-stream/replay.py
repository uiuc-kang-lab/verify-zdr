"""Observe the exact byte streams sent to the original hash interfaces."""
import hashlib
import importlib.util
from pathlib import Path
import struct
import zlib
from unittest.mock import patch
from reader import require


class HashLog:
    def __init__(self, impl, data):
        self.impl = impl(data)
        self.seen = bytearray(data)

    def update(self, data):
        self.seen.extend(data)
        self.impl.update(data)

    def hexdigest(self):
        return self.impl.hexdigest()

    def digest(self):
        return self.impl.digest()


class Calls:
    def __init__(self):
        self.hashes = []
        self.crc = bytearray()

    def new(self, impl, data):
        handle = HashLog(impl,data)
        self.hashes.append(handle)
        return handle

    def sha256(self, data=b''):
        return self.new(hashlib.sha256,data)

    def sha384(self, data=b''):
        return self.new(hashlib.sha384,data)

    def crc32(self, data, prev=0):
        self.crc.extend(data)
        return zlib.crc32(data,prev)


def record(data):
    return {'bytes':len(data), 'sha256':hashlib.sha256(data).hexdigest()}


def archive(rows):
    out = bytearray()
    for ino,(name,value,mode) in enumerate([*rows,('TRAILER!!!',b'',0)],1):
        path = name.encode()+b'\x00'
        fields = (ino,mode,0,0,1,0,len(value),0,0,0,0,len(path),0)
        out.extend(b'070701'+b''.join(f'{n:08x}'.encode() for n in fields)+path)
        out.extend(bytes(-len(out)%4))
        out.extend(value)
        out.extend(bytes(-len(out)%4))
    return bytes(out)+bytes(-len(out)%512)


def envelope(parts):
    body = bytearray()
    offsets,sizes = [],[]
    for k,data in parts:
        offsets.append(548+len(body))
        sizes.append(len(data))
        body.extend(struct.pack('>HHQ',k,0,len(data))+data)
    pad=[0]*(32-len(parts))
    header=struct.pack('>4sHHQQHH32Q32QI',b'.eif',4,1,1024**3,2,0,len(parts),
                       *offsets,*pad,*sizes,*pad,0)
    return header+struct.pack('>I',zlib.crc32(body,zlib.crc32(header)))+body


def streams(parts):
    inputs=[bytearray(),bytearray(),bytearray()]
    saw_boot=False
    for kind,data in parts:
        if kind in (1,2,3):
            inputs[0].extend(data)
            if kind!=3 or not saw_boot:
                inputs[1].extend(data)
            else:
                inputs[2].extend(data)
            saw_boot |= kind==3
    return list(map(bytes,inputs))


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def replay(root,work):
    import sys
    sys.path.insert(0,str(root/'tee/release'))
    module=load('qualification_eif_measurements',root/'tee/release/eif_measurements.py')
    files={n:n.encode() for n in module.eif_payloads.ARTIFACTS}
    bootstrap=archive([('init',b'fixture',0o100755)])
    customer=archive([('rootfs/'+n,data,0o100755) for n,data in files.items()]
                     + [('cmd',b'/service\n',0o100644),('env',b'',0o100644)])
    artifacts={'image/'+n:record(d) for n,d in files.items()}
    basic=[(1,b'kernel'),(2,b'cmdline'),(3,bootstrap),(3,customer)]
    cases=[(basic,True), ([(3,b''),(5,b'metadata'),(1,b'elf'),(3,b'next'),
                          (4,b'signature'),(3,b'end'),(2,b'args')],False)]
    checks=0
    for parts,with_files in cases:
        blob=envelope(parts)
        path=work/'test.eif'
        path.write_bytes(blob)
        expected=streams(parts)
        extended=[bytes(48)+hashlib.sha384(x).digest() for x in expected]
        pcrs={f'PCR{i}':hashlib.sha384(x).hexdigest() for i,x in enumerate(extended)}
        for chunk in (1,3,95,1024*1024):
            calls=Calls()
            with patch.object(module,'hashlib',calls), patch.object(module,'zlib',calls), patch.object(module,'CHUNK',chunk):
                report=module.verify(path,record(blob),pcrs,any(k==4 for k,_ in parts),
                                     payload_artifacts=artifacts if with_files else None)
            require([bytes(x.seen) for x in calls.hashes]==[blob,*expected,*extended], 'changed hash stream')
            require(calls.crc==blob[:544]+blob[548:], 'changed CRC stream')
            require(report['measurements']==pcrs, 'PCR comparison')
            checks+=1
        if with_files:
            with patch.object(module.eif_payloads,'check_ramdisk',return_value={}):
                try:
                    module.verify(path,record(blob),pcrs,False,payload_artifacts=artifacts)
                except ValueError as err:
                    require(str(err)=='unconsumed bytes in EIF section',str(err))
                else:
                    raise ValueError('accepted partial section consumption')
    return {'exact_hash_and_crc_streams':checks, 'partial_consumer_rejected':True,
            'chunk_limits':[1,3,95,1024*1024]}
