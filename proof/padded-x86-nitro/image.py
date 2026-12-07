"""Assemble the x86 development EIF with the measured campaign bootstrap."""
import argparse
import json
from pathlib import Path
import runpy
import struct
import zlib

HERE = Path(__file__).resolve().parent
recipe = runpy.run_path(str(HERE.parent/"padded-successor-nitro/build.py"))
a = recipe["assembly"]
eif = a.eif
BASE = "bf91e78de761cd0a7aca6b572ce26280b2dc065c8174bdf9ab2177310ff9ff37"


def build(reference, service, model, output, *, bootstrap_pin=BASE, title="fixed-cap-x86"):
    if a.record(reference)["sha256"] != bootstrap_pin:
        raise ValueError("different non-debug x86 campaign image")
    with reference.open("rb") as f:
        hdr=f.read(eif.HEADER_SIZE)
        magic,version,arch,_,_,_,n=eif.HEADER_PREFIX.unpack_from(hdr)
        if (magic,version,arch,n)!=(b".eif",4,0,5):
            raise ValueError("invalid reference header")
        boot=[]
        for pos in eif.SECTION_TABLE.unpack_from(hdr,eif.HEADER_PREFIX.size)[:4]:
            f.seek(pos)
            tag,_,length=eif.SECTION.unpack(f.read(eif.SECTION.size))
            boot.append((tag,[f.read(length)]))
        if [tag for tag,_ in boot]!=[eif.KERNEL,eif.CMDLINE,eif.METADATA,eif.RAMDISK]:
            raise ValueError("unexpected bootstrap section order")
    meta=json.loads(boot[2][1][0])
    meta.update(ImageName=title,ImageVersion="development",DockerInfo=None)
    boot[2]=(eif.METADATA,[json.dumps(meta,separators=(",",":")).encode()])
    original=a.load(a.ROOT/"proof/padded-arm64-eif/deployment.json")
    if a.record(model)!={"bytes":original["model_bytes"],"sha256":original["model_sha256"]}:
        raise ValueError("different weights")
    identity=a.record(service)
    manifest={**original,"executable_sha256":identity["sha256"]}
    manifest_bytes=(json.dumps(manifest,indent=2)+"\n").encode()
    customer=a.newc([("rootfs",0o040755,b""),*(("rootfs/"+s,0o040755,b"") for s in recipe["MOUNTS"]),
                     ("rootfs/service",0o100755,service),("rootfs/model.bf16",0o100644,model),
                     ("rootfs/deployment.json",0o100644,manifest_bytes),
                     ("rootfs/MODEL-LICENSE",0o100644,a.ROOT/"models/LICENSE-QWEN"),
                     ("cmd",0o100644,a.eif_payloads.COMMAND),("env",0o100644,b"")])
    sections=boot+[(eif.RAMDISK,customer)]
    offsets=[]; lengths=[]; cursor=eif.HEADER_SIZE
    for tag,parts in sections:
        offsets.append(cursor)
        lengths.append(sum(map(a.size,parts)))
        cursor+=eif.SECTION.size+lengths[-1]
    zero=[0]*(32-len(sections))
    header=hdr[:eif.HEADER_PREFIX.size]+eif.SECTION_TABLE.pack(*offsets,*zero)+eif.SECTION_TABLE.pack(*lengths,*zero)+eif.HEADER_END.pack(0,0)
    with output.open("x+b") as f:
        f.write(header)
        for (tag,parts),length in zip(sections,lengths):
            f.write(eif.SECTION.pack(tag,0,length))
            for part in parts:
                a.copy_part(f,part,model,True)
        f.seek(eif.HEADER_SIZE)
        crc=zlib.crc32(header[:-4])
        while block:=f.read(a.CHUNK):
            crc=zlib.crc32(block,crc)
        f.seek(eif.HEADER_SIZE-4)
        f.write(struct.pack(">I",crc))
    output.with_name("deployment.json").write_bytes(manifest_bytes)
    return {"image":a.record(output),"service":identity,"bootstrap_image":bootstrap_pin}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("reference","service","model","output"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    print(json.dumps(build(args.reference,args.service,args.model,args.output),indent=2))
