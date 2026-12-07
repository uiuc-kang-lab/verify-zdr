"""Measure the unsigned x86 image and inspect the files in both ramdisks."""
import argparse
import hashlib
import json
import zlib

from image import a, eif, Path


def replay(image, measurements, payloads, bootstrap_profile=None):
    with image.open("rb") as f:
        hdr=eif.read_exact(f,eif.HEADER_SIZE)
        magic,version,arch,_,_,reserved,n=eif.HEADER_PREFIX.unpack_from(hdr)
        if (magic,version,arch,reserved,n)!=(b".eif",4,0,0,5):
            raise ValueError("unexpected unsigned x86 image header")
        offsets=eif.SECTION_TABLE.unpack_from(hdr,eif.HEADER_PREFIX.size)
        sizes=eif.SECTION_TABLE.unpack_from(hdr,eif.HEADER_PREFIX.size+eif.SECTION_TABLE.size)
        unused,crc_expected=eif.HEADER_END.unpack_from(hdr,eif.HEADER_SIZE-eif.HEADER_END.size)
        if unused or any(offsets[n:]) or any(sizes[n:]):
            raise ValueError("unexpected extra section")
        digests=[hashlib.sha384() for _ in range(3)]
        whole=hashlib.sha256(hdr)
        crc=zlib.crc32(hdr[:-4])
        expected=[eif.KERNEL,eif.CMDLINE,eif.METADATA,eif.RAMDISK,eif.RAMDISK]
        for i,kind in enumerate(expected):
            if f.tell()!=offsets[i]:
                raise ValueError("incorrect section offset")
            head=eif.read_exact(f,eif.SECTION.size)
            if eif.SECTION.unpack(head)!=(kind,0,sizes[i]):
                raise ValueError("incorrect section length or type")
            crc=zlib.crc32(head,crc)
            whole.update(head)
            def account(chunk):
                nonlocal crc
                crc=zlib.crc32(chunk,crc)
                whole.update(chunk)
                if kind!=eif.METADATA:
                    digests[0].update(chunk)
                    digests[2 if i==4 else 1].update(chunk)
            stream=eif.SectionReader(f,sizes[i],account)
            if i>=3:
                members=a.eif_payloads.check_ramdisk(stream,i-3,payloads,bootstrap_profile)
            elif bootstrap_profile is not None and kind in (eif.KERNEL,eif.CMDLINE):
                component = hashlib.sha256()
                for chunk in stream.blocks(sizes[i]):
                    component.update(chunk)
                name = "kernel" if kind==eif.KERNEL else "cmdline"
                if {"bytes":sizes[i],"sha256":component.hexdigest()} != bootstrap_profile[name]:
                    raise ValueError("different bootstrap component: "+name)
            else:
                for _ in stream.blocks(sizes[i]):
                    pass
            if stream.remaining:
                raise ValueError("section incompletely inspected")
        if f.read(1) or crc!=crc_expected:
            raise ValueError("image extent or CRC differs")
    pcrs={f"PCR{i}":hashlib.sha384(bytes(48)+h.digest()).hexdigest() for i,h in enumerate(digests)}
    if not measurements["CheckCRC"] or measurements["IsSigned"] or any(pcrs[k]!=measurements["Measurements"][k] for k in pcrs):
        raise ValueError("Nitro CLI and independent measurements differ")
    return {"image_sha256":whole.hexdigest(),"image_bytes":image.stat().st_size,"pcrs":pcrs,
            "customer_files":members,"architecture":"x86_64","crc32":f"{crc:08x}"}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("image","measurements","service","manifest","weights"):
        parser.add_argument(name,type=Path)
    v=parser.parse_args()
    files={"service":v.service,"model.bf16":v.weights,"deployment.json":v.manifest,"MODEL-LICENSE":a.ROOT/"models/LICENSE-QWEN"}
    print(json.dumps(replay(v.image,a.load(v.measurements),{"image/"+k:a.record(p) for k,p in files.items()}),indent=2,sort_keys=True))
