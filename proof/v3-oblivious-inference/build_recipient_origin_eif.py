"""Build the common recipient/origin EIF from the enrolled x86 Nitro bootstrap."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import tarfile
import zlib

from addressed_reference import BALANCED_GATE
from canonical_candidate_profile import FIXED_READER_RECIPIENT, candidate
from fixed_pipe_reads import IMAGE as READER, PIN as READER_PIN
from native_closed_stage import IMAGE as STAGE, PIN as STAGE_PIN

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"padded-x86-nitro"))
from image import a, eif, recipe

ORIGIN="/usr/bin/v3-recipient-origin"


RUNTIME_IMAGE="sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98"


def gnu_runtime(elf, directory):
    # Resolve dependencies from the exact release build image; the guest will
    # neither search the host filesystem nor rely on host-mounted libraries.
    if len(elf)<64 or elf[:6]!=b"\x7fELF\x02\x01" or struct.unpack_from("<H",elf,18)[0]!=62:
        raise ValueError("expected a native x86-64 origin executable")
    offset=struct.unpack_from("<Q",elf,32)[0]
    width,count=struct.unpack_from("<HH",elf,54)
    interp=[]
    for i in range(count):
        kind,_,start,_,_,size,_,_=struct.unpack_from("<IIQQQQQQ",elf,offset+i*width)
        if kind==3:
            interp.append(elf[start:start+size].rstrip(b"\0").decode("ascii"))
    if not interp:
        return {}
    if interp!=["/lib64/ld-linux-x86-64.so.2"]:
        raise ValueError("different origin interpreter")
    frozen=Path(directory)/"origin"
    frozen.write_bytes(elf)
    frozen.chmod(0o555)
    # ldd is run only on this operator-built candidate in an isolated,
    # read-only container. Archive actual file bodies, including the loader.
    script=r'''import io, subprocess, sys, tarfile
from pathlib import Path
paths=set()
for line in subprocess.check_output(["ldd","/origin"],text=True).splitlines():
    fields=line.split()
    if fields[0]=="linux-vdso.so.1": continue
    name=fields[2] if len(fields)>=4 and fields[1]=="=>" else fields[0]
    if not name.startswith(("/lib/","/lib64/","/usr/lib/","/usr/lib64/")):
        raise ValueError("unresolved or unexpected shared library")
    paths.add(name)
with tarfile.open(fileobj=sys.stdout.buffer,mode="w|") as out:
    for name in sorted(paths):
        data=Path(name).read_bytes()
        entry=tarfile.TarInfo(name[1:])
        entry.size=len(data)
        out.addfile(entry,io.BytesIO(data))
'''
    cmd=["docker","run","--rm","--network","none","--read-only","--cap-drop","ALL",
         "--security-opt","no-new-privileges","-v",f"{frozen.resolve()}:/origin:ro",
         RUNTIME_IMAGE,"python3","-B","-c",script]
    if os.geteuid()!=0: cmd=["sudo","-n",*cmd]
    output=subprocess.check_output(cmd)
    with tarfile.open(fileobj=io.BytesIO(output)) as archive:
        result={}
        for item in archive:
            path=Path(item.name)
            if not item.isfile() or path.is_absolute() or ".." in path.parts or "/"+item.name in result:
                raise ValueError("unsafe runtime library archive")
            result["/"+item.name]=archive.extractfile(item).read()
    if interp[0] not in result:
        raise ValueError("missing runtime interpreter")
    return result


def bootstrap(image, expected):
    with image.open("rb") as stream:
        header=eif.read_exact(stream,eif.HEADER_SIZE)
        magic,version,arch,_,_,reserved,count=eif.HEADER_PREFIX.unpack_from(header)
        if (magic,version,arch,reserved,count)!=(b".eif",4,0,0,5):
            raise ValueError("unsupported service bootstrap image")
        digest=hashlib.sha256(header)
        offsets=eif.SECTION_TABLE.unpack_from(header,eif.HEADER_PREFIX.size)
        sizes=eif.SECTION_TABLE.unpack_from(header,eif.HEADER_PREFIX.size+eif.SECTION_TABLE.size)
        sections=[]
        for i,kind in enumerate((eif.KERNEL,eif.CMDLINE,eif.METADATA,eif.RAMDISK)):
            if stream.tell()!=offsets[i] or sizes[i]>64*1024**2:
                raise ValueError("unexpected bootstrap extent")
            record=eif.read_exact(stream,eif.SECTION.size)
            if eif.SECTION.unpack(record)!=(kind,0,sizes[i]):
                raise ValueError("different service bootstrap section")
            data=eif.read_exact(stream,sizes[i])
            digest.update(record)
            digest.update(data)
            sections.append((kind,data))
        for chunk in iter(lambda:stream.read(2**20),b""):
            digest.update(chunk)
        if digest.hexdigest()!=expected:
            raise ValueError("service image does not match the enrolled PCR policy")
    return header,sections


def build(base,origin,client,gate,policy,output,*,preauth_census=None,stack_response_wire=False,policy_pin=None):
    if output.exists():
        raise FileExistsError(output)
    pins=candidate(FIXED_READER_RECIPIENT)
    client_pin="e52a72f9f0a572912ed277af77e65d483f1c9a28e3665eeba88612e05c75cf43" if stack_response_wire else pins.client
    header,sections=bootstrap(base,pins.image)
    metadata=json.loads(sections[2][1])
    metadata.update(ImageName="v3-preauth-census" if preauth_census is not None else "v3-recipient-origin",ImageVersion="development")
    sections[2]=(eif.METADATA,json.dumps(metadata,separators=(",",":")).encode())
    dirs=["rootfs",*("rootfs/"+k for k in recipe["MOUNTS"]),"rootfs/usr","rootfs/usr/bin","rootfs/opt","rootfs/opt/v3"]
    entries=[(d,0o040755,b"") for d in dirs]
    artifacts={}
    origin_bytes=origin.read_bytes()
    for name,path,pin,mode in ((ORIGIN,origin,None,0o755),
        ("/opt/v3/nitro-framed-client",client,client_pin,0o755),
        ("/opt/v3/v3-addressed-balanced-gate",gate,BALANCED_GATE,0o755),
        ("/opt/v3/policy.json",policy,pins.policy if policy_pin is None else policy_pin,0o644),
        ("/opt/v3/closed-stage-x86_64.elf",STAGE,STAGE_PIN,0o755),
        ("/opt/v3/fixed-pipe-reads-x86_64.elf",READER,READER_PIN,0o755)):
        data=origin_bytes if name==ORIGIN else path.read_bytes()
        digest=hashlib.sha256(data).hexdigest()
        if pin is not None and pin!=digest:
            raise ValueError("different enrolled component "+name)
        if mode==0o755 and not data.startswith(b"\x7fELF\x02\x01"):
            raise ValueError("expected a 64-bit little-endian ELF "+name)
        entries.append(("rootfs"+name,0o100000|mode,data))
        artifacts[name]={"sha256":digest,"bytes":len(data)}
    if preauth_census is not None:
        helper=preauth_census.read_bytes()
        if len(helper)<64 or helper[:6]!=b"\x7fELF\x02\x01" or struct.unpack_from("<H",helper,18)[0]!=62:
            raise ValueError("invalid diagnostic census helper")
        offset,=struct.unpack_from("<Q",helper,32)
        width,count=struct.unpack_from("<HH",helper,54)
        if width<56 or count==0 or offset+width*count>len(helper) or any(
                struct.unpack_from("<I",helper,offset+i*width)[0] in (2,3) for i in range(count)):
            raise ValueError("census helper must be statically linked")
        name="/opt/v3/preauth-census"
        entries.append(("rootfs"+name,0o100755,helper))
        artifacts[name]={"sha256":hashlib.sha256(helper).hexdigest(),"bytes":len(helper)}
    with tempfile.TemporaryDirectory(dir=output.parent) as directory:
        runtime=gnu_runtime(origin_bytes,directory)
    for name,data in sorted(runtime.items()):
        ancestors=list(Path("rootfs"+name).parents)[:-1]
        for parent in reversed(ancestors):
            if str(parent) not in dirs:
                dirs.append(str(parent))
                entries.append((str(parent),0o040755,b""))
        entries.append(("rootfs"+name,0o100755,data))
        artifacts[name]={"sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}
    entries.extend([("cmd",0o100644,(ORIGIN+"\n").encode()),("env",0o100644,b"")])
    sections.append((eif.RAMDISK,b"".join(a.newc(entries))))
    offsets=[]
    lengths=[]
    payload=bytearray()
    digests=[hashlib.sha384() for _ in range(3)]
    for i,(kind,data) in enumerate(sections):
        offsets.append(len(header)+len(payload))
        lengths.append(len(data))
        payload.extend(eif.SECTION.pack(kind,0,len(data)))
        payload.extend(data)
        if kind!=eif.METADATA:
            digests[0].update(data)
            digests[2 if i==4 else 1].update(data)
    blank=[0]*(32-len(sections))
    new=header[:eif.HEADER_PREFIX.size]+eif.SECTION_TABLE.pack(*offsets,*blank)+eif.SECTION_TABLE.pack(*lengths,*blank)
    crc=zlib.crc32(payload,zlib.crc32(new+bytes(4)))
    content=new+struct.pack(">II",0,crc)+payload
    pcrs={f"PCR{i}":hashlib.sha384(bytes(48)+d.digest()).hexdigest() for i,d in enumerate(digests)}
    with tempfile.TemporaryDirectory(dir=output.parent) as directory:
        temporary=Path(directory)/"origin.eif"
        temporary.write_bytes(content)
        measured=json.loads(subprocess.check_output(["nitro-cli","describe-eif","--eif-path",str(temporary)],
                           env=dict(os.environ,NITRO_CLI_LOGS_PATH=directory)))
        if (not measured["CheckCRC"] or measured["IsSigned"] or
                any(measured["Measurements"][k]!=v for k,v in pcrs.items())):
            raise ValueError("independent and Nitro CLI image measurements differ")
        os.link(temporary,output)
    return dict(architecture="x86_64",entry=ORIGIN,components=artifacts,pcrs=pcrs,
                image_sha256=hashlib.sha256(content).hexdigest(),image_bytes=len(content),
                runtime_image=RUNTIME_IMAGE if runtime else None)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("base","origin","client","gate","policy","output"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--preauth-census",type=Path,help="build a dedicated diagnostic guest with this static helper")
    cli.add_argument("--stack-response-wire",action="store_true",help="package the pinned inline response-buffer client")
    print(json.dumps(build(**vars(cli.parse_args())),indent=2))
