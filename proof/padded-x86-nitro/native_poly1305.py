"""Compare the proved service Poly1305 backend with the selected native client."""
import argparse
import tempfile
import json
from pathlib import Path
import re
import struct
import subprocess

from native_client_session import HERE, selected_client, sha

# End the three ordinary AVX2 routines at their out-of-contract panic blocks.
REGIONS = ((0x551e0, 0x5575b, 0x461a80), (0x55790, 0x55cad, 0x462030),
           (0x55cf0, 0x56936, 0x462590), (0x578d0, 0x57a8d, 0x4641d0),
           (0x57a90, 0x5804f, 0x464390),
           (0x56ee0, 0x56f15, 0x4637e0), (0x56fa9, 0x5768e, 0x4638a9),
           (0x56c40, 0x56c6a, 0x463540), (0x56d94, 0x56dd8, 0x463694),
           (0x56de0, 0x56e1d, 0x4636e0), (0x56e20, 0x56e27, 0x463720),
           (0x53ec2, 0x53ee9, 0x460152), (0x53eef, 0x53f11, 0x46017f),
           (0x53980, 0x539b7, 0x45fc10), (0x53c2e, 0x53ec2, 0x45febe),
           (0x54370, 0x543a7, 0x460600), (0x54676, 0x54931, 0x460906),
           (0x56e30, 0x56e83, 0x463730),
           (0x54931, 0x54959, 0x460bc1), (0x5495f, 0x54987, 0x460bef))


class Image:
    def __init__(self, path):
        self.path = path
        self.data = path.read_bytes()
        phoff, = struct.unpack_from("<Q", self.data, 32)
        size, count = struct.unpack_from("<HH", self.data, 54)
        self.loads = [struct.unpack_from("<IIQQQQQQ", self.data, phoff+i*size)
                      for i in range(count)]
        relocs = subprocess.check_output(["readelf", "-rW", path], text=True)
        self.relative = {int(slot,16):int(target,16) for slot,target in re.findall(
            r"^(\w+)\s+\w+\s+R_X86_64_RELATIVE\s+([0-9a-f]+)\s*$", relocs, re.M)}
        self.irelative = {int(slot,16):int(target,16) for slot,target in re.findall(
            r"^(\w+)\s+\w+\s+R_X86_64_IRELATIVE\s+([0-9a-f]+)\s*$", relocs, re.M)}
        self.sizes = {int(pc,16):int(width,16) for pc,width in re.findall(
            r"^(\w+) (\w+) [tT] ", subprocess.check_output(["nm","-Sn",path], text=True), re.M)}

    def offset(self, address, size, flags):
        offset, = [offset+address-va for typ,mode,offset,va,_,length,_,_ in self.loads
                   if typ==1 and mode==flags and va<=address<=va+length-size]
        return offset

    def load(self, address, size, flags):
        offset = self.offset(address, size, flags)
        return self.data[offset:offset+size]

    def code(self, start, end):
        dump = subprocess.check_output(["objdump","-dw","-Mintel",f"--start-address={start}",
                                       f"--stop-address={end}",self.path],text=True)
        rows = []
        for pc,raw,asm in re.findall(r"^\s*([0-9a-f]+):\t([^\t\n]+)\t(.+)$",dump,re.M):
            pc, raw = int(pc,16), bytes.fromhex(raw)
            if pc != (rows[-1][0]+len(rows[-1][1]) if rows else start) or raw != self.load(pc,len(raw),5):
                raise ValueError("noncontiguous executable bytes")
            rows.append((pc,raw,asm))
        if not rows or rows[-1][0]+len(rows[-1][1]) != end:
            raise ValueError("incomplete disassembly")
        return rows


def compare(service, client):
    pending = list(REGIONS)
    seen, constants, pointers = set(), set(), set()
    instructions = 0
    def reference(image, pc, raw, asm):
        match = re.fullmatch(r"(.+?)\s+# ([0-9a-f]+)(?: .*)?", asm)
        if not match or "rip" not in match[1]:
            raise ValueError(f"unclassified reference at {pc:x}: {asm}")
        op, target = match[1], int(match[2],16)
        disp = struct.pack("<i", target-pc-len(raw))
        if raw.count(disp)!=1:
            raise ValueError("incorrect PC-relative displacement")
        return op,target,raw.replace(disp,b"\x00"*4)

    def helper(a,b):
        # The input proof summarizes the stream operation and does not enter
        # the fallback backend when the cache contains one.
        external = {0x54c80:0x460f10, 0x56ed0:0x4637d0}
        if a in external:
            if b!=external[a]:
                raise ValueError("different external call")
            return
        for entry,_,dest in REGIONS:
            if entry==a:
                if dest!=b:
                    raise ValueError("different backend target")
                return
        size = service.sizes[a]
        if size != client.sizes[b]:
            raise ValueError(f"different helper size at {a:x}/{b:x}")
        pending.append((a,a+size,b))

    while pending:
        start,end,dest = pending.pop()
        if (start,end,dest) in seen:
            continue
        seen.add((start,end,dest))
        left = service.code(start,end)
        right = client.code(dest,dest+end-start)
        if len(left)!=len(right):
            raise ValueError("different instruction count")
        for (pc,raw,asm),(cq,actual,other) in zip(left,right):
            instructions += 1
            if pc-start!=cq-dest or len(raw)!=len(actual):
                raise ValueError(f"different instruction boundary at {pc:x}")
            jump = re.match(r"j\w+\s+([0-9a-f]+)\s",asm)
            if jump:
                target = int(jump[1],16)
                actual_jump = re.match(r"j\w+\s+([0-9a-f]+)\s",other)
                if not actual_jump:
                    raise ValueError("different branch form")
                if start<=target<end:
                    expected = dest+target-start
                else:
                    expected = next((base+target-lo for lo,hi,base in REGIONS if lo<=target<hi),None)
                if expected is None:
                    # Endpoints outside the covered cached, non-panicking path.
                    if target not in (0x5575b,0x55774,0x55cad,0x55cc6,0x55ccd,0x56936,
                                      0x53ee9,0x54959,0x56c6a):
                        raise ValueError(f"unexpected external branch {target:x} at {pc:x}")
                    expected = dest+target-start
                if int(actual_jump[1],16)!=expected:
                    raise ValueError("different branch destination")
            if "rip" in asm or "rip" in other:
                a,target,masked = reference(service,pc,raw,asm)
                b,address,cmasked = reference(client,cq,actual,other)
                if a.startswith("lea ") and b.startswith("mov "):
                    # The static service uses LEA. The PIE loads the function
                    # address from a loader-relocated GOT slot into the same GPR.
                    if (raw[:2]!=bytes([actual[0],0x8d]) or actual[1]!=0x8b
                            or masked[2:]!=cmasked[2:] or len(raw)!=7):
                        raise ValueError("different helper pointer operands")
                    if target==0x9b2029:
                        if (target,client.relative[address])!=(0x9b2029,0x5f5c05):
                            raise ValueError("different AVX2 cache")
                    else:
                        helper(target,client.relative[address])
                    pointers.add((target,address))
                else:
                    if masked!=cmasked:
                        raise ValueError(f"different PC-relative instruction at {pc:x}")
                    if raw[:2]==b"\xff\x15":
                        if target==0x9b1ec8:
                            if (service.relative[target],client.irelative[address])!=(0xa8023,0x5040c0):
                                raise ValueError("different memcpy contract site")
                        elif target==0x9b1490:
                            if (service.relative[target],client.irelative[address])!=(0xa807a,0x504a60):
                                raise ValueError("different memset contract site")
                        else:
                            helper(service.relative[target],client.relative[address])
                        continue
                    width = re.search(r"\b(YMMWORD|XMMWORD|QWORD|DWORD) PTR \[rip",a)
                    if not width or not a.split()[0].startswith("v"):
                        raise ValueError(f"unclassified table load at {pc:x}")
                    size = {"YMMWORD":32,"XMMWORD":16,"QWORD":8,"DWORD":4}[width[1]]
                    if service.load(target,size,4)!=client.load(address,size,4):
                        raise ValueError("different Poly1305 constant")
                    if target%size != address%size and "vmovdqa" in a:
                        raise ValueError("different aligned load")
                    constants.add((target,address,size))
            elif raw[0] in (0xe8,0xe9) and len(raw)==5 and (asm.startswith("call") or pc in (0x56e22,0x56e7e)):
                if actual[0]!=raw[0]:
                    raise ValueError("different direct call")
                helper(pc+5+int.from_bytes(raw[1:],"little",signed=True),
                       cq+5+int.from_bytes(actual[1:],"little",signed=True))
            elif pc==0x56e38 and jump and raw[:2]==actual[:2]==b"\x0f\x84" and len(raw)==6:
                # The direct conditional jump to the parallel backend.
                pass
            elif raw!=actual:
                raise ValueError(f"different instruction at {pc:x}/{cq:x}: {asm} / {other}")
    return dict(compared_regions=len(seen),instructions=instructions,constant_operands=len(constants),
                relocated_addresses=len(pointers))


def main(service,client):
    digest = sha(service)
    if digest != json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different service")
    pin = selected_client(client)
    service_image, client_image = Image(service), Image(client)
    result = compare(service_image,client_image)
    receipts = {}
    for name in ("init","blocks","powers","collapse","tail","tag","handoff","aead-inputs"):
        path = HERE/("aead-inputs-evidence.json" if name=="aead-inputs" else f"poly1305-{name}-evidence.json")
        receipt = json.loads(path.read_bytes())
        if receipt["service_sha256"] != digest:
            raise ValueError("different service proof")
        for source,expected in receipt["inputs_sha256"].items():
            if sha(HERE/source)!=expected:
                raise ValueError("different service checker: "+source)
        receipts[name] = sha(path)
    native = HERE/"native-request-seal.json"
    decision = json.loads(native.read_bytes())
    if (decision["client_sha256"]!=pin or decision["response_open"]["compared_tag_bytes"]!=16
            or decision["checker_sha256"]!=sha(HERE/"native_request_seal.py")):
        raise ValueError("different native tag decision")
    # Mutate client bytes under the comparison itself, after identity selection.
    with tempfile.TemporaryDirectory() as tmp:
        for address,flags,delta,label in ((0x91f68,4,1,"different Poly1305 constant"),
                                          (0x463f98,5,1,"different instruction"),
                                          (0x462fa8,5,0x18,"different backend target")):
            data = bytearray(client.read_bytes())
            offset = client_image.offset(address,1,flags)
            data[offset] ^= delta
            path = Path(tmp)/"client"
            path.write_bytes(data)
            try:
                compare(service_image,Image(path))
            except ValueError as exc:
                if not str(exc).startswith(label):
                    raise
            else:
                raise ValueError("surviving client mutation")
    return dict(service_sha256=digest,client_sha256=pin,**result,
                rejected=["changed reduction constant","changed carry shift","redirected carry helper"],
                service_receipts_sha256=receipts,client_decision_sha256=sha(native),
                client_tag_comparison_entry="0x4601a1",checker_sha256=sha(Path(__file__)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("service",type=Path)
    p.add_argument("client",type=Path)
    print(json.dumps(main(**vars(p.parse_args())),indent=2))
