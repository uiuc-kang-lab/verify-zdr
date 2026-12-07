"""Test the native scalar gate directly with real OpenSSL key and BIGNUM objects."""
from pathlib import Path
import hashlib
import re
import subprocess
import tempfile

from vectors import historical_signatures
from dispatch import CLIENT, HERE, N, selected
from check_primitive_vectors import build_linked_runner, proof


def run(artifact, clang, lld, qemu):
    data,_,_ = selected(artifact)
    symbols,_ = proof.native.elf.machine.symbols(data)
    names = ("EC_KEY_new_by_curve_name_ex","EC_KEY_new","EC_KEY_get0_group","EC_POINT_new","EC_POINT_oct2point",
             "EC_KEY_set_public_key","ECDSA_SIG_new","ECDSA_SIG_set0","BN_bin2bn","BN_set_negative",
             "BN_set_flags","ossl_ecdsa_simple_verify_sig","read","__libc_start_main")
    entries = {}
    for name in names:
        [row] = [r for r in symbols if r["symbol"] == name]
        pc, size = row["address"], row["size"]
        aliases = [r["symbol"] for r in symbols if r["address"]==pc and r["symbol"]!=name]
        entries["libc_start" if name=="__libc_start_main" else name] = dict(
            symbol=name, aliases=aliases, pc=hex(pc), bytes=size,
            sha256=hashlib.sha256(proof.native.elf._linked_data(data,pc,size,5)).hexdigest())
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        asm = directory/"fixture.s"
        subprocess.run([clang,"-target","aarch64-linux","-ffreestanding","-Os","-fno-stack-protector",
                        "-fno-asynchronous-unwind-tables","-S",str(HERE/"scalar_fixture.c"),"-o",str(asm)],
                       check=True)
        startup = (HERE/"fixture.S").read_text().split("run_case:\n")
        if len(startup)!=2:
            raise ValueError("missing shared musl test startup")
        runner = build_linked_runner(artifact,directory,clang,lld,entries,startup[0]+asm.read_text(),CLIENT)
        point, digest, raw = list(historical_signatures())[-1]
        r,s = int.from_bytes(raw[:48],"big"), int.from_bytes(raw[48:],"big")
        trace = directory/"visited.log"
        # Filter on actual guest basic-block entries, including the callback,
        # its scalar-rejection arm, the first inversion call site block and the
        # final compare. The point/key fixture setup never calls the callback.
        pcs = (0x3cb934,0x3cba40,0x3cbba4,0x3cbcc0,0x3cba78)
        ct, ordinary = 0x3a7004, 0x3a7074
        filters = ",".join(f"{pc:#x}+4" for pc in (*pcs,ct,ordinary))
        num = 0
        def case(mode, a, b, status, cut, d=digest):
            nonlocal num
            packet = bytes([mode]) + point + d + a.to_bytes(48,"big") + b.to_bytes(48,"big")
            result = subprocess.run([qemu,"-d","exec,nochain","-dfilter",filters,"-D",str(trace),str(runner)],
                                    input=packet,capture_output=True,timeout=20)
            visited = [int(p,16) for p in re.findall(r"\[[0-9a-f]+/([0-9a-f]+)/",trace.read_text())]
            # Curve construction before the callback also uses BN_ucmp.
            visited = visited[visited.index(pcs[0]):]
            expected = {"setup":[pcs[0],pcs[4]], "range":[pcs[0],pcs[1]],
                        "arithmetic":[pcs[0],pcs[2],pcs[3]]}[cut]
            route = [pc for pc in visited if pc in pcs]
            if result.returncode != status+10 or result.stderr or route!=expected:
                raise ValueError(f"scalar fixture {num} mode {mode}: expected {status}/{expected}, "
                                 f"exit {result.returncode}, PCs {visited}, stderr {result.stderr!r}")
            if cut != "setup":
                comparator_pcs = []
                for value, negative, constant_time in ((a,mode&1,mode&4),(b,mode&2,mode&8)):
                    if value==0 or negative:
                        break
                    if constant_time:
                        comparator_pcs.append(ct)
                    if not constant_time or value.bit_length() <= 320:
                        comparator_pcs.append(ordinary)
                    if value>=N:
                        break
                if visited[1:visited.index(expected[1])] != comparator_pcs:
                    raise ValueError(f"incorrect executed comparator path for scalar fixture {num}")
            num += 1
        for flags in (0,4,8,12):
            case(flags,r,s,1,"arithmetic")
            case(flags,r,s,0,"arithmetic",bytes([digest[0]^1])+digest[1:])
            for bad in (0,N,N+1,(1<<384)-1):
                case(flags,bad,s,0,"range")
                case(flags,r,bad,0,"range")
            case(flags|1,r,s,0,"range")
            case(flags|2,r,s,0,"range")
            for good in (1,1<<256,N-1):
                case(flags,good,s,0,"arithmetic")
                case(flags,r,good,0,"arithmetic")
        for mode in (16,32,64,128):
            case(mode,r,s,-1,"setup")
        return num
