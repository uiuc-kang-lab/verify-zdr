"""Replay real OpenSSL allocation sizes at the public and archive import sites."""
import hashlib
import importlib.util
import re
import subprocess

from execution import require


def trace_rows(path):
    text = path.read_text()
    for row in re.split(r"^ PC=", text, flags=re.M)[1:]:
        regs = {int(k):int(v,16) for k,v in re.findall(r"\bX(\d\d)=([0-9a-f]{16})",row)}
        yield int(row[:16],16), regs


def observe(args, runner, path, cpu, expected, payload=None):
    # Both scalar calls enter BN_bin2bn from BigNum::from_slice. The digest
    # enters directly from the ECDSA callback. Loads elsewhere on the archive
    # route are outside these three intervals.
    pcs = (0x3a690c, 0x3a6cc0, 0x429820, 0x429824, 0x56c480)
    run = subprocess.run([args.qemu, "-cpu", cpu, "-one-insn-per-tb", "-d", "cpu,nochain",
                          "-dfilter", ",".join(f"{p:#x}+4" for p in pcs), "-D",path,runner],
                         input=payload, capture_output=True, timeout=90)
    archive = payload is not None
    require((run.returncode, run.stdout, run.stderr) == ((1,b"",b"") if archive else (0,bytes([98]),b"")),
            "native verifier verdict or public return")
    active = False
    actual = []
    for pc, reg in trace_rows(path):
        if pc == pcs[0]:
            if archive and reg[30] not in (0x3910e4, 0x3cbbf4):
                require(not active, "nested unrelated import")
                continue
            require(not active and len(actual) < len(expected), "unexpected import count")
            borrowed, words = expected[len(actual)]
            require(reg[1] == 48 and bool(reg[2]) == borrowed, "native original importer arguments")
            if archive:
                require(reg[30] == (0x3cbbf4 if borrowed else 0x3910e4), "actual caller")
                if len(actual) == 0:
                    first = reg[0]
                if len(actual) == 1:
                    require(reg[0] == first+48, "original adjacent signature halves")
            borrowed_dst, active = reg[2], True
            sizes, pointers, zeroed = [], [], []
        elif active:
            if pc == 0x429820:
                sizes.append(reg[0])
            elif pc == 0x429824:
                require(reg[0] and reg[0] not in pointers, "fresh live allocations")
                pointers.append(reg[0])
            elif pc == 0x56c480:
                if reg[30] not in (0x3a69a0,0x3a6590):
                    continue
                require(reg[1] == 0 and reg[0] == pointers[-1], "original musl zero destination")
                zeroed.append(reg[2])
            else:
                wanted = ([] if borrowed else [24]) + ([8*words] if words else [])
                require(sizes == zeroed == wanted and len(sizes) == len(pointers), "actual raw sizes")
                require(reg[0] == (borrowed_dst if borrowed else pointers[0]), "actual returned descriptor")
                actual.append(sizes)
                active = False
    require(not active and len(actual) == len(expected), "all original importer returns")
    return actual


def native(args, root, here, work, entries):
    from check_primitive_vectors import build_linked_runner
    source = root / "proof/client-p384/vectors.py"
    spec = importlib.util.spec_from_file_location("archived_p384_inputs", source)
    vectors = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(vectors)
    _, names, bound = vectors.selected(args.elf)
    template = (root / "proof/client-p384/fixture.S").read_text()
    public = work / "public"
    public.mkdir()
    subprocess.run([args.clang, "-target", "aarch64-linux", "-ffreestanding", "-Os",
                    "-fno-stack-protector", "-fno-vectorize", "-fno-slp-vectorize",
                    "-fno-asynchronous-unwind-tables", "-S", here/"public.c", "-o",public/"test.s"], check=True)
    imports = {name:entries[name] for name in ("BN_bin2bn","BN_free","write")}
    imports["libc_start"] = entries["__libc_start_main"]
    fixture = build_linked_runner(args.elf, public, args.clang, args.lld, imports,
                                  template.split("run_case:\n",1)[0]+(public/"test.s").read_text(), vectors.CLIENT)
    archive = work / "archive"
    archive.mkdir()
    pc, body = bound["nitro"]
    entries = {"libc_start":entries["__libc_start_main"],
               "verify_sig":dict(symbol=names["nitro"], pc=hex(pc), bytes=len(body), sha256=hashlib.sha256(body).hexdigest())}
    runner = build_linked_runner(args.elf, archive, args.clang, args.lld, entries, template, vectors.CLIENT)
    outcomes = {}
    for cpu in ("cortex-a53", "max"):
        cases = [(b,(48-k+7)//8) for k in range(49) for b in (False,True)]
        allocation_sizes = observe(args, fixture, work/"trace", cpu, cases)
        signed = []
        for key, digest, sig in vectors.historical_signatures():
            raw = key+digest+sig
            widths = [(b,(int.from_bytes(source,"big").bit_length()+63)//64)
                      for b,source in ((False,sig[:48]),(False,sig[48:]),(True,digest))]
            signed.append(dict(input_sha256=hashlib.sha256(raw).hexdigest(),
                               malloc_bytes=observe(args,runner,work/"trace",cpu,widths,raw)))
        outcomes[cpu] = dict(public_imports=len(allocation_sizes), public_malloc_requests=sum(map(len,allocation_sizes)),
                             archived_signatures=signed)
    return outcomes
