"""Compare the compiler's complete optimized service MIR and replay public I/O cuts."""
import hashlib
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BODIES = ("effects::serve","write_frame","emit","read_frame")


def mir_functions(file):
    text = file.read_text()
    out = {}
    for name in BODIES:
        names = [name] if "::" in name else [name, "effects::" + name]
        match = re.search(r"^fn (?:" + "|".join(re.escape(n) for n in names) + r")\(", text, re.M)
        if not match:
            raise ValueError("missing MIR function "+name)
        end = text.index("\n}\n", match.start()) + 2
        out[name] = text[match.start():end].encode()
    return out


def run(verus, work, lib):
    work.mkdir(exist_ok=True)
    vstd = verus.parent / "libvstd.rlib"
    flags = ["rustc","--edition=2021","--cfg",'feature="client-io"',"-A","warnings",
             "-C","opt-level=2","--extern","vstd="+str(vstd),"-L","dependency="+str(verus.parent)]
    original = ROOT/"tee/boundary/src/lib.rs"
    for name, entry in (("original",original),("joined",lib)):
        mir = work/(name+".mir")
        outputs = "mir="+str(mir)
        if name=="joined":
            outputs += ",link=" + str(work/"libconfined_boundary.rlib")
        subprocess.run([*flags,"--crate-name","confined_boundary","--crate-type","lib","--emit="+outputs,entry],
                       cwd=work,check=True,capture_output=True,text=True)
    base, monitored = (mir_functions(work/(n+".mir")) for n in ("original","joined"))
    production_digest = hashlib.sha256(base["effects::serve"]).hexdigest()
    # The joined crate also registers a second free function named encode. rustc's
    # human-readable MIR consequently qualifies the same call as offer::encode.
    marker = b" = encode(move "
    if base["effects::serve"].count(marker)!=1 or monitored["effects::serve"].count(b" = offer::encode(move ")!=1:
        raise ValueError("different offer encoding call")
    if (original.parent/"offer.rs").read_bytes()!=lib.with_name("offer.rs").read_bytes():
        raise ValueError("different offer encoder source")
    base["effects::serve"] = base["effects::serve"].replace(marker,b" = offer::encode(move ")
    if base != monitored:
        raise ValueError("different executable MIR: "+", ".join(k for k in base if base[k]!=monitored[k]))
    fixture = (ROOT/"proof/ideal-attestation/prelude_vectors.rs").read_text()
    provider = fixture[fixture.index("struct Handshake("):fixture.index("#[derive(Clone)]\nstruct Stream")]
    vector = (HERE/"vectors.rs").read_text()
    site = "// REUSED_PUBLIC_HANDSHAKE_AND_PROVIDER"
    if vector.count(site)!=1:
        raise ValueError("different public fixture setup")
    test = work/"vectors.rs"
    test.write_text(vector.replace(site,provider))
    binary = work/"vectors"
    subprocess.run([*flags,test,"--extern","confined_boundary="+str(work/"libconfined_boundary.rlib"),
                    "-o",binary],cwd=work,check=True)
    result = subprocess.check_output([binary],cwd=work,text=True).strip()
    expected = "response_write_prefixes=35 full_write_failed_flush=1 receipt_read_prefixes=36 malformed_or_wrong=4 confirmed=1 early=1"
    if result != expected:
        raise ValueError("different response-write/receipt coverage: "+result)
    return {"host":result,"compared_execution_bodies_sha256":{k:hashlib.sha256(body).hexdigest() for k,body in base.items()},
            "original_service_mir_sha256":production_digest,
            "compiler_body_normalization":"one pretty-printed production call named encode is qualified as offer::encode; complete optimized MIR bodies otherwise byte-identical",
            "rustc":subprocess.check_output(["rustc","--version"],text=True).strip()}
