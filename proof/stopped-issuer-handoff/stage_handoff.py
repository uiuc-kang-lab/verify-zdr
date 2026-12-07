"""Join the existing finite issuer and stopped application observer in one crate."""
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
SAMPLER="proof/causal-issuer-sampler/evidence.json"
STOP="proof/ideal-attestation/stopped_public_observer_evidence.json"
PARENTS={SAMPLER:"184f6981225f5b0d727b610473eced861fac9a2ab956ee2b03adf67b24e399cd",
         STOP:"e3e55dc2334d1d19c48a359fb15b441971eddbf79e3e445ef7f4ba6ddd070929"}

def digest(p):return sha256(p.read_bytes()).hexdigest()

def pin(p,h):
    if digest(p)!=h:raise ValueError(f"changed input {p}")

def loader(root):
    for f,h in PARENTS.items():
        pin(root/f,h)
        for n,p in json.loads((root/f).read_bytes())["inputs_sha256"].items():pin(root/n,p)
    sys.path.insert(0,str(root/"proof/causal-issuer-sampler"))
    import check_sampler as sampler
    return sampler

def stage(root,work,sampler):
    entry=sampler.stage(work)
    for n,h in json.loads((root/SAMPLER).read_bytes())["staged_sha256"].items():pin(entry.with_name(n),h)
    # Export only the checked proof equating the ticket-likelihood and overlap certificates.
    path=entry.with_name("bound.rs")
    source=path.read_text();anchor="proof fn agrees("
    if source.count(anchor)!=1:raise ValueError("ambiguous certificate lemma")
    path.write_text(source.replace(anchor,"pub "+anchor))
    # The staged experiment already includes its original joint_environment.rs at crate root.
    # Include the original two stopping modules under that very same root.
    stop=json.loads((root/STOP).read_bytes())["inputs_sha256"]
    for source in ("proof/ideal-attestation/joint_environment.rs","proof/ideal-attestation/joint_routing.rs",
                   "tee/boundary/src/finite_oracle.rs"):
        pin(work/source,stop[source])
    with entry.open("a") as o:
        for n in ("stopped_public_observer.rs","stopped_public_observer_law.rs","handoff.rs","acquired.rs"):
            original=root/"proof/ideal-attestation"/n if n.startswith("stopped_public") else HERE/n
            if n.startswith("stopped_public"):pin(original,stop[str(original.relative_to(root))])
            entry.with_name(n).write_bytes(original.read_bytes())
            o.write('\ninclude!("'+n+'");\n')
    return entry
