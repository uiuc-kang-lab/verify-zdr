"""Compare the returned CLI input article with the selected reader and encoder after a local connection."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "input_vectors.rs.in"
LATE = "6d7f717f77021c530a2eed1a29214c15d886d43ed238bc0d53fd3d7cad844ef5"
EXPECTED = [
    "All 256 admitted token headers matched after connection",
    "Split UTF-8 scalar boundaries, six invalid byte sequences and three rejected token counts matched",
    "Empty, near-limit, exact-limit, two full-buffer and three terminal read schedules matched",
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def native(work, root, nodes, article):
    """Build an ordinary article crate on the supplied authenticated late-recipient graph."""
    v2 = root / "proof/shared-responder-v2"
    sys.path.insert(0, str(v2 / "delayed-prompt"))
    import check_prompt_port as selected

    lib = root / ".tools/verus-source/source/vstd"
    source = nodes["confined_boundary"][0].parent
    for name in ("prompt.rs", "offer.rs"):
        if (source / name).read_bytes() != (root / "tee/boundary/src" / name).read_bytes():
            raise ValueError(f"different staged boundary {name}")
    for rev in selected.CLIENT_REVISIONS:
        for name in (selected.CLI, selected.PROTOCOL, selected.PROMPT):
            if subprocess.check_output(["git","show",f"{rev}:{name}"],cwd=root) != (root / name).read_bytes():
                raise ValueError(f"different selected source {name} at {rev}")
    cli = (root / selected.CLI).read_text()
    helpers = cli[cli.index("struct PromptSource<R>"):cli.index("struct ClientOutput<W>")]
    start = cli.index("    let input = read_prompt(unbuffered")
    if cli.index("let session = protocol::connect_nitro(") >= start or cli.index("let response = protocol::request(") < start:
        raise ValueError("different selected authentication or submission order")
    encoding = selected.once(cli[start:cli.index("    drop(input);",start)],"unbuffered(&std::io::stdin())?","input")
    session = root / "tee/nitro/tests/session.rs"
    tests = session.read_text()
    authority = tests[tests.index("#[derive(Clone)]"):tests.index("fn roundtrip(")]
    rust = FIXTURE.read_text()
    for mark, code in (("/* selected prompt read */",helpers),("/* selected encoding */",encoding),
                       ("/* local evidence authority */",authority)):
        rust = selected.once(rust,mark,code)
    (work / "main.rs").write_text(rust)

    # All import paths are ordinary Cargo packages over the same staged sources as Verus.
    p = lambda x: json.dumps(str(x))
    def package(name):
        dst = work / name
        if dst.exists() or name == "tokenizer_std_specs":
            return
        dst.mkdir()
        src,deps = nodes[name]
        manifest = (f'[package]\nname={p(name)}\nversion="0.1.0"\nedition="2021"\n'
                    f'[lib]\npath={p(src)}\n[dependencies]\nvstd={{path={p(lib)}}}\n')
        for dep in deps:
            if dep != "tokenizer_std_specs":
                package(dep)
                manifest += f'{dep}={{path="../{dep}"}}\n'
        if name == "confined_inference":
            manifest += '[features]\ndefault=["decoder","tokenizer"]\ndecoder=[]\ntokenizer=[]\n'
        if name == "confined_boundary":
            manifest += '[features]\nclient-io=[]\n'
        (dst / "Cargo.toml").write_text(manifest)
    package("owned_application")
    (work / "Cargo.toml").write_text(f'''[package]
name="returned-input-vectors"
version="0.1.0"
edition="2021"
[lib]
name="cli_input"
path={p(article)}
[[bin]]
name="returned-input-vectors"
path="main.rs"
[dependencies]
vstd={{path={p(lib)}}}
confined_boundary={{path="confined_boundary",features=["client-io"]}}
confined_inference={{path="confined_inference"}}
owned_application={{path="owned_application"}}
confined-nitro={{path={p(root/"tee/nitro")},default-features=false}}
confined-tee={{path={p(root/"tee")}}}
snow={{path={p(root/"tee/vendor/snow")},default-features=false,features=["default-resolver","use-getrandom","use-curve25519","use-sha2","use-chacha20poly1305"]}}
zeroize={{version="=1.8.2",features=["alloc"]}}
[patch.crates-io]
snow={{path={p(root/"tee/vendor/snow")}}}
aws-nitro-enclaves-nsm-api={{path={p(root/"tee/vendor/aws-nitro-enclaves-nsm-api")}}}
''')
    lock = root / "tee/Cargo.lock"
    shutil.copyfile(lock,work / "Cargo.lock")
    subprocess.run(["cargo","metadata","--offline","--format-version=1"],cwd=work,check=True,stdout=subprocess.DEVNULL)
    packages = selected.registry(work / "Cargo.lock")
    if not packages or not packages <= selected.registry(lock):
        raise ValueError("unrecognized registry packages")
    subprocess.run(["cargo","build","--release","--locked","--offline","--quiet"],cwd=work,check=True)
    metadata = json.loads(subprocess.check_output(["cargo","metadata","--offline","--locked","--no-deps","--format-version=1"],cwd=work))
    out = subprocess.check_output([Path(metadata["target_directory"])/"release/returned-input-vectors"],text=True,timeout=120).splitlines()
    if out != EXPECTED:
        raise ValueError("different input coverage: "+repr(out))
    inputs = [root/selected.CLI,root/selected.PROTOCOL,root/selected.PROMPT,root/"tee/boundary/src/offer.rs",session,lock,
              article,FIXTURE,Path(__file__).resolve(),nodes["owned_application"][0].with_name("late_private_port.rs")]
    return {"suites":out,"connected_cases":274,"registry_packages":len(packages),"selected_client_revisions":selected.CLIENT_REVISIONS,
            "source_sha256":{x.name:digest(x) for x in inputs},"generated_driver_sha256":digest(work/"main.rs")}


def run(root,work,article):
    v2 = root / "proof/shared-responder-v2"
    sys.path.insert(0,str(v2))
    import check_late_private_recipient as late
    receipt = v2 / "late-private-recipient-evidence.json"
    if digest(receipt) != LATE:
        raise ValueError("different delayed-recipient receipt")
    archive = json.loads(receipt.read_bytes())
    staged = work / "source"
    staged.mkdir()
    _,left,right,nodes = late.stage(staged)
    if (late.sources(nodes,left,right) != (archive["verified_public_trees_sha256"],archive["verified_private_sources_sha256"])
            or late.joint.inputs(nodes) != archive["dependency_closure"]):
        raise ValueError("different delayed-recipient source graph")
    cargo = work / "ordinary"
    cargo.mkdir()
    return {"late_recipient_sha256":LATE,**native(cargo,root,nodes,article)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root",type=Path,default=Path.cwd())
    parser.add_argument("--work",type=Path,required=True)
    parser.add_argument("--article",type=Path,default=HERE.parent/"cli_input.rs")
    args = parser.parse_args()
    dest = args.work.resolve()
    dest.mkdir()
    print(json.dumps(run(args.root.resolve(),dest,args.article.resolve()),indent=2,sort_keys=True))
