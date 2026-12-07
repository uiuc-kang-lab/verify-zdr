"""Execute a full genuine original delivery while the selected V2 recipient is still unauthenticated."""
import argparse,hashlib,json,os,shutil,subprocess,sys,tomllib
from pathlib import Path
HERE=Path(__file__).resolve().parent
EXPECTED='Original received its returned private record after its own receipt flush while V2 remained unauthenticated and read zero prompt bytes'

def run(work,root,weights):
    sys.path.insert(0,str(root/'proof/shared-responder-v2/delayed-prompt'));import check_late_vector as old
    sys.path.insert(0,str(HERE));import stage_independent_private as stage
    cargo=old.stage_fixture(work,root,root/'proof/shared-responder-v2')
    pkg=cargo/stage.CRATE;pkg.mkdir();toml='[package]\nname="independent_private"\nversion="0.1.0"\nedition="2021"\n[lib]\npath="independent_private.rs"\n[dependencies]\n'
    toml+='vstd={path='+json.dumps(str(root/'.tools/verus-source/source/vstd'))+'}\n'
    for f in (stage.ARTICLE,stage.ROUNDS):shutil.copyfile(f,pkg/f.name)
    toml+=''.join(f'{n}={{path="../{n}"}}\n' for n in stage.DEPS if n!='tokenizer_std_specs');(pkg/'Cargo.toml').write_text(toml)
    p=cargo/'Cargo.toml';p.write_text(p.read_text()+f'{stage.CRATE}={{path="{stage.CRATE}"}}\n')
    p=cargo/'main.rs';s=p.read_text();prefix='        let mut pa=Body(';end='    });\n    println!("Reverse old seats preserved both authenticated handshakes, both original grants and their byte-identical addressed request frames");';assert s.count(prefix)==s.count(end)==1
    cut=s.index(prefix);stop=s.index(end,cut);s=s[:cut]+(HERE/'original_vector.rs.in').read_text()+s[stop:];s=s.replace(end,'    });\n    println!("'+EXPECTED+'");');p.write_text(s)
    p=cargo/'legacy.rs';p.write_text(p.read_text()+(HERE/'original_vector_service.rs.in').read_text())
    subprocess.run(['cargo','metadata','--offline','--format-version=1'],cwd=cargo,check=True,stdout=subprocess.DEVNULL)
    def packages(p):return {(v['name'],v['version'],v['checksum']) for v in tomllib.loads(p.read_text())['package'] if v.get('source','').startswith('registry+')}
    pins=packages(cargo/'Cargo.lock');assert pins and pins<=packages(root/'tee/Cargo.lock')
    subprocess.run(['cargo','build','--offline','--locked','--release','--quiet'],cwd=cargo,check=True)
    target=Path(os.environ.get('CARGO_TARGET_DIR',str(cargo/'target')));out=subprocess.check_output([target/'release/late-recipient',weights],text=True,timeout=90).splitlines()
    if out!=[EXPECTED]:raise ValueError('unexpected private observation '+repr(out))
    inputs=(Path(__file__),stage.ARTICLE,stage.ROUNDS,HERE/'original_vector.rs.in',HERE/'original_vector_service.rs.in',cargo/'main.rs',cargo/'legacy.rs')
    return {'out':out,'registry':len(pins),'sources':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--work',type=Path,required=True);p.add_argument('--root',type=Path,default=Path.cwd());p.add_argument('--weights',type=Path);a=p.parse_args();a.work.mkdir();root=a.root.resolve();print(json.dumps(run(a.work.resolve(),root,a.weights.resolve() if a.weights else root/'.tools/qwen3/weights.bf16'),indent=2,sort_keys=True))
