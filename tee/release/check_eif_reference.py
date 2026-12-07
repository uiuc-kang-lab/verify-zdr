#!/usr/bin/env python3
"""Compare PCR0..2 with the pinned AWS section-dispatch and hashing code on small inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import eif_measurements
import gate
from test_application_release import EIF_PARTS, EIF_PCRS, fixture_eif


UPSTREAM = {
    'src/defs/eif_hasher.rs': 'e50060df0e8798cf80077162964646bcf14e92877730f1e99dedc9891f5218d9',
    'src/utils/eif_reader.rs': '75b6c6075ed6b45136e3c882154696075816ab80365536ae52b8d65dacc87d1f',
    'src/utils/mod.rs': 'e472f5489b0dfbb72dbc371379cf16c8b0cbd73c46e9fe6a410b70d200f94b61',
}
MANIFEST = """[package]
name = "eif-pcr-reference"
version = "0.1.0"
edition = "2021"
[dependencies]
sha2 = "=0.10.9"
serde = { version = "=1.0.229", features = ["derive"] }
"""


def reference(upstream, work):
    files = {}
    for name, expected in UPSTREAM.items():
        raw = (upstream / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError('AWS reference source differs: ' + name)
        files[name] = raw.decode()
    # Exercise precisely the upstream section routing and get_pcrs. The
    # harness supplies ordered payloads and only prints PCR0, PCR1 and PCR2.
    reader = files['src/utils/eif_reader.rs'].split('match section.section_type {', 1)[1]
    routes = reader.split('EifSectionType::EifSectionSignature =>', 1)[0]
    utils = files['src/utils/mod.rs']
    pcrs = utils[utils.index('pub fn get_pcrs<'):].split('\n}', 1)[0] + '\n}'
    driver = r'''
pub mod eif_hasher;
use eif_hasher::EifHasher;
use sha2::{Digest,Sha384,digest::FixedOutputReset};
use std::{fmt::Debug,io::{self,Read,Write},collections::BTreeMap};
mod hex {
    pub fn encode(bytes: Vec<u8>) -> String {
        bytes.iter().map(|b|format!("{b:02x}")).collect()
    }
}
enum EifSectionType {EifSectionKernel,EifSectionCmdline,EifSectionRamdisk,Other}
PCR_FUNCTION
fn main() -> Result<(),String> {
    let mut input=Vec::new();
    io::stdin().read_to_end(&mut input).unwrap();
    let hash=|| EifHasher::new_without_cache(Sha384::new());
    let (mut image_hasher,mut bootstrap_hasher,mut app_hasher,mut cert_hasher)=(hash()?,hash()?,hash()?,hash()?);
    let mut ramdisk_idx=0;
    let mut pos=0;
    while pos<input.len() {
        let kind=input[pos];
        let n=u32::from_be_bytes(input[pos+1..pos+5].try_into().unwrap()) as usize;
        let buf=input[pos+5..pos+5+n].to_vec();
        pos+=5+n;
        let section=match kind {1=>EifSectionType::EifSectionKernel,2=>EifSectionType::EifSectionCmdline,
            3=>EifSectionType::EifSectionRamdisk,_=>EifSectionType::Other};
        match section { SECTION_ROUTING EifSectionType::Other=>{} }
    }
    let values=get_pcrs(&mut image_hasher,&mut bootstrap_hasher,&mut app_hasher,&mut cert_hasher,Sha384::new(),false)?;
    for name in ["PCR0","PCR1","PCR2"] {println!("{}",values[name]);}
    Ok(())
}
'''
    (work / 'src').mkdir()
    (work / 'Cargo.toml').write_text(MANIFEST)
    shutil.copyfile(gate.ROOT / 'tee/Cargo.lock', work / 'Cargo.lock')
    (work / 'src/eif_hasher.rs').write_text(files['src/defs/eif_hasher.rs'])
    (work / 'src/main.rs').write_text(driver.replace('PCR_FUNCTION', pcrs).replace('SECTION_ROUTING', routes))
    subprocess.run(['cargo', 'build', '--offline', '--target-dir', work / 'target'], cwd=work, check=True)
    return work / 'target/debug/eif-pcr-reference'


def replay(upstream, work):
    binary = reference(upstream, work)
    tests = [EIF_PARTS, EIF_PARTS[:3] + tuple(reversed(EIF_PARTS[3:])),
             EIF_PARTS + ((3, bytes(range(256)) * 32),), EIF_PARTS[:4] + ((3, b''),),
             (EIF_PARTS[1], EIF_PARTS[0], *EIF_PARTS[2:])]
    for index, parts in enumerate(tests):
        rows = b''.join(bytes([kind]) + len(payload).to_bytes(4, 'big') + payload for kind, payload in parts)
        values = subprocess.check_output([binary], input=rows).decode().splitlines()
        pcrs = dict(zip(('PCR0', 'PCR1', 'PCR2'), values, strict=True))
        if index == 0 and pcrs != EIF_PCRS:
            raise ValueError('golden fixture differs from AWS reference')
        image = work / 'test.eif'
        image.write_bytes(fixture_eif(parts))
        eif_measurements.verify(image, gate.record(image), pcrs, False)
    return {'upstream_commit': '6a5fdad1adb981769da31c51377fb82efbb27d97', 'inputs': UPSTREAM,
            'matched_cases': len(tests), 'golden_pcrs': EIF_PCRS}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('aws_image_format', type=Path, help='aws/aws-nitro-enclaves-image-format v0.8.1 checkout')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = replay(args.aws_image_format.resolve(), Path(tmp))
    print(json.dumps(result, indent=2))
