"""Rebuild the native finite step programs, two-row proof, and group laws."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from program import generate
import kernel

HERE=Path(__file__).resolve().parent
LEAF=Path('proof/p384-native-point-combination')
CLIENT='4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38'
REV='984584d05b04b3012ecb52ed03c71751a395fee9'
PARENTS={
    "proof/p384-affine-verdict-bridge/evidence.json":"8092af2e9c05a0df40f83b8dabf0daabf5415da2a0d3ba4f4f7d170569f92ba3",
    "proof/client-p384-native-contract/evidence.json": "446869b47dff461516bbfa13fc745e1628257191744522e023300b34e2b495d3",
    "proof/client-p384-point-mul/evidence.json": "70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e",
    "proof/client-p384-equation/evidence.json": "b45e4e97b2b03bdcd22dd6a5e9716c85a53c76ef325f634a3a4af0f97d382f6a",
    "proof/client-p384-wnaf/evidence.json": "51a664ca145303a32a4e1004a218267f711d01d29e4197bc70df4d5d935dcb5c",
    "proof/client-p384-scalar-flags/evidence.json": "8c49853348dfb5b71332ddc14085a25f15558457ec659f015de8782bafa7d830",
    "proof/client-p384-key-copy/evidence.json": "216cfa137fbdf91320aba9b2c87312ec10d3dad38cbb79ae93ff3c756cb5d557",
    "proof/client-p384-point-add/evidence.json": "4b568c77d9e6d40ef81f227e4187cad35572ddf5124f479c2cb8b6be7057909e",
    "proof/client-p384-point-double/evidence.json": "2225ad9eaf1e1999411531f838cc33c9ee63c7ed702d7d61c874e2128259f7af",
    "proof/client-p384-field-sub/evidence.json": "6ad27745e93e8488d4852e58e7044d3af7193bbec6492a215d8e7049164df1dc",
    "proof/client-p384-batch-affine/evidence.json": "201067ea5210f0f18f2d5aca2c07d5ad24ebe9eb0bfea10b0cdf80e616a6fa31",
    "proof/client-p384-point-blind/evidence.json": "3b2b1f8d1536f78efcd6eb7ed195632f9b0eeaeccdbb2f241afa2ee809a7ad02",
    "proof/client-p384-blind-caller/evidence.json": "db8b4abd1ab243273fd38bbfffb127f5a90b568935792f48a1b28211a1783d1c",
    "proof/client-p384-blind-storage/evidence.json": "a2fda587a87c0d225223aa0d59402460882cdc93841e9cdc287023a3300f560d",
    "proof/client-p384-accumulator-errors/evidence.json": "fce8b646c427eff3c50080baa3f0ea720442cfe3190793b5bfb940d24ae12328"
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def digest(item):
    return sha(json.dumps(item,separators=(',',':'),sort_keys=True).encode())


def require(ok,message):
    if not ok:
        raise ValueError(message)


def strict(verus,work,recoder,steps,article):
    (work/'recoding.rs').write_text(recoder)
    (work/'lib.rs').write_text('mod recoding; mod selected; mod combination; mod physical_point; mod verdict;\n')
    (work/'physical_point.rs').write_bytes((HERE/'physical_point.rs').read_bytes())
    verdict=(HERE/'verdict.rs').read_text()
    (work/'verdict.rs').write_text(verdict)
    cmd=[verus,'--num-threads','1','--rlimit','45','--no-cheating','--triggers-mode','silent','--crate-type','lib','lib.rs']
    def run(selected,full):
        (work/'selected.rs').write_text(selected)
        (work/'combination.rs').write_text(full)
        return subprocess.run(cmd,cwd=work,capture_output=True,text=True,timeout=180)
    baseline=run(steps,article)
    matched=re.search(r'verification results:: (\d+) verified, 0 errors',baseline.stdout)
    require(baseline.returncode==0 and matched and "warning:" not in baseline.stderr,baseline.stdout+baseline.stderr)
    controls={}
    for title,in_steps,old,new in (
        ('use_public_digits_for_generator',False,'step(o,step(o,previous,0,head(qs)),1,head(gs))',
                                            'step(o,step(o,previous,0,head(gs)),1,head(qs))'),
        ('omit_accumulator_inversion',False,'if p.flip {(o.invert)(s.physical)} else {s.physical}','s.physical'),
        ('advance_table_by_one_base',True,'(o.add)(previous,(o.add)(base,base))','(o.add)(previous,base)'),
        ('skip_final_sign_correction',True,'else if negative {1} else {0}','else if negative {0} else {0}'),
        ('reverse_euclidean_scalar_order',False,'(o.basis)((e*w)%order,(r*w)%order),','(o.basis)((r*w)%order,(e*w)%order),')):
        original=steps if in_steps else article
        require(original.count(old)==1,'mutation anchor '+title)
        altered=original.replace(old,new)
        trial=run(altered,article) if in_steps else run(steps,altered)
        # A parser/type error is not a semantic control.
        summary=re.search(r'verification results:: (\d+) verified, ([1-9]\d*) errors?',trial.stdout)
        require(trial.returncode!=0 and summary and
                ('postcondition not satisfied' in trial.stderr or 'assertion failed' in trial.stderr),
                title+': '+trial.stdout+trial.stderr)
        controls[title]='proof rejected'
    for title,old,new in (
            ('accept_comparison_to_y','Some((x,_))=>if x%n==r','Some((_,y))=>if y%n==r'),
            ('accept_infinity_as_match','Affine::Infinity=>-1','Affine::Infinity=>1')):
        require(verdict.count(old)==1,'verdict semantic control anchor')
        (work/'verdict.rs').write_text(verdict.replace(old,new))
        trial=run(steps,article)
        require(trial.returncode!=0 and 'postcondition not satisfied' in trial.stderr and
                re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',trial.stdout),
                title+': '+trial.stdout+trial.stderr)
        controls[title]='proof rejected'
    (work/'verdict.rs').write_text(verdict)
    (work/'combination.rs').write_text(article)
    (work/'selected.rs').write_text(steps)
    return int(matched[1]),controls


def execute(a,work):
    require(__debug__ and sha(a.elf.read_bytes())==CLIENT,'different native client')
    parents={}
    for file,pin in PARENTS.items():
        raw=(a.source/file).read_bytes()
        require(sha(raw)==pin,'different parent '+file)
        j=json.loads(raw)
        require(j['client_sha256']==CLIENT and j.get('source_revision',REV)==REV,'parent client/source mismatch')
        parents[file.split('/')[1].removeprefix('client-p384-')]=j
    prior=parents['wnaf']['tools_sha256']
    tools={k:sha(p.read_bytes()) for k,p in dict(verus=a.verus,rust_verify=a.verus.parent/'rust_verify',
               z3=a.verus.parent/'z3',**{'vstd.vir':a.verus.parent/'vstd.vir'},clang=a.clang,lld=a.lld,qemu=a.qemu).items()}
    require(all(prior[k]==v for k,v in tools.items()),'different Verus kernel, solver, runner or compiler')
    run=subprocess.run([sys.executable,'-B',HERE/'native.py',a.source,a.elf,a.clang,a.lld,a.qemu],
                        capture_output=True,text=True,env=os.environ|{'TMPDIR':str(work)},timeout=600)
    require(run.returncode==0,run.stderr[-2400:])
    native=json.loads(run.stdout)
    tools['triton']=native['triton_sha256']
    require(tools['triton']==parents['point-mul']['triton_sha256'],'different native instruction model')
    callback=parents['point-mul']['callback']
    inverse=parents['native-contract']
    require(inverse['consumer']['point_mul']==callback['point_mul_call']=='0x3cbc84' and
            inverse['consumer']['native_sites']==[callback['u1_product_call'],callback['u2_product_call']] and
            callback['affine_x_call']=='0x3cbca0','distinct scalar caller or subsequent affine operation')
    observations=native['observations']
    require(observations==parents['point-mul']['public_points'],'new original helper replay diverges from archived vectors')
    rt=subprocess.run([sys.executable,'-B',HERE/'affine.py',a.source,a.elf,a.clang,a.lld,a.qemu,work],
                      capture_output=True,text=True,env=os.environ|{'TMPDIR':str(work)},timeout=200)
    require(rt.returncode==0,rt.stderr[-1600:])
    downstream=json.loads(rt.stdout)
    end=parents['p384-affine-verdict-bridge']
    require(downstream['bridge']==end['bridge'] and downstream['original_fixtures']==end['native']
            and end['bridge']['affine_call']==callback['affine_x_call'] and end['order_hex']==inverse['order_hex'],
            'distinct affine output, group order or Rust signature disposition')
    rec='proof/client-p384-wnaf/recoding.rs'
    source=(a.source/rec).read_text()
    steps=generate(native)
    compiled=(HERE/'combination.rs').read_text()
    verification,controls=strict(a.verus,work,source,steps,compiled)
    subgroup=work/'hol'
    subgroup.mkdir()
    group=kernel.verify(a.source,HERE,a.hol,subgroup)
    inputs=native['inputs']|downstream['inputs']
    for path in (rec,'proof/client-p384/fixture.S','proof/client-p384-point-mul/public.c','proof/p384-affine-verdict-bridge/public.c',
                 'proof/client-sha384/evidence.json'):
        inputs[path]=sha((a.source/path).read_bytes())
    for p in HERE.iterdir():
        if p.suffix in ('.py','.md','.ml','.rs'):
            inputs[str(LEAF/p.name)]=sha(p.read_bytes())
    return dict(schema=1,client_sha256=CLIENT,source_revision=REV,parents_sha256=PARENTS,inputs_sha256=inputs,
                tools_sha256=tools,hol=group,strict_verus_obligations=verification,
                theorems=['native_point_combination','ecdsa_point_at_affine_call','returned_coordinates','native_verified_status'],
                callback=callback,verdict=downstream['bridge'],
                verdict_examples_sha256=digest(downstream['original_fixtures']),
                field_hex=end['field_hex'],order_hex=end['order_hex'],
                source_rows=parents['scalar-flags']['original_recoding_rows'],
                schedule=dict(generated_verus_sha256=sha(steps.encode()),row_programs_sha256=digest(native['cases']),
                              odd_table_programs_sha256=digest(native['preparation']),row_classes=len(native['cases']),
                              window_pairs=len(native['preparation']),columns=native['columns'],finish=native['final'],
                              successful_affine_args=['group','same output point','caller X destination','null Y','same context'],
                              public_row_then_generator_row=True,proves_per_window_slot_bounds=True),
                public_examples={cpu:dict(cases=len(rows),results_sha256=digest(rows),
                        infinity_cases=sorted(k for k,v in rows.items() if v['infinity'])) for cpu,rows in observations.items()},
                scope=dict(ordinary_prime_group=True,successful_framed_point_operations=True,
                           blinding_field_successes_required=6,requires_valid_live_storage=True,
                           preserved_projective_representation=True,assumes_digit_value_equations=False,
                           includes_cancellation=True,uses_qualified_affine_x_arithmetic=True,proves_signed_status_for_admitted_inputs=True,
                           proves_arbitrary_helper_success=False,proves_operator_release=False),
                semantic_controls=controls|native['native_mutants'])


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--source',type=Path,default=HERE.parents[1])
    for k in ('elf','verus','hol','clang','lld','qemu','work'):
        p.add_argument('--'+k,type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True);mode.add_argument('--check',action='store_true');mode.add_argument('--write',type=Path)
    a=p.parse_args()
    for k in ('source','elf','verus','hol','clang','lld','qemu','work'):
        setattr(a,k,getattr(a,k).absolute())
    with tempfile.TemporaryDirectory(dir=a.work) as tmp:
        raw=(json.dumps(execute(a,Path(tmp)),indent=2,sort_keys=True)+'\n').encode()
    if a.check:
        require(raw==(HERE/'evidence.json').read_bytes(),'different complete receipt')
    else:
        a.write.write_bytes(raw)
    print(sha(raw))


if __name__=='__main__':
    main()
