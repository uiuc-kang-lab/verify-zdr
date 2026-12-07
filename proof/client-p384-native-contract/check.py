"""Reproduce the original client circuit, native consumer and closed kernel statements."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import kernel

HERE=Path(__file__).resolve().parent
LEAF=Path('proof/client-p384-native-contract')
CLIENT='4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38'
REV='984584d05b04b3012ecb52ed03c71751a395fee9'
PARENTS = {
    "proof/client-p384-inverse/evidence.json": "d91f4ebad7a471d4146266d43d1ebe5c998e5ad4fb950f4dbcbf239f6239d249",
    "proof/client-p384-inverse-window/evidence.json": "bfcd6716eb518d782d101b9a1660bff13aa047e2dcae7430912eb046c73a542e",
    "proof/client-p384-mont-context/evidence.json": "1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5",
    "proof/client-p384-mont-product/evidence.json": "d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e",
    "proof/client-p384-mont-encode/evidence.json": "718e504c2013516498acbfb713b5283ab6bc61ed04cb75936824707c386c294f",
    "proof/client-p384-mont-decode/evidence.json": "5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57",
    "proof/client-p384-products/evidence.json": "00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9",
    "proof/client-p384-wide-remainder/evidence.json": "711d7983da6dcf6754ddf7a38df0455e07b290dc1d0bf2ca6a0f4d662cdf173e",
    "proof/client-p384-digest-lifetime/evidence.json": "033ee4b11a20e0b73749ee2c4050926f63af29588e7fa60be191dd4f7cbbd518"
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def execute(args, work):
    require(__debug__ and sha(args.elf)==CLIENT,'different client or Python assertion mode')
    pinned={}
    for name,want in PARENTS.items():
        path=args.source/name
        require(sha(path)==want,'parent receipt changed: '+name)
        item=json.loads(path.read_bytes())
        require(item['client_sha256']==CLIENT and item.get('source_revision',REV)==REV,'parent client mismatch')
        pinned[name.split('/')[1].removeprefix('client-p384-')]=item
    def child(script,arguments):
        cmd=[sys.executable,'-B',HERE/script,*map(str,arguments)]
        result=subprocess.run(cmd,capture_output=True,text=True,timeout=1000)
        require(result.returncode==0,script+': '+result.stderr[-1800:])
        return json.loads(result.stdout)
    graph=child('circuit.py',[args.source,args.elf])
    require(graph['llvm_sha256']=='3523f50f635d2a1ea47518a392451f2854b92823ceaf1345fb806099dd1a3b8a',
            'wrong LLVM decoder')
    fixture_dir=work/'fixture'
    fixture_dir.mkdir()
    options=[v for name in ('source','elf','solver','clang','lld','qemu') for v in ('--'+name,getattr(args,name))]
    results=child('physical.py',options+['--work',fixture_dir])
    tools=results['tools']
    expected=pinned['products']
    require(tools==expected['native_tool_sha256']|{'solver':expected['solver_sha256'],
            'capstone':expected['decoder_library_sha256']},'word solver, native runner or decoder differs')
    context=pinned['mont-context']['contexts']['order']
    n=graph['order']
    require(context['modulus_hex']==f'{n:x}' and context['rr_hex']==results['rr'][2:] and
            context['ri']==384 and context['rr_sign']==0 and context['rr_top']==6 and
            (n*int(context['n0_hex'],16)+1)%(1<<64)==0,'ordinary group order Montgomery context')
    wide=pinned['wide-remainder']
    require(wide['source_modular_product_call_sites']==results['consumer']['native_sites'] and
            wide['input_limb_counts']==list(range(13)) and int(wide['public_input_limit_exclusive'])==1<<768,
            'successful Euclidean reducer does not cover the actual consumer')
    hol_work=work/'hol'
    hol_work.mkdir()
    run,source_count=kernel.prepare(args.source,args.hol,hol_work)
    th=kernel.certificate(args.source,HERE,args.hol,hol_work,graph,run,source_count)
    inputs=graph['inputs']|results['inputs']
    # The C driver and borrowed assembly fixture are source inputs too.
    for path in ('proof/client-p384/fixture.S','proof/client-p384-inverse/inverse.ml',
                 'proof/client-p384-inverse-window/window.ml','proof/client-sha384/evidence.json'):
        inputs[path]=sha(args.source/path)
    for path in HERE.iterdir():
        if path.suffix in ('.py','.ml','.md','.c'):
            inputs[str(LEAF/path.name)]=sha(path)
    edges=json.dumps(graph['program'],separators=(',',':')).encode()
    return dict(schema=1,client_sha256=CLIENT,source_revision=REV,parents_sha256=PARENTS,inputs_sha256=inputs,
                order_hex=hex(n),tools_sha256=tools|{'llvm':graph['llvm_sha256']},hol=th,
                graph=dict(ordered_edges_sha256=hashlib.sha256(edges).hexdigest(),core_calls=len(graph['program']),
                           result_node=graph['result'],gathers=len(graph['digits']),stack_mod_64=[0,16,32,48],
                           encoding_radix_squared=results['rr'],decode_radix_inverse=results['radix_inverse']),
                consumer=results['consumer'],native=results['observations'],
                semantic_controls=results['controls']|{'final_table_operand_as_one':graph['substituted_last_operand']},
                scope=dict(ordinary_p384_group=True,successful_native_arithmetic=True,
                           live_disjoint_objects_except_checked_aliases=True,successful_storage_preserving_helpers=True,
                           proves_ec_point_multiplication=False,proves_deployment=False))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--source',type=Path,default=HERE.parents[1])
    for tool in ('elf','hol','solver','clang','lld','qemu','work'):
        cli.add_argument('--'+tool,type=Path,required=True)
    mode=cli.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--write',type=Path)
    args=cli.parse_args()
    for key in ('source','elf','hol','solver','clang','lld','qemu','work'):
        setattr(args,key,getattr(args,key).absolute())
    with tempfile.TemporaryDirectory(dir=args.work) as tmp:
        record=execute(args,Path(tmp))
    raw=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode()
    if args.check:
        require(raw==(HERE/'evidence.json').read_bytes(),'canonical receipt differs')
    else:
        args.write.write_bytes(raw)
    print(hashlib.sha256(raw).hexdigest())


if __name__=='__main__':
    main()
