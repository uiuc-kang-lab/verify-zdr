"""Compare causal source-produced and native responder bytes on actual selected native client sockets."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import sys
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FOLDER = 'proof/causal-tcp-flight'
PARENTS = {
    'proof/feedback-responder-reader/evidence.json':'12d6dc7d0243bad97026bdd183711aabcd1e180378e3e3ecf57e69d8ff1e378a',
    'proof/committed-tcp-reader/evidence.json':'f4c3617e584b7f0668af6f44854e6973f0155c0bfa885bc21f99cf89b7c56108',
}


def sha(path):
    with path.open('rb') as file:
        return hashlib.file_digest(file,'sha256').hexdigest()


def digest(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def require(value, message):
    if not value:
        raise ValueError(message)


def prepare(root, args, work):
    parents = {}
    for path, pin in PARENTS.items():
        require(sha(root/path)==pin,'wrong predecessor '+path)
        parents[path] = json.loads((root/path).read_bytes())
    tcp = parents['proof/committed-tcp-reader/evidence.json']
    if hasattr(args,'verus'):
        tools = parents['proof/feedback-responder-reader/evidence.json']['tools_sha256']
        require(all(sha(args.verus.resolve().parent/name)==pin for name,pin in tools.items()),
                'different Verus or solver tool')
    for path, wanted in tcp['inputs_sha256'].items():
        require(sha(root/path)==wanted,'changed native fixture source '+path)
    require(tcp['images']=={name:sha(getattr(args,name)) for name in ('client','original','framed')}, 'different native image')
    require(tcp['native_tools_sha256']=={name:sha(getattr(args,name)) for name in ('clang','lld','qemu')}, 'different native tools')
    sys.path.insert(0,str(root/'proof/native-wipe'))
    import check as loader
    require(Path(loader.__file__).resolve()==root/'proof/native-wipe/check.py','incorrect ELF fixture loader')
    sys.path.insert(0,str(root/'proof/model-decoder'))
    sys.path.insert(0,str(root/'proof/committed-tcp-reader'))
    from second_flight_ingress_vectors import fixtures
    guest,services = fixtures(args.client,{k:getattr(args,k) for k in ('original','framed')},work,args.clang,args.lld,tcp['images'])
    require(sha(guest)==tcp['native_reader_sha256'] and {k:sha(v) for k,v in services.items()}==tcp['service_runners'],
            'different native function runners')
    return guest,services,tcp


def audit(trace, stops):
    first,ready,packet,ended = {},set(),{1:b'',3:b''},set()
    history = b''
    for event in trace['events']:
        o, action, *args = event
        require(o in stops and o not in ended, 'event after terminal or wrong owner')
        if action == 'first':
            wire = bytes.fromhex(args[0])
            require(o not in first and len(wire)==52 and wire[:4]==b'\0\0\0\x30', 'invalid source frame or duplicate')
            first[o] = wire
        elif action == 'ready':
            require(o in first and o not in ready, 'ready without an addressed first flight')
            ready.add(o)
        elif action == 'read':
            demand, text = args
            data = bytes.fromhex(text)
            old = len(packet[o])
            need = (4 if old<4 else 52)-old
            count = 1 if not history else 1+(history[-1]%19)
            require(o in ready and demand==need and 0<len(data)==min(count,need,stops[o]-old),
                    'unobserved first or invalid feedback-driven read')
            packet[o] += data
            history += data
        else:
            require(o in ready and args==[stops[o]] and len(packet[o])==stops[o]
                    and action==('channel' if stops[o]==52 else 'eof_io_error'), 'terminal cut differs')
            row = trace['client_returns'][str(o)]
            require(row['prequeued']==0 and row['first_sha256']==hashlib.sha256(first[o]).hexdigest()
                    and row['final_bytes']==stops[o] and row['kind']==action, 'native evidence does not match the causal stream')
            reads=[(e[2],len(bytes.fromhex(e[3]))) for e in trace['events'] if e[:2]==[o,'read']]
            if stops[o]<52:
                reads.append(((4 if stops[o]<4 else 52)-stops[o],0))
            require(reads==list(map(tuple,row['recvfrom'])), 'missing or altered actual native receive')
            ended.add(o)
    require(ended==set(stops), 'missing terminal or owner')
    return sum(len(packet[o]) for o in ended)


def report(args):
    root=args.source.resolve()
    with tempfile.TemporaryDirectory(dir=args.work) as directory:
        work=Path(directory)
        guest,services,tcp=prepare(root,args,work)
        import loopback
        require(loopback.send_rows('18 sendto(7,"a,b,c",9,MSG_NOSIGNAL,NULL,0) = 9',7)==[(9,9)],
                'quoted native send-buffer punctuation changed the syscall counts')
        # The native fixture and the Verus staging chain use different modules named check.
        build=subprocess.run([sys.executable,'-B',HERE/'participant_build.py','--root',root,
                              '--work',work/'source','--verus',args.verus.resolve()],
                             check=True,stdout=subprocess.PIPE,text=True)
        checked=json.loads(build.stdout)
        generator=Path(checked.pop('executable'))
        def compare_profile(pair):
            profile,cpu=pair
            matrix, samples = {}, {}
            events = Counter()
            for cut in range(53):
                stops={1:cut,3:52-cut}
                observed=loopback.compare(guest,args.qemu,cpu,services[profile],generator,stops)
                require(audit(observed,stops)==52,'checked cut coverage')
                matrix[str(cut)] = digest(observed)
                events.update(e[1] for e in observed['events'])
                if cut in (0,17,52):
                    samples[str(cut)] = observed
            stops={1:52,3:52}
            fresh=loopback.compare(guest,args.qemu,cpu,services[profile],generator,stops,fresh=True)
            require(audit(fresh,stops)==104,'fresh complete channels')
            require(fresh['client_returns']['1']['first_sha256']!=fresh['client_returns']['3']['first_sha256'],
                    'fresh first flight identities coincide')
            bundle={'pair_trace_sha256':matrix,'sample_traces':samples,'events':dict(events)}
            stats={'matrix_sha256':digest(matrix),'fixed_pair_comparisons':53,
                   'fresh_pair_comparisons':1,'fresh_complete_native_client_returns':4}
            return f'{profile}/{cpu}',bundle,stats

        pairs=[(name,cpu) for name in services for cpu in ('cortex-a53','max')]
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            results=list(workers.map(compare_profile,pairs))
        fixed=results[0][1]
        require(all(bundle==fixed for _,bundle,_ in results),'CPU/profile changes the retained public histories')
        groups={name:stats for name,_,stats in results}
        negatives=loopback.controls(generator,{o:loopback.Setup.public_fixture(o) for o in loopback.OWNERS})
    return {'schema':'causal-native-tcp-flight-v1','parents_sha256':PARENTS,'images':tcp['images'],
            'native_tools_sha256':tcp['native_tools_sha256'],'native_reader_sha256':tcp['native_reader_sha256'],
            'service_runners':tcp['service_runners'],'participant':checked,'profiles':groups,'observations':fixed,
            'semantic_controls':negatives,'inputs_sha256':{FOLDER+'/'+f.name:sha(f) for f in HERE.iterdir()
                      if f.suffix in ('.py','.rs','.md')},
            'scope':{'public_fixture_ready_entry':True,'initial_second_flight_bytes':0,'actual_first_before_generation':True,
                'addresses_per_arm':2,'source_has_client_ephemeral':False,'same_seed_across_compared_arms':True,
                'positive_byte_basis':'peer send data with original addressed syscall demand and return count',
                'fresh_initiator_after_source_begin':True,'attestation_executed':False,'deployment_distribution':None}}


def main():
    if not __debug__:
        raise SystemExit('run the native fixture dependencies with Python assertion checks enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,default=HERE.parents[1])
    for name in ('work','client','original','framed','clang','lld','qemu','verus'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--jobs',type=int,choices=(1,2),default=1,help='parallel native profile exercises')
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    output=json.dumps(report(a),indent=2,sort_keys=True)+'\n'
    if a.check:
        require(output==(HERE/'evidence.json').read_text(),'receipt differs from fresh causal replay')
        print('Verified causal native and generated TCP returns on both services and CPU models.')
    else:
        print(output,end='')


if __name__=='__main__':
    main()
