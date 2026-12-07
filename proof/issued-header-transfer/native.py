"""Replay the reached request-header loop from the selected ARM64 executable."""
import hashlib
import json
import sys
from stage import CAUSAL, NATIVE, PARENTS, sha


def replay(root, image):
    if sha(root/NATIVE)!=PARENTS[NATIVE]:
        raise ValueError('changed native source receipt')
    source=json.loads((root/NATIVE).read_bytes())
    parent=json.loads((root/CAUSAL).read_bytes())
    if sha(image)!=source['client_elf_sha256'] or sha(image)!=parent['images']['client']:
        raise ValueError('different trusted-client executable')
    for path,digest in source['source_sha256'].items():
        if sha(root/path)!=digest:
            raise ValueError('changed native proof input '+path)
    sys.path.insert(0,str((root/NATIVE).parent))
    from client_transport_handoff_io import cursor
    from client_transport_handoff import path as request_path
    selected={k:v for k,v in source['cuts'].items() if k.startswith('request_header/')}
    image=image.read_bytes()
    if len(selected)!=16:
        raise ValueError('incomplete request-header cuts')
    for key,expected in selected.items():
        phase,mode,event,callbacks=key.split('/')
        if cursor(image,phase,event,mode,callbacks)!=expected:
            raise ValueError('different native transfer '+key)
    entries={name:source['cuts']['request/'+name] for name in ['empty','scalar','vector','bad_seal_count']}
    for kind,expected in entries.items():
        if request_path(image,kind)!=expected:
            raise ValueError('changed encrypted request to header linkage '+kind)
    return {'entry_cases':len(entries),'entry_obligations':sum(x['obligations'] for x in entries.values()),
            'entry_sha256':hashlib.sha256(json.dumps(entries,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
            'cases':len(selected),'obligations':sum(x['obligations'] for x in selected.values()),
            'cut_set_sha256':hashlib.sha256(json.dumps(selected,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
            'linux_syscall':206,'flags':0x4000,'request_bytes':'4 - returned prefix',
            'start':'reached request-header write head','modes':['checked','direct']}


if __name__=='__main__':
    from pathlib import Path
    print(json.dumps(replay(Path.cwd(),Path(sys.argv[1])),sort_keys=True))
