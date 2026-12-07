"""Replay the selected release's allocation call, success edge and first send head."""
import hashlib
import inspect
import json
import sys
from pathlib import Path
from stage import ENCODER,HEADER,NATIVE,PARENTS,sha



def commitment(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def replay(root,client):
    if sha(root/NATIVE)!=PARENTS[NATIVE] or sha(root/ENCODER)!=PARENTS[ENCODER]:
        raise ValueError('changed native parent')
    parent=json.loads((root/NATIVE).read_bytes());header=json.loads((root/HEADER).read_bytes())
    enc=json.loads((root/ENCODER).read_bytes())
    if sha(client)!=parent['client_elf_sha256'] or header['images']!=enc['images'] or sha(client)!=header['images']['client']:
        raise ValueError('different selected native client')
    for path,digest in parent['source_sha256'].items():
        if sha(root/path)!=digest:raise ValueError('changed native input '+path)
    sys.path.insert(0,str((root/NATIVE).parent))
    from check_client_transport_handoff import cli,path
    from client_transport_handoff import Handoff
    from client_transport_handoff_io import cursor
    import triton
    module=Path(inspect.getfile(triton))
    solvers={'triton':sha(module),**{p.name:sha(p) for p in module.with_name('triton_library.libs').glob('*.so*')}}
    if solvers!=enc['solver_tools_sha256']:
        raise ValueError('different ARM/SMT implementation')
    raw=client.read_bytes();cuts={}
    for key in parent['cuts']:
        elems=key.split('/')
        if elems[0]=='cli':proof=cli(raw,elems[1])
        elif elems[0]=='request':proof=path(raw,elems[1])
        elif elems[0]=='request_header':proof=cursor(raw,elems[0],elems[2],elems[1],elems[3])
        else:continue
        if proof!=parent['cuts'][key]:raise ValueError('different native path '+key)
        cuts[key]=proof
    if len(cuts)!=25:raise ValueError('missing parent cuts')
    # A successful issued request in the two profiles has at most 16,392
    # body bytes (eight-byte prefix plus at most 16,384 UTF-8 bytes).
    def layout(extra):
        s=Handoff(raw)
        n=s.length(8,16392,256)
        s.put(x27=n)
        s.start(0x38a078);s.until(0x38b0d0)
        s.args('exact ciphertext layout',n+s.bv(extra),1)
        s.add('allocation link',s.word('x30'),0x38a084)
        return s.result()

    def returning(ok,expect_success):
        s=Handoff(raw)
        if ok:
            ptr=s.symbol('valid_returned_allocation',0x520000)
            s.domain.append(s.a.distinct(ptr,s.bv(0)))
        else:ptr=s.bv(0)
        s.put(x0=ptr);s.start(0x38a084);s.ins()
        s.add('nonnull edge',s.word('pc'),0x38a088 if expect_success else 0x38a334)
        return s.result()

    s=Handoff(raw);s.start(0x384130);s.ins()
    s.add('first header entry',s.word('pc'),0x384144)
    actual={'ciphertext_layout':layout(25),'nonnull':returning(True,True),'null':returning(False,False),
            'initial_header_branch':s.result()}
    controls={}
    for label,call,marker in [
            ('request_record_is_not_ciphertext_layout',lambda:layout(9),'exact ciphertext layout'),
            ('null_cannot_release_header',lambda:returning(False,True),'nonnull edge')]:
        try:call()
        except ValueError as err:
            if marker not in str(err):raise
            controls[label]=marker
        else:raise ValueError('false native claim '+label)
    return {'parent_cuts':len(cuts),'parent_cut_sha256':commitment(cuts),
            'parent_obligations':sum(v['obligations'] for v in cuts.values()),
            'local_cuts':actual,'false_native_claims':controls,'solver_sha256':solvers,
            'layout_call':'0x38a080 -> 0x38b0d0','nonnull_edge':'0x38a084 -> 0x38a088',
            'first_header_edge':'0x384130 -> 0x384144','layout_alignment':1}


if __name__=='__main__':
    print(json.dumps(replay(Path.cwd(),Path(sys.argv[1])),sort_keys=True))
