"""Strengthen specifications in the pinned crate without replacing executable bodies."""
import importlib.util
import hashlib
import json
from pathlib import Path
import shutil

HERE=Path(__file__).resolve().parent
ORIGIN='proof/ideal-responder-origin/evidence.json'
ORIGIN_SHA='e8c20159d57281a6a5ddb7d946b72e24eee83552745be66e2d8f1ccadc7d3713'
SERVICE='proof/transparent-issued-service/evidence.json'
NORM='assurance/security-experiment.md'


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def module(path,name):
    loader=importlib.util.spec_from_file_location(name,path)
    result=importlib.util.module_from_spec(loader);loader.loader.exec_module(result)
    return result


def one(source,a,b):
    if source.count(a)!=1:
        raise ValueError('missing or ambiguous proof annotation: '+a[:60])
    return source.replace(a,b)


def annotations(src):
    # Each insertion here is an erased specification or an assertion in an existing
    # proof block. The concrete stage calls the predecessor's unchanged service path.
    p=src/'bridge.rs';s=p.read_text()
    s=one(s,'&&& h.returned().before == backend.issuer.activity()', '&&& crate::route_contract::from_mount(h,backend)\n        &&& h.returned().before == backend.issuer.activity()')
    s=one(s,'&&& o.returned().before==g.source().state().provider().issuer.activity()', '&&& crate::route_contract::from_mount(o,g.source().state().provider())\n            &&& o.returned().before==g.source().state().provider().issuer.activity()')
    p.write_text(s)
    p=src/'transparent_driver.rs';s=p.read_text()
    old='&&& address==p.owner() && closed.owner()==p.owner()'
    s=one(s,old,old+'\n            &&& crate::route_contract::terminal(p,end,closed,w@)')
    # Seed the existential on the two paths where this return discards Opened.
    s=s.replace('proof {assert(offered.valid::<J,A,N>());}', '''proof {assert(offered.valid::<J,A,N>());
            assert(exists|o:Opened<P>| #[trigger] crate::route_contract::from_mount(o,initial.state().provider()) && o.id()==initial.owner());}''')
    old='if c.output()!=first.source().output(){'
    s=one(s,old,'''assert(exists|o:Opened<P>| #[trigger] crate::route_contract::from_mount(o,initial.state().provider()) && o.id()==initial.owner());
            '''+old)
    p.write_text(s)
    p=src/'responder_book.rs';s=p.read_text()
    old='pub closed spec fn size(&self)->nat {self.slots@.len()}'
    s=one(s,old,old+'\n    pub closed spec fn held(&self,i:int)->Option<T>{self.slots@[i].value}')
    # Generic insert and its direct-admission wrapper both preserve this exact value.
    for field in ('kind','Origin::Admission'):
        old=f'final(self).dir(i as int)==(t.owner(),{field},true)'
        s=one(s,old,old+' && final(self).held(i as int)==Some(t)')
    s=one(s,'None=>*final(self)==*old(self)},','None=>old(self).size()==usize::MAX && *final(self)==*old(self)},')
    s=one(s,'&&& b.dir(index as int)==(owner,a.dir(index as int).1,false)','&&& b.dir(index as int)==(owner,a.dir(index as int).1,false) && b.held(index as int).is_none()')
    old='&&& b.log()==a.log().push(Use{slot:index,owner,origin:a.dir(index as int).1,end})'
    s=one(s,old,old+'''
                &&& exists|closed:crate::bridge::Closed<I,H>,v:Option<service::Witness<P,H,N>>|
                    #[trigger] crate::route_contract::terminal(a.held(index as int).unwrap(),end,closed,v)
''')
    old='proof {if e==End::Matched {let v=w@.unwrap();'
    s=one(s,old,'''proof {assert(crate::route_contract::terminal(cap,e,closed,w@));
                assert(exists|c:crate::bridge::Closed<I,H>,v:Option<service::Witness<P,H,N>>|
                    #[trigger] crate::route_contract::terminal(initial.held(index as int).unwrap(),e,c,v));
                if e==End::Matched {let v=w@.unwrap();''')
    p.write_text(s)


def install(src):
    for a,b in [('contracts','route_contract'),('route','fixed_route'),('round','fixed_round')]:
        shutil.copyfile(HERE/(a+'.rs'),src/(b+'.rs'))


def stage(root,w,v):
    if sha(root/ORIGIN)!=ORIGIN_SHA:raise ValueError('changed origin receipt')
    parent=module((root/ORIGIN).with_name('check.py'),'fixed_route_origin')
    entry,_=parent.stage(root,w,v);src=entry.parent
    receipt=json.loads((root/ORIGIN).read_bytes())
    if {p.name:sha(p) for p in src.glob('*.rs')}!=receipt['staged_sha256']:
        raise ValueError('changed source stage')
    annotations(src);install(src)
    entry.write_text(entry.read_text()+'\npub mod route_contract; pub mod fixed_route; pub mod fixed_round;\n')
    return entry,receipt
