"""Verify registered checkpoint and packet-origin delivery on the same private call."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_registered_checkpoint as reg
import check_private_delivery_origin as origin
import check_live_public_origin as public
cp=reg.cp
HERE,ROOT=cp.HERE,cp.ROOT
REGISTERED=HERE/'registered_checkpoint_evidence.json'
ORIGIN=HERE/'private_delivery_origin_evidence.json'
PUBLIC=HERE/'live_public_origin_evidence.json'
REGISTERED_SHA='5b3a5c5dc9dc3826f08896dfe1cbfe5df0a7d952186d93bd349f10766b9fb055'
ORIGIN_SHA='42dc4c0de0f65395b2a4a49a3db651aec9be81095917641e577a9886a2d2f532'
PUBLIC_SHA='44a8c7fa6094075516e368391e1c56ffb9100db999a4a0f9f9513b5fac5ff562'
ARTICLE=HERE/'selected_private_delivery.rs'
SHARED=HERE/'selected_private_delivery_registry.rs'
once=reg.once


def add_public(s):
    public.public.extend(s)
    with s.open('a') as dest:dest.write('\n'+public.ARTICLE.read_text())


def expose_producer_observations(root):
    # Refine the observation of the concrete producer and both forwarding types.
    # These are ghost definitions over the original handler's verified calls.
    model=root.with_name('checkpoint_port.rs')
    pin=root.with_name('checkpoint_port')/'registered_checkpoint.rs'
    for path,match,body in [
        (root,'closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)> { self.trace@ }',
         'if self.trace@.len()==0 {None} else {Some(self.trace@.last())}'),
        (model,'closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)> {self.producer.calls()}','self.producer.last_observed()'),
        (pin,'closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)>{self.model.calls()}','self.model.last_observed()'),
    ]:
        addition='\n    closed spec fn last_observed(&self)->Option<(Seq<u8>,Seq<u8>,Completion)> {'+body+'}'
        path.write_text(once(path.read_text(),match,match+addition))


def extend(s,root):
    expose_producer_observations(root)
    add_public(s)
    m=s.parent/'private_ports/ideal_port_events/shared_port_history.rs'
    text=m.read_text()
    marker='    pub fn deliver<G:TrafficOracle'
    start=text.index('ensures final(r).valid()',text.index(marker))
    start=text.index('match out{',start)
    clauses='''out.is_some()==deliverable(old(r),self.binding()),
            (out matches Some(d) ==> released_record(old(r),self.binding(),d.returned())),
            confined_boundary::source_transport_handoff::primitive_laws::<X>() ==> {
                &&& out matches Some(Delivered::Unmatched(_)) ==> delivery_failure(old(r),self.binding())
                &&& relayed_owner(old(r),self.binding()) ==> (out matches Some(Delivered::Qualified(p)) &&
                     p.record@==old(r).ledger().base().view().entries()[self.binding().seat() as int].live().rsend.unwrap().named)
            },
            '''
    text=text[:start]+clauses+text[start:]
    anchor='        let out=account.deliver(&mut r.ledger);'
    text=once(text,anchor,'''        let ghost previous=account;
        assert(old(r).rows()[k as int].live()==Some(previous));
        assert(previous.grant()==g && previous.disciplined());
        assert(r.ledger==old(r).ledger());
'''+anchor+'''
        if let Some(d)=&out {
            proof {
                let hub=old(r).ledger().base();let store=hub.view();let at=store.at(k);
                assert(hub.matches(g));
                assert(SharedConversations::fits(store.entries()[k as int],store.machine()));
                assert(at.valid() && at.id()==g.request_id());
                assert(at.pending()==Some(d.returned()));
                assert(released_record(old(r),g,d.returned()));
            }
        }''')
    m.write_text(text+'\n'+SHARED.read_text())
    parent=root.with_name('checkpoint_port')/'registered_checkpoint.rs'
    with parent.open('a') as dest:dest.write('\npub mod selected_private_delivery;\n')
    folder=parent.with_suffix('');folder.mkdir()
    (folder/'selected_private_delivery.rs').write_bytes(ARTICLE.read_bytes())


def parent(path,digest):
    if cp.sha(path)!=digest:
        raise ValueError('different predecessor '+path.name)
    data=json.loads(path.read_bytes())
    pinned=data.get('parents_sha256',{}) | data.get('inputs_sha256',data.get('input_sha256',{}))
    for name,value in pinned.items():
        if cp.sha(ROOT/name)!=value:
            raise ValueError('changed predecessor input '+name)
    return data


def stage(w,v):
    chosen=parent(REGISTERED,REGISTERED_SHA)
    journal=parent(ORIGIN,ORIGIN_SHA)
    observed=parent(PUBLIC,PUBLIC_SHA)
    for data in (chosen,journal,observed):
        if any(cp.sha(v.parent/n)!=h for n,h in data['tools_sha256'].items()):
            raise ValueError('different pinned toolchain')
    reference=w/'registered-reference'
    reference.mkdir()
    rb,rs,rr=reg.stage(reference)
    for key,directory in [('staged_boundary',rb.parent),('staged_scheduler',rs.parent),('staged_producer',rr.parent)]:
        if cp.tree(directory)!=chosen[key]:
            raise ValueError('changed registered-checkpoint staging '+key)
    b,s=origin.stage(w)
    if cp.tree(b.parent)!=journal['staged_boundary'] or cp.tree(s.parent)!=journal['staged_scheduler']:
        raise ValueError('changed private origination staging')
    cp.extend_boundary(b)
    reg.reg.extend(s)
    reg.extend_registry(s)
    r=cp.stage_model(w);reg.extend_producer(r)
    if cp.tree(r.parent)!=chosen['staged_producer']:
        raise ValueError('different checked producer')
    extend(s,r)
    return b,s,r


def controls(w,v,s,r):
    registry=s.parent/'private_ports/ideal_port_events/shared_port_history.rs'
    wrapper=r.with_name('checkpoint_port')/'registered_checkpoint/selected_private_delivery.rs'
    cases=[
        (registry,'Client::deliver','return no record for a qualified account','let out=account.deliver(&mut r.ledger);',
         'let out=match account.deliver(&mut r.ledger){Some(Delivered::Qualified(_))=>None,other=>other};'),
        (registry,'Client::deliver','explain unmatched using the post-delivery account',
         'delivery_failure(old(r),self.binding())','delivery_failure(final(r),self.binding())'),
        (registry,'unique_relays','omit the public response match',
         'public_origin::at_receive(log,response_index as int)==Some(public_origin::Origin::Unique(j.rsend.unwrap().pos as usize))','true'),
        (wrapper,'deliver','promote an actual unmatched return','let out=port.deliver(r);',
         'let out=match port.deliver(r){Some(Delivered::Unmatched(p))=>Some(Delivered::Qualified(p)),other=>other};'),
        (wrapper,'deliver','drop a genuine qualified response','let out=port.deliver(r);',
         'let out=match port.deliver(r){Some(Delivered::Qualified(_))=>None,other=>other};'),
        (wrapper,'deliver','use another entry of the recipient history','explains(row,trace[2],selected)','explains(row,trace[1],selected)'),
        (wrapper,'deliver','bind the selected output to different bytes','wire==p.record@','wire==p.record@.push(0u8)'),
    ]
    rejected={}
    for module,method,name,old,new in cases:
        is_registry=(module==registry)
        base=cp.events.flags(w,v) if is_registry else [x for x in cp.producer(w,v) if x!='--no-cheating']
        namespace='private_ports::ideal_port_events::shared_port_history' if is_registry else 'checkpoint_port::registered_checkpoint::selected_private_delivery'
        original=module.read_text()
        module.write_text(once(original,old,new))
        try:
            rc,log=cp.capture([*base,'--verify-only-module',namespace,'--verify-function','*'+method,s if is_registry else r],w,ok=False)
        finally:
            module.write_text(original)
        failure=re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)\n',log,re.M)
        if (not rc or not failure or module.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'rlimit|timed? ?out|timeout|resource limit|error\[E',log,re.I)):
            raise ValueError('missing semantic failure for '+name+'\n'+log)
        rejected[name]=sorted(set(failure))
    return rejected


def report(v,b,s,r,counts,rejected,runtime):
    files=[Path(__file__).resolve(),SHARED,ARTICLE,Path(reg.__file__),Path(origin.__file__),Path(public.__file__),
           Path(reg.reg.__file__),Path(cp.__file__),public.ARTICLE,reg.ARTICLE,origin.ARTICLE,origin.ENDPOINT,
           HERE/'shared_port_history_ops.rs',HERE/'ideal_port_events_delivery.rs']
    return {
        'parents_sha256':{str(p.relative_to(ROOT)):cp.sha(p) for p in (REGISTERED,ORIGIN,PUBLIC)},
        'inputs_sha256':{str(p.relative_to(ROOT)):cp.sha(p) for p in sorted(files)},
        'staged_boundary':cp.tree(b.parent),'staged_scheduler':cp.tree(s.parent),'staged_producer':cp.tree(r.parent),
        'tools_sha256':{n:cp.sha(v.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')},
        'verified':counts,'semantic_controls':rejected,'erased':runtime,
        'scope':'Private registry returns derived from the actual account delivery under resident primitive laws and a fixed '
                'checkpoint digest. A qualified result binds the released bytes and submitted owner record to selected '
                'BF16 weights or an actual hash collision. An unmatched result has its original private source failure. '
                'Faithful chronological relays with both unique public origins yield the qualified result. '
                'Platform/operator approval, native refinement, cryptographic advantage and liveness retain separate premises.'}


def run(w,v):
    b,s,r=stage(w,v)
    counts=cp.events.model_export(w,v)
    counts['boundary']=cp.boundary(w,v,b)
    counts['scheduler']=cp.strict([*cp.events.flags(w,v),'--no-cheating','--compile','--export',w/'events.vir',s],w)
    counts['producer']=cp.strict([*cp.producer(w,v),'--compile',r],w)
    negative=controls(w,v,s,r)
    runtime={'registry':reg.reg.erased(w,v,b,s),'checkpoint':reg.erased(w,v,b,s,r)}
    return report(v,b,s,r,counts,negative,runtime)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    a=p.parse_args()
    if not a.verus:p.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='selected-private-delivery-') as tmp:
        result=run(Path(tmp),a.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
