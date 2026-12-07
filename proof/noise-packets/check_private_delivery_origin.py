#!/usr/bin/env python3
"""Join live record origins and the actual private account delivery verdict."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile
import check_live_record_origin as live
from check_application_scheduler import check_hash
from check_executable_observer import capture,sha,strict

HERE,ROOT=live.HERE,live.ROOT
PREVIOUS=HERE/'live_record_origin_evidence.json'
ARTICLE=HERE/'private_delivery_origin.rs'
ENDPOINT=HERE/'private_delivery_origin_endpoint.rs'
once,ensure=live.once,live.ensure


def stage(work):
    check_hash(PREVIOUS,'d9f2f6bd89bd9913bc682ab0cc722ed12c7bbca200dc962e2a4838d5c82f20ff')
    old=json.loads(PREVIOUS.read_bytes())
    for n,digest in old['input_sha256'].items():check_hash(ROOT/n,digest)
    b,s=live.stage(work)
    for n,digest in old['staged_boundary'].items():check_hash(b.parent/n,digest)
    for n,digest in old['staged_scheduler'].items():check_hash(s.parent/n,digest)
    path=b.with_name('composition.rs');text=path.read_text()
    anchor='    fn invoke(&mut self, request: &[u8], output: &mut [u8])'
    text=once(text,anchor,'''    open spec fn last_observed(&self)->Option<(Seq<u8>,Seq<u8>,Completion)> {
        if self.calls().len()==0 {None} else {Some(self.calls().last())}
    }
'''+anchor)
    text=ensure(text,anchor,'final(self).last_observed()==Some((request@,final(output)@,completion))')
    path.write_text(text)
    text=s.read_text()
    anchor='&& old(handler).allowed(accepted.skip(9),produced,c)'
    text=once(text,anchor,'&& final(handler).last_observed()==Some((accepted.skip(9),produced,c))\n                '+anchor)
    text=ensure(text,'pub fn serve<T:Transport',
        'old(endpoint).delivery_backed() ==> final(endpoint).delivery_backed(), old(endpoint).spent() ==> *final(endpoint)==*old(endpoint)')
    text=once(text,'(!self.released || self.pending.is_some()) &&','self.endpoint().delivery_backed() && (!self.released || self.pending.is_some()) &&')
    anchor='self.attempt_id()==prior.attempt_id() && self.endpoint().id()==prior.endpoint().id()'
    text=once(text,anchor,'(prior.endpoint().source_open().is_some() ==> self.endpoint().source_open()==prior.endpoint().source_open()) && '+anchor)
    anchor='&& row.live().attached(p))';text=once(text,anchor,'&& row.live().current(p.service(),p.pending()) '+anchor)
    text=once(text,'assert(j.attached(oldp));','assert(j.attached(oldp));assert(j.current(prior.endpoint(),prior.pending()));')
    anchor='assert(current.attached(now));';text=once(text,anchor,'assert(current.current(now.service(),now.pending()));'+anchor)
    anchor='requires j.valid::<X>(prior.applications()),j.owned(';text=once(text,anchor,'requires j.current(prior.endpoint(),prior.pending()),j.valid::<X>(prior.applications()),j.owned(')
    anchor='ensures live_step(j,prior,next,op).valid::<X>(next.applications())';text=once(text,anchor,'ensures live_step(j,prior,next,op).current(next.endpoint(),next.pending()),'+anchor[len('ensures '):])
    text+='\n'+ENDPOINT.read_text();s.write_text(text)
    module=s.parent/'private_ports/ideal_port_events.rs';text=module.read_text()
    anchor='    closed spec fn calls(&self)->Seq<(Seq<u8>,Seq<u8>,Completion)>{self.actual.calls()}'
    text=once(text,anchor,anchor+'''\n    closed spec fn last_observed(&self)->Option<(Seq<u8>,Seq<u8>,Completion)> {
        match self.last {None=>None,Some(w)=>Some((w.input(),w.output(),w.completion()))}
    }''')
    text=once(text,'limit:usize,history:Ghost<Seq<Kind>>}', 'limit:usize,history:Ghost<Seq<Kind>>,submission:Ghost<Option<(int,(Call,In,Out))>>}')
    text=once(text,'limit:mr,history:Ghost(history)}','limit:mr,history:Ghost(history),submission:Ghost(None)}')
    text=once(text,'self.history()==match self.phase(){','''(self.phase()==Phase::Submitted ==> self.body().len()<=61440 && (self.submit_mark() matches Some(t) &&
            t.1.1 matches In::Request(v,false) && v@==seq![1u8]+self.grant().request_id()+self.body())) && self.history()==match self.phase(){''')
    anchor='        self.state=Local::Submitted(copy);';text=once(text,anchor,'''        let ghost apps=ledger.base().view().machine().applications();
        self.submission=Ghost(Some((apps.len() as int-1,apps.last())));
'''+anchor+'''
        proof {
            assert(self.body() =~= body@);
            assert(apps.last().1 matches In::Request(v,false) && v@==seq![1u8]+self.grant().request_id()+body@);
            assert(self.submit_mark()==Some((apps.len() as int-1,apps.last())));
        }''')
    anchor='&&& final(self).history()==old(self).history().push(Kind::Submit)';text=once(text,anchor,'''&&& final(self).submit_mark()==Some((before.machine().applications().len() as int,call))
                '''+anchor)
    anchor='&&& final(self).submit_mark()==Some((before.machine().applications().len() as int,call))'
    text=once(text,anchor,anchor+'''
                &&& before.entries()[g.seat() as int].live().qsend.is_none() && call.2 is Ciphertext ==>
                    final(self).submitted_to(after.machine().applications(),after.entries()[g.seat() as int].live())''')
    text=ensure(text,'pub fn deliver<G:', '''{
            let g=old(self).grant();let store=old(l).base().view();let at=store.at(g.seat());let j=store.entries()[g.seat() as int].live();
            &&& out.is_some()==(old(self).phase()==Phase::Submitted && old(l).base().matches(g) && at.released())
            &&& confined_boundary::source_transport_handoff::primitive_laws::<X>() ==> {
                &&& out matches Some(Delivered::Unmatched(_)) ==> unmatched_origin::<X>(*old(self),store.machine().applications(),j)
                &&& old(self).phase()==Phase::Submitted && old(l).base().matches(g) && at.released()
                    && old(self).chronological(store.machine().applications(),j) && faithful_delivery::<X>(j) && identical_wires(j)
                    ==> (out matches Some(Delivered::Qualified(p)) && {
                        let w=old(l).witness(g).unwrap();let e=Event::Complete(g,old(self).body(),p.record@,w.source(),w.output(),w.completion(),at.limit());
                        &&& p.record@==j.rsend.unwrap().named && w.input()==old(self).body() && e.permitted()
                        &&& final(l).log()==old(l).log().push(e)
                    })
            }
        }''')
    anchor='        let delivered=self.port.deliver(&mut l.inner)?;'
    text=once(text,anchor,'''        proof {
            let store=hub.view();let j=store.entries()[g.seat() as int].live();
            if hub.matches(*g) && confined_boundary::source_transport_handoff::primitive_laws::<X>()
                && self.chronological(store.machine().applications(),j) && faithful_delivery::<X>(j) {
                if identical_wires(j) {self.exact_source_qualifies(l);}
                else {store.live_origin_at(g.seat(),true);store.live_origin_at(g.seat(),false);}
            }
        }
'''+anchor)
    module.write_text(text+'\n'+ARTICLE.read_text())
    return b,s


def negatives(work,s,base):
    module=s.parent/'private_ports/ideal_port_events.rs'
    tests=[
        ('save the next port as the submitted request','submit','self.submission=Ghost(Some((apps.len() as int-1,apps.last())));','self.submission=Ghost(Some((apps.len() as int,apps.last())));'),
        ('swap the checked handler input and output','invoke','Some((w.input(),w.output(),w.completion()))','Some((w.output(),w.input(),w.completion()))'),
        ('ignore the service send comparison','exact_source_qualifies','&& faithful_live_send::<X>(j.rkey,j.rsend.unwrap())',''),
        ('exclude send comparison failure from unmatched returns','deliver','!a.chronological(log,j) || !faithful_delivery::<X>(j)','!a.chronological(log,j)'),
        ('promote an unmatched private record','deliver','if !selected{self.state','if false{self.state'),
    ]
    original=module.read_text()
    for name,method,old,new in tests:
        module.write_text(once(original,old,new))
        try:
            rc,log=capture([*base,'--verify-only-module','private_ports::ideal_port_events','--verify-function','*'+method,s],work,ok=False)
        finally:
            module.write_text(original)
        if (not rc or not re.search(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)$',log,re.M)
            or '0 verified, 1 errors (partial verification with `--verify-*`)' not in log
            or re.search(r'timed out|resource limit|error\[E',log,re.I)):
            raise ValueError('unexpected verification result for '+name+'\n'+log)
    return [name for name,_,_,_ in tests]


def report(b,s,counts,runtime,controls,verus):
    paths=[Path(__file__).resolve(),ARTICLE,ENDPOINT,PREVIOUS,Path(live.__file__),HERE/'ideal_port_events_delivery.rs',
           HERE/'ideal_port_events.rs',HERE/'response_authority_prefix.rs',HERE/'ideal_port_events_vectors.rs',HERE/'ideal_port_events_model.rs',
           ROOT/'tee/boundary/src/composition.rs',*sorted((ROOT/'tee/producer/src').rglob('*.rs'))]
    return {'verified':counts,'semantic_controls':controls,'erased_private_ports':runtime,
            'input_sha256':{str(p.relative_to(ROOT)):sha(p) for p in paths},
            'staged_boundary':{str(p.relative_to(b.parent)):sha(p) for p in sorted(b.parent.rglob('*.rs'))},
            'staged_scheduler':{str(p.relative_to(s.parent)):sha(p) for p in sorted(s.parent.rglob('*.rs'))},
            'tools_sha256':{n:sha(verus.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')}}


def check(work,verus):
    b,s=stage(work)
    for n,digest in json.loads(PREVIOUS.read_bytes())['tools_sha256'].items():check_hash(verus.parent/n,digest)
    counts=live.events.model_export(work,verus)
    counts['production_boundary']=strict([verus,'--crate-type','lib','--crate-name','confined_boundary','--no-cheating','--compile',
        '--export',work/'boundary.vir','--out-dir',work,'--num-threads','4','--triggers-mode','silent',b],work)
    base=live.events.flags(work,verus)
    counts['delivery_scheduler']=strict([*base,'--no-cheating','--compile','--export',work/'events.vir',s],work)
    counts['producer_and_specialization']=live.events.producer_stage(work,verus)
    return report(b,s,counts,live.events.erased(work,verus,b,s),negatives(work,s,base),verus)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory() as directory:result=check(Path(directory),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
