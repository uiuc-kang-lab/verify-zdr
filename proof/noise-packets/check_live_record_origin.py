#!/usr/bin/env python3
"""Attach record provenance in ghost state to the live enrolled conversation."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile
import check_ideal_port_events as events
from check_application_scheduler import check_hash
from check_executable_observer import capture,sha,strict

HERE,ROOT=events.HERE,events.ROOT
PREVIOUS=HERE/'ideal_port_events_evidence.json'
ARTICLE=HERE/'live_record_origin.rs'
once=events.once


def ensure(text,method,clause,offset=0):
    at=text.index('ensures ',text.index(method,offset))+8
    return text[:at]+clause+',\n        '+text[at:]


def stage(work):
    check_hash(PREVIOUS,'583bd87690c63347f0b735146a5da324b87bcaea6d1a109c11ed01458d289250')
    old=json.loads(PREVIOUS.read_bytes())
    for n,digest in old['inputs_sha256'].items():check_hash(ROOT/n,digest)
    b,s=events.stage(work)
    for n,digest in old['staged_boundary'].items():check_hash(b.parent/n,digest)
    for n,digest in old['staged_scheduler'].items():check_hash(s.parent/n,digest)
    # Retain the unmodified incoming-key relation across concrete decryption and its wrapper.
    stable='forall|c:Seq<u8>| #[trigger] final(self).incoming(c)==old(self).incoming(c)'
    for name,methods in [('composition.rs',['fn open(&mut self']),('freshness.rs',['fn decrypt(&mut self','pub fn open_once(&mut self'])]:
        path=b.with_name(name);text=path.read_text()
        for m in methods:text=ensure(text,m,stable)
        path.write_text(text)
    prod=b.with_name('source_transport_handoff.rs')
    with prod.open('a') as dst:
        dst.write('''\nverus! { impl<P:Primitives> Pair<P> {
    pub proof fn origin_sizes(&self) requires self.valid(), ensures self.client().send_key().len()==32,self.server().send_key().len()==32, {}
} }\n''')
    text=s.read_text()
    text=ensure(text,'fn prepare_service<','forall|v:Seq<u8>| #[trigger] final(transport).incoming(v)==old(transport).incoming(v)')
    text=once(text,'handler: A, spent: bool }','handler: A, spent: bool, live_open:Ghost<Option<ServiceOpening>> }')
    text=once(text,'handler, spent:false }','handler, spent:false, live_open:Ghost(None) }')
    text=ensure(text,'pub fn new(context: usize, transport:T', 'e.source_open().is_none()')
    text=once(text,'let ghost record=response@.take(length as int);', '''let ghost record=response@.take(length as int);
        endpoint.live_open=Ghost(Some(ServiceOpening{wire:ciphertext@,record:request@,selected:record}));''')
    # The service's spent flag already prevents any second opening on this endpoint.
    # The old endpoint can have a nonempty observation if supplied from an arbitrary proof state.
    open_shape='real_service_change(*old(endpoint),*final(endpoint),old(self).applications(),final(self).applications(),old(self).prefix(old(endpoint).id()).skip(4),max_request,max_response,mode)'
    text=ensure(text,'pub fn serve<T:Transport',open_shape+',forall|v:Seq<u8>| #[trigger] final(endpoint).crypto().incoming(v)==old(endpoint).crypto().incoming(v)')
    marker='    pub fn finish(&mut self)'
    changed='''final(self).pending()!=old(self).pending() ==> {
        let a=old(self).applications();let b=final(self).applications();let e=b.last();let wire=old(self).prefix(Side::Client).skip(4);
        &&& b==a.push(e) && e.0.session==old(self).attempt_id() && e.0.channel==Input::InitiatorReceive
        &&& e.1 matches In::ReceiveResponse(v) && v@==wire
        &&& e.2 is Receipt
    }'''
    text=ensure(text,marker,changed,text.index('pub struct ProtectedConversation<'))
    anchor='&& (next.pending()!=prior.pending() ==> (prior.pending().is_none()'
    text=once(text,anchor,'&& ('+changed.replace('final(self)','next').replace('old(self)','prior')+')\n            '+anchor)
    text=once(text,'Self::service_release(old(self),final(self),mode),','''Self::service_release(old(self),final(self),mode),
            real_service_change(old(self).endpoint(),final(self).endpoint(),old(self).applications(),final(self).applications(),old(self).prefix(Side::Server).skip(4),old(self).request_limit(),old(self).limit(),mode),''')
    text=once(text,'&& next.pending()==prior.pending() && ProtectedConversation::service_release(&prior,&next,mode),', '''&& next.pending()==prior.pending() && ProtectedConversation::service_release(&prior,&next,mode)
            && real_service_change(prior.endpoint(),next.endpoint(),prior.applications(),next.applications(),prior.prefix(Side::Server).skip(4),prior.request_limit(),prior.limit(),mode),''')
    anchor='self.receiver().session()==prior.receiver().session()'
    text=once(text,anchor,'''(forall|v:Seq<u8>| #[trigger] self.receiver().incoming(v)==prior.receiver().incoming(v))
            && (forall|v:Seq<u8>| #[trigger] self.endpoint().crypto().incoming(v)==prior.endpoint().crypto().incoming(v))
            && '''+anchor)
    text=once(text,'    let (client,service)=pair.into_channels();','    proof {pair.origin_sizes();}\n    let (client,service)=pair.into_channels();')
    anchor='&&& c.send_key()==server.receive_key() && server.send_key()==c.receive_key()'
    text=once(text,anchor,anchor+'\n                &&& c.send_key().len()==32 && server.send_key().len()==32')
    text=once(text,'context:usize, private:Option<Parked<X,A>> }','context:usize, private:Option<Parked<X,A>>, live:Ghost<LiveOrigins> }')
    text=text.replace('let mut entry=Entry{attempt:0,context:0,private:None};','let mut entry=Entry{attempt:0,context:0,private:None,live:Ghost(arbitrary())};')
    fits='row.row() matches Some(p) ==> p.attempt()==row.addr().0 && p.context()==row.addr().1 && p.joined(s).valid()'
    text=once(text,fits,'''row.live().valid::<X>(s.applications()) && row.live().owned(row.addr().0,row.addr().1) && (row.row() matches Some(p) ==> p.attempt()==row.addr().0 && p.context()==row.addr().1 && p.joined(s).valid() && row.live().attached(p))''')
    text=once(text,'self.rows.push(Entry{attempt:a,context:c,private:Some(row)});','''let ghost j=LiveOrigins::fresh(row.receiver().send_key(),row.service().crypto().send_key());
                proof {
                    assert forall|v:Seq<u8>| #[trigger] row.receiver().incoming(v)==X::open_model(j.rkey,0,Seq::empty(),v) by {row.receiver().packet_operations(v,Seq::empty());}
                    assert forall|v:Seq<u8>| #[trigger] row.service().crypto().incoming(v)==X::open_model(j.qkey,0,Seq::empty(),v) by {row.service().crypto().packet_operations(v,Seq::empty());}
                }
                self.rows.push(Entry{attempt:a,context:c,private:Some(row),live:Ghost(j)});''')
    text=once(text,'&&& e.addr()==(a,c) && e.row().is_some() && p.id()==id@', '''&&& e.live()==LiveOrigins::fresh(p.receiver().send_key(),p.service().crypto().send_key())
                    &&& e.addr()==(a,c) && e.row().is_some() && p.id()==id@''')
    text=once(text,'        if let Some(p)=row.row() {','''        live_log_extension::<X>(row.live(),before.applications(),after.applications());
        if let Some(p)=row.row() {''')
    text=once(text,'        assert(routed_private(prior,conv,op,result));','''        assert(routed_private(prior,conv,op,result));
        let ghost oldp=oldrow.row().unwrap();let ghost j=oldrow.live();
        proof {
            assert(oldrow==old(self).entries()[k as int]);assert(j.attached(oldp));
            assert(prior.receiver()==oldp.receiver() && prior.endpoint()==oldp.service());
            assert forall|v:Seq<u8>| #[trigger] prior.receiver().incoming(v)==X::open_model(j.rkey,0,Seq::empty(),v) by {assert(oldp.receiver().incoming(v)==X::open_model(j.rkey,0,Seq::empty(),v));}
            assert forall|v:Seq<u8>| #[trigger] prior.endpoint().crypto().incoming(v)==X::open_model(j.qkey,0,Seq::empty(),v) by {assert(oldp.service().crypto().incoming(v)==X::open_model(j.qkey,0,Seq::empty(),v));}
            live_advance(j,prior,conv,op,result);
        }
        let ghost completed=conv;
        entry.live=Ghost(live_step(j,prior,conv,op));''')
    text=once(text,'        assert(Self::fits(new_entry,s));','''        let ghost now=new_entry.row().unwrap();let ghost current=new_entry.live();
        assert(now.receiver()==completed.receiver() && now.service()==completed.endpoint());
        assert(current.qkey==j.qkey && current.rkey==j.rkey);
        assert forall|v:Seq<u8>| #[trigger] now.receiver().incoming(v)==X::open_model(current.rkey,0,Seq::empty(),v) by {
            assert(completed.receiver().incoming(v)==prior.receiver().incoming(v));assert(oldp.receiver().incoming(v)==X::open_model(j.rkey,0,Seq::empty(),v));}
        assert forall|v:Seq<u8>| #[trigger] now.service().crypto().incoming(v)==X::open_model(current.qkey,0,Seq::empty(),v) by {
            assert(completed.endpoint().crypto().incoming(v)==prior.endpoint().crypto().incoming(v));assert(oldp.service().crypto().incoming(v)==X::open_model(j.qkey,0,Seq::empty(),v));}
        assert(current.attached(now));assert(Self::fits(new_entry,s));''')
    text=once(text,'&&& routed_private(old(self).at(k),final(self).at(k),op,result)', '''&&& e.live()==live_step(old(self).entries()[k as int].live(),old(self).at(k),final(self).at(k),op)
                &&& e.live().extends(old(self).entries()[k as int].live())
                &&& origin_operands(old(self).entries()[k as int].live(),e.live(),old(self).at(k),final(self).at(k),op)
                &&& routed_private(old(self).at(k),final(self).at(k),op,result)''')
    text=once(text,'&&& e.addr()==old(self).entries()[k as int].addr()\n            } else {out.is_none()', '''&&& e.live()==old(self).entries()[k as int].live()
                &&& e.addr()==old(self).entries()[k as int].addr()
            } else {out.is_none()''')
    # Export the same checked row history at the restricted wire, private ports and ledger.
    text=once(text,'&&& routed_private(old(self).view().at(k),final(self).view().at(k),SharedOp::Finish',
              '&&& journal_step(old(self).view(),final(self).view(),k,SharedOp::Finish)\n                &&& routed_private(old(self).view().at(k),final(self).view().at(k),SharedOp::Finish')
    text=once(text,'&&& routed_private(old(self).view().at(k),final(self).view().at(k),SharedOp::Wire',
              '&&& final(self).view().entries()[k as int].live()==old(self).view().entries()[k as int].live()\n                &&& routed_private(old(self).view().at(k),final(self).view().at(k),SharedOp::Wire')
    m=s.with_name('private_ports.rs');caps=m.read_text()
    label='&&& final(hub).view().at(k).endpoint().producer()==handler'
    caps=once(caps,label,label+'\n                    &&& e.live()==LiveOrigins::fresh(final(hub).view().at(k).receiver().send_key(),final(hub).view().at(k).endpoint().crypto().send_key())')
    for op in ('Request(body)','Serve(mode)'):
        anchor='&&& routed_private(before.at(k),after.at(k),SharedOp::'+op
        caps=once(caps,anchor,'&&& journal_step(before,after,k,SharedOp::'+op+')\n                '+anchor)
    label='&&& out==prior.pending() && (out matches Some(p)'
    caps=once(caps,label,'&&& final(hub).view().entries()[k as int].live()==old(hub).view().entries()[k as int].live()\n                '+label)
    m.write_text(caps)
    m=s.parent/'private_ports/ideal_port_events.rs';ledger=m.read_text()
    label='&&& v.client.limit()==mr && p.request_limit()==mr'
    ledger=once(ledger,label,'&&& final(self).base().view().entries()[g.seat() as int].live()==LiveOrigins::fresh(p.receiver().send_key(),p.endpoint().crypto().send_key())\n                '+label)
    label='framed(old(self).base().view(),final(self).base().view(),s.binding())'
    ledger=once(ledger,label,label+' && journal_step(old(self).base().view(),final(self).base().view(),s.binding().seat(),SharedOp::Serve(mode))')
    label='&&& final(ledger).log()==old(ledger).log().push(Event::Submit(g,body@))'
    ledger=once(ledger,label,'&&& journal_step(before,after,g.seat(),SharedOp::Request(body))\n                '+label)
    label='&&& framed(before,after,g) && after.machine()==before.machine()'
    ledger=once(ledger,label,label+'\n                    &&& after.entries()[g.seat() as int].live()==before.entries()[g.seat() as int].live()')
    m.write_text(ledger)
    s.write_text(text+'\n'+ARTICLE.read_text())
    return b,s


def negatives(work,s,base):
    changes={
        'forget the live transition on the admitted row':('SharedConversations::apply','entry.live=Ghost(live_step(j,prior,conv,op));','entry.live=Ghost(j);'),
        'attribute the responder direction to the client key':('SharedConversations::admit','LiveOrigins::fresh(row.receiver().send_key(),row.service().crypto().send_key())','LiveOrigins::fresh(row.receiver().send_key(),row.receiver().send_key())'),
        'classify an arbitrary emitted ciphertext as faithful':('live_origin_at','s.submitted==s.named && s.wire==X::seal_model(key,0,Seq::empty(),s.named)','s.submitted==s.named'),
        'deny the distinct accepted ciphertext case':('live_origin_at','o.wire!=s.wire && X::open_model(key,0,Seq::empty(),o.wire)==Some(o.record)','o.wire==s.wire && X::open_model(key,0,Seq::empty(),o.wire)==Some(o.record)'),
        'save the incoming request as the authorized service answer':('ServiceOwner::serve','ServiceOpening{wire:ciphertext@,record:request@,selected:record}','ServiceOpening{wire:ciphertext@,record:request@,selected:request@}'),
    }
    original=s.read_text()
    for name,(function,old,new) in changes.items():
        s.write_text(once(original,old,new))
        try:
            code,log=capture([*base,'--verify-root','--verify-function',function,s],work,ok=False)
        finally:
            s.write_text(original)
        if (not code or not re.search(r'^error: (?:postcondition not satisfied|assertion failed|precondition not satisfied)$',log,re.M)
            or '0 verified, 1 errors (partial verification with `--verify-*`)' not in log or re.search(r'timed out|resource limit|error\[E',log,re.I)):
            raise ValueError('unexpected semantic control result: '+name+'\n'+log)
    return list(changes)


def check(work,verus):
    b,s=stage(work)
    tools=json.loads(PREVIOUS.read_bytes())['tools_sha256']
    for name,digest in tools.items():check_hash(verus.parent/name,digest)
    counts={}
    counts['production_boundary']=strict([verus,'--crate-type','lib','--crate-name','confined_boundary','--no-cheating',
        '--compile','--export',work/'boundary.vir','--out-dir',work,'--num-threads','4','--triggers-mode','silent',b],work)
    base=events.flags(work,verus)
    counts['live_private_scheduler']=strict([*base,'--no-cheating',s],work)
    rejected=negatives(work,s,base)
    runtime=events.erased(work,verus,b,s)
    sources=[Path(__file__).resolve(),ARTICLE,PREVIOUS,Path(events.__file__),HERE/'ideal_port_events_vectors.rs',
             HERE/'shared_conversations_ops.rs',HERE/'resident_admission_vectors.rs',HERE/'shared_conversations_vectors.rs',
             HERE/'protected_conversation.rs',HERE/'response_authority_prefix.rs',ROOT/'tee/boundary/src/noise_nk.rs']
    return {'verified':counts,'semantic_controls':rejected,'erased_interleaved_private_ports':runtime,'tools_sha256':tools,
            'input_sha256':{str(p.relative_to(ROOT)):sha(p) for p in sources},
            'staged_boundary':{str(p.relative_to(b.parent)):sha(p) for p in sorted(b.parent.rglob('*.rs'))},
            'staged_scheduler':{str(p.relative_to(s.parent)):sha(p) for p in sorted(s.parent.rglob('*.rs'))}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory() as directory:result=check(Path(directory),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
