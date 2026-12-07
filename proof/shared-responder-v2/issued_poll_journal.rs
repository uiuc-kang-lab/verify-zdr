// Stamped returns of two separately activated response endpoints.
// Included beside the concrete response constructors to retain their private provenance.

verus! {

pub struct SourcePoll<H:real::Checkpoint> {
    returned:RealReturn<H>,
    past:Ghost<real::handoff_poll::Past>,
}
impl<H:real::Checkpoint> SourcePoll<H> {
    pub closed spec fn call(&self)->RealReturn<H>{self.returned}
    pub closed spec fn past(&self)->real::handoff_poll::Past{self.past@}
    pub open spec fn disclosed(&self)->bool {
        real::handoff_poll::vote(self.past(),self.call().socket()).is_some()
    }
    pub open spec fn valid<C:client::Primitives>(&self)->bool {
        let a=self.call();let c=a.journal().rows().last();
        &&& a.valid::<C>()
        &&& self.disclosed() ==> self.past().1.unwrap().valid()
        &&& self.disclosed() && a.published() ==> a.data()==crate::disclosed_poll::zero_header(c.count.unwrap())
    }
    pub fn as_return(&self)->(out:&RealReturn<H>) ensures *out==self.call() {&self.returned}
}

pub struct CommittedPoll<K:ideal::Checkpoint> {
    returned:CommittedReturn<K>,
    past:Ghost<ideal::handoff_poll::Past>,
}
impl<K:ideal::Checkpoint> CommittedPoll<K> {
    pub closed spec fn call(&self)->CommittedReturn<K>{self.returned}
    pub closed spec fn past(&self)->ideal::handoff_poll::Past{self.past@}
    pub open spec fn valid<C:client::Primitives>(&self)->bool {
        let b=self.call();let rec=b.record();let d=rec.decision();
        &&& b.valid::<C>()
        &&& d.body()==ideal::handoff_poll::vote(self.past(),d.socket())
        &&& d.body().is_some() ==> self.past().1.unwrap().valid() && self.past().1.unwrap().route.context==rec.order().ep().context
    }
    pub fn as_return(&self)->(out:&CommittedReturn<K>) ensures *out==self.call() {&self.returned}
}

pub fn source_poll<'p,'a,'b,C:client::Primitives,G:RawPort,R:ApplicationRoute,X:client::Primitives,F:FnMut()->bool,
    P:real::PrivatePort<real::selected_producer::Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,real::selected_producer::Selected<'a,X,F>,P>,
    deadlines:&mut real::Deadlines,watch:&real::handoff_poll::Watch<'b>,socket:usize,enabled:bool,
    count:usize,poll:Option<usize>,signal:&[u8],cap:u32,
)->(out:SourcePoll<real::selected_producer::Selected<'a,X,F>>)
    requires old(app).valid(),old(app).pending(socket).is_some(),0<count<=4,watch.valid(),
        cap==old(app).seats()[socket as int].account()->Active_0.order().ep().response,
        real::handoff_poll::vote(watch.history(),socket).is_some() ==>
            real::handoff_poll::same_calls(watch,old(app).seats()[socket as int].account()->Active_0.order(),
                &old(app).pending(socket).unwrap(),old(app).log()),
    ensures final(app).valid(),out.valid::<C>(),out.past()==watch.history(),({
        let a=out.call();let c=a.journal().rows().last();
        &&& a.socket()==socket && a.cap()==cap && c.count==Some(count) && a.row().signal==signal@
        &&& a.receiver()==real_registration(old(app).seats(),poll)
        &&& out.disclosed()==real::handoff_poll::vote(watch.history(),socket).is_some()
        &&& out.disclosed() ==> ({
            let stamp=watch.history().1.unwrap();
            &&& stamp.valid() && stamp.route==watch.key() && real::handoff_poll::exposed(watch.disclosure(),stamp.result)
            &&& old(app).pending(socket).unwrap().completion()==confined_boundary::Completion::Cancelled
            &&& old(app).log()!=final(app).log() ==> crate::disclosed_poll::sent_empty(old(app).log(),final(app).log(),stamp.route.context)
        })
    }),
{
    let ghost owner=real_registration(app.seats(),poll);
    let ghost prior=watch.history();
    let mut journal=RJ::new();
    let (result,bytes,delivered,Ghost(c))=crate::disclosed_poll::real_sample(
        app,&mut journal,deadlines,watch,socket,enabled,count,poll);
    let ghost row=capture(signal@,socket,count,bytes@,left_delivery(c));
    let published=matches!(result,Some(real::Outcome::Published));
    let returned=RealReturn{journal,bytes,delivered,row:Ghost(row),receiver:Ghost(owner),cap,socket,published};
    SourcePoll{returned,past:Ghost(prior)}
}

/// The genuine decision certificate is minted by the one submission and its
/// immediately following sample. No repeated response operation is needed.
pub fn committed_poll<'p,'b,C:client::Primitives,G:RawPort,R:ApplicationRoute,K:ideal::Checkpoint,P:ideal::PrivatePort<K>>(
    app:&mut ideal::Sessions<'p,C,G,R,K,P>,watch:&ideal::handoff_poll::Watch<'b>,socket:usize,enabled:bool,
    count:usize,poll:Option<usize>,signal:&[u8],
)->(out:CommittedPoll<K>)
    requires old(app).valid(),old(app).pending(socket).is_some(),0<count<=4,watch.valid(),
        ideal::handoff_poll::vote(watch.history(),socket).is_some() ==> (
            watch.registered().0==old(app).seats()[socket as int].account()->Active_0.order()
            && watch.registered().1.is_prefix_of(old(app).log())),
    ensures final(app).valid(),out.valid::<C>(),out.past()==watch.history(),({
        let b=out.call();let rec=b.record();let c=rec.cut();let decision=rec.decision();
        &&& decision.socket()==socket && decision.body()==ideal::handoff_poll::vote(watch.history(),socket)
        &&& rec.result().is_some()==(enabled && decision.body()==Some(0u32))
        &&& rec.order()==old(app).seats()[socket as int].account()->Active_0.order()
        &&& rec.before()==Seq::<Right<K>>::empty() && c.count==Some(count) && c.poll==poll
        &&& rec.result().is_none() ==> c.work.unwrap().prepared()==old(app).pending(socket)
        &&& b.receiver()==committed_registration(old(app).seats(),poll) && b.row().signal==signal@
        &&& decision.body().is_some() ==> ({
            let stamp=watch.history().1.unwrap();
            &&& stamp.valid() && stamp.route==watch.key() && stamp.route.context==rec.order().ep().context
            &&& ideal::handoff_poll::exposed(watch.disclosure(),stamp.result)
        })
        &&& b.data()==(if c.initial_header(){crate::disclosed_poll::zero_header(count)}else{Seq::empty()})
    }),
{
    let ghost prior=watch.history();
    let choice=real::causal_sizing::decide(watch,socket);
    let ghost owner=committed_registration(app.seats(),poll);
    let mut journal=CJ::new();
    let (_,bytes,delivered,Ghost(rec))=call::committed_round(app,&mut journal,enabled,&choice,count,poll);
    let ghost c=rec.cut();
    proof {
        assert(journal.rows() =~= seq![c]);
        if c.initial_header() {
            assert(rec.result()==Some(ideal::Outcome::Published));
            assert(choice.body()==Some(0u32) && c.work.unwrap().order().prediction().response_body==0);
            c.header_bytes::<C>();
            let w=c.work.unwrap();let r=w.response().unwrap();
            assert(r.valid(w.order(),w.grant().unwrap()));
            assert(r.ciphertext().len()==26 && w.response_write().unwrap().wire()==confined_boundary::effects::frame(r.ciphertext()));
            assert((confined_boundary::offer::word_bytes(26)+r.ciphertext()).take(count as int)
                =~= crate::disclosed_poll::zero_header(count));
        }
    }
    let ghost row=capture(signal@,socket,count,bytes@,right_delivery(c));
    let returned=CommittedReturn{journal,bytes,delivered,row:Ghost(row),receiver:Ghost(owner),record:Ghost(rec)};
    CommittedPoll{returned,past:Ghost(prior)}
}

/// A jointly covered cancellation cannot be charged as a wrong public size.
/// A missing committed publication still incurs its own stopped category.
pub fn observe_poll<C:client::Primitives,H:real::Checkpoint,K:ideal::Checkpoint,P:PublicPort,G:PacketDevice>(
    source:&SourcePoll<H>,committed:&CommittedPoll<K>,Ghost(past):Ghost<History<Public<V<P>>>>,
    Ghost(notify):Ghost<Notify<Lift<P>>>,Ghost(registries):Ghost<(R<P>,R<P>)>,
    Ghost(games):Ghost<(mg::GS<G>,mg::GS<G>)>,Ghost(counts):Ghost<((nat,nat),(nat,nat))>,
)->(out:Ghost<Finding<H,K>>)
    requires source.valid::<C>(),committed.valid::<C>(),source.call().row().signal==committed.call().row().signal,
        forall|i:int|0<=i<past.len() ==> !(#[trigger] past[i].public is Response),
    ensures ({
        let a=source.call();let b=committed.call();let f=out@;let s=f.classified();let rec=b.record();let r=rec.cut();let l=a.journal().rows().last();
        let x=actual::<P,G>(notify,past,left_row::<V<P>,H>(a),registries.0,games.0,counts.0.0,counts.0.1);
        let y=actual::<P,G>(notify,past,right_row::<V<P>,K>(b),registries.1,games.1,counts.1.0,counts.1.1);
        let e=match f.attached(){Some(v)=>Some(game::evidence::<C,H,K>(v,game::Orientation::RealFirst)),None=>None};
        let tag=game::row_kind(past.push(x.1),past.push(y.1),lens(a.receiver()),e);
        &&& f.source()==a && f.committed()==b && s.trial.a==a.journal() && s.trial.b==b.journal()
        &&& f.attached().is_some()==(a.receiver().poll==b.receiver().poll && (!b.delivered() || a.receiver().registration==b.receiver().registration))
        &&& rec.decision().body()==ideal::handoff_poll::vote(committed.past(),rec.decision().socket())
        &&& source.disclosed() && a.published() && ideal::handoff_poll::vote(committed.past(),rec.decision().socket())==Some(0u32)
            && a.socket()==rec.decision().socket() && a.cap()==rec.cap() && l.count==r.count ==> ({
            &&& s.covered::<C>(0) && s.matches(0) && s.evidence[0].unwrap().record==rec
            &&& f.attached().is_some() && !r.initial_header() ==> tag==game::Category::MatchedEmpty
            &&& r.initial_header() ==> x.1.public==y.1.public
        })
    }),
{
    let a=source.as_return();let b=committed.as_return();
    let Ghost(f)=observe::<C,H,K,P,G>(a,b,Ghost(past),Ghost(notify),Ghost(registries),Ghost(games),Ghost(counts));
    proof {
        let s=f.classified();let rec=b.record();let r=rec.cut();let l=a.journal().rows().last();
        if source.disclosed() && a.published() && rec.decision().body()==Some(0u32)
            && a.socket()==rec.decision().socket() && a.cap()==rec.cap() && l.count==r.count {
            let d=rec.decision();let socket=a.socket();let cap=a.cap();
            assert(s.covered::<C>(0));
            assert(s.evidence[0].unwrap().record==rec);
            let attempt=s.evidence[0].unwrap().attempt;
            assert(attempt.writer.cursor()==0);
            let n=l.count.unwrap();
            assert(l.bytes==crate::disclosed_poll::zero_header(n));
            assert(handoff_calibration::response_word(0)==confined_boundary::offer::word_bytes(26));
            assert(s.matches(0));
            if r.initial_header() {
                assert(sizes::installed(r,d));
                sizes::compare::<C,H,K>(l,attempt,r,d,socket,cap);
                assert(r.bytes==l.bytes);
                mixed_return::<P,G>(notify,past,left_row::<V<P>,H>(*a),registries.0,games.0,counts.0.0,counts.0.1);
                mixed_return::<P,G>(notify,past,right_row::<V<P>,K>(*b),registries.1,games.1,counts.1.0,counts.1.1);
            } else if f.attached().is_some() {
                assert(r.bytes.len()==0 && l.bytes.len()>0);
                assert(s.lv().len()==1 && s.rv().len()==1);
                assert(s.lv()[0].0!=s.rv()[0].0);
                assert(s.cause::<C>()==Cause::MatchedEmpty);
            }
        }
    }
    Ghost(f)
}
}
