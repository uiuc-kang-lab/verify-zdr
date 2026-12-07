//! A public poll return can justify the empty response size at an addressed handoff.
//! The observer supplies its existing registered watch before this operation starts.
use committed_application as committed;
use confined_boundary::client::Primitives;
#[cfg(verus_keep_ghost)]
use confined_boundary::{effects, offer, Completion};
use issued_outputs::RawPort;
use owned_application::{self as real, causal_sizing::decide, selected_producer::Selected};
use run_custody::ApplicationRoute;
#[cfg(verus_keep_ghost)]
use wire_origin::{Log, Payload};
use vstd::prelude::*;

verus! {

pub open spec fn zero_header(n:usize)->Seq<u8> {
    offer::word_bytes(26).take(n as int)
}

/// An admitted response-game call, including one which did not publish a ciphertext.
pub open spec fn sent_empty(before:Log,after:Log,context:usize)->bool {
    &&& after==before.push(after.last())
    &&& after.last().0.context==context && after.last().0.channel==after.last().1.port()
    &&& after.last().0.session==0
    &&& after.last().1 matches Payload::Response(v,false) && v.len()==10
}

proof fn appended<T>(a:Seq<T>,b:Seq<T>)
    requires a!=b,a.is_prefix_of(b),b.len()<=a.len()+1,
    ensures b==a.push(b.last()),
{
    if a.len()==b.len() {assert(a =~= b);}
    assert(b =~= a.push(b.last())) by {
        assert forall|i:int| 0<=i<b.len() implies b[i]==#[trigger] a.push(b.last())[i] by {
            if i<a.len() {assert(a[i]==b.take(a.len() as int)[i]);}
        }
    }
}

/// A watch from another numeric socket or without a delivered qualifying return declines.
/// For a positive signal the registered order and prefix identify this application's handoff.
pub fn committed_sample<'p,'b,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,journal:&mut committed::response_cut_observer::Journal<K>,
    watch:&committed::handoff_poll::Watch<'b>,s:usize,enabled:bool,n:usize,poll:Option<usize>,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<committed::response_cut_observer::Cut<K>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(s).is_some(),0<n<=4,
        watch.valid(),
        committed::handoff_poll::vote(watch.history(),s).is_some() ==> (
            watch.registered().0==old(app).seats()[s as int].account()->Active_0.order()
            && watch.registered().1.is_prefix_of(old(app).log())),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=out.3@;let chosen=committed::handoff_poll::vote(watch.history(),s);
        &&& c.valid::<C>() && c.socket==s && c.count==Some(n) && c.poll==poll
        &&& c.registered(committed::response_cut_observer::registration(old(app).seats(),poll))
        &&& c.bytes==out.1@ && c.reply.is_some()==out.2 && final(journal).rows()==old(journal).rows().push(c)
        &&& out.0.is_some()==(enabled && chosen==Some(0u32))
        &&& out.0.is_some() ==> c.work.unwrap().order().prediction().response_body==0
        &&& out.0.is_none() ==> final(app).log()==old(app).log() && c.work.unwrap().prepared()==old(app).pending(s)
        &&& c.initial_header()==(out.0==Some(committed::Outcome::Published))
        &&& out.1@==if c.initial_header(){zero_header(n)}else{Seq::empty()}
        &&& final(app).log()!=old(app).log() ==> ({
            let stamp=watch.history().1.unwrap();
            &&& stamp.valid() && stamp.route==watch.key() && stamp.route.context==watch.registered().0.ep().context
            &&& committed::handoff_poll::exposed(watch.disclosure(),stamp.result)
            &&& sent_empty(old(app).log(),final(app).log(),stamp.route.context)
        })
    }),
{
    let choice=decide(watch,s);
    let result=app.submit_prepared_causal(enabled,&choice);
    let ghost work=app.seats()[s as int].account()->Active_0;
    proof {
        assert(app.seats()[s as int].valid::<C>(app.log()));
        assert(old(app).seats()[s as int].valid::<C>(old(app).log()));
        if let Some(t)=poll {
            if t!=s && t<old(app).seats().len() {assert(app.seats()[t as int]==old(app).seats()[t as int]);}
        }
        assert(committed::response_cut_observer::registration(app.seats(),poll)
            ==committed::response_cut_observer::registration(old(app).seats(),poll));
        if app.log()!=old(app).log() {
            appended(old(app).log(),app.log());
            assert(work.order().response_packet().len()==10);
        }
    }
    let (bytes,delivered,Ghost(c))=committed::response_cut_observer::sample_into(app,journal,s,Some(n),poll);
    proof {
        assert(c.work==Some(work));
        if result==Some(committed::Outcome::Published) {
            assert(c.initial_header());c.header_bytes::<C>();
            let reply=work.response().unwrap();
            assert(reply.valid(work.order(),work.grant().unwrap()));
            assert(reply.ciphertext().len()==26);
            assert(work.response_write().unwrap().wire()==effects::frame(reply.ciphertext()));
            assert((offer::word_bytes(26)+reply.ciphertext()).take(n as int) =~= zero_header(n));
        } else {assert(c.writer.is_none() && c.bytes.len()==0);}
    }
    (result,bytes,delivered,Ghost(c))
}

/// The private callback history is compared only in the proof. An undisclosed
/// return leaves the real application's ordinary enabled submission available.
pub fn real_sample<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,
    watch:&real::handoff_poll::Watch<'b>,s:usize,enabled:bool,n:usize,poll:Option<usize>,
)->(out:(Option<real::Outcome>,Vec<u8>,bool,Ghost<real::response_cut_observer::Cut<Selected<'a,X,F>>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(s).is_some(),0<n<=4,
        watch.valid(),real::handoff_poll::vote(watch.history(),s).is_some() ==>
            real::handoff_poll::same_calls(watch,old(app).seats()[s as int].account()->Active_0.order(),
                &old(app).pending(s).unwrap(),old(app).log()),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=out.3@;let chosen=real::handoff_poll::vote(watch.history(),s);
        &&& c.valid::<C>() && c.socket==s && c.count==Some(n) && c.poll==poll
        &&& c.registered(real::response_cut_observer::registration(old(app).seats(),poll))
        &&& c.bytes==out.1@ && c.reply.is_some()==out.2 && final(journal).rows()==old(journal).rows().push(c)
        &&& out.0.is_some()==enabled && c.initial_header()==(out.0==Some(real::Outcome::Published))
        &&& !c.initial_header() ==> out.1.len()==0
        &&& (final(deadlines).first()!=old(deadlines).first())==(old(deadlines).first().is_none()
            && chosen.is_none() && old(app).log().len()<final(app).log().len())
        &&& chosen.is_some() ==> ({
            let stamp=watch.history().1.unwrap();
            &&& stamp.valid() && stamp.route==watch.key() && stamp.route.context==watch.registered().0.ep().context
            &&& real::handoff_poll::exposed(watch.disclosure(),stamp.result)
            &&& old(app).pending(s).unwrap().completion()==Completion::Cancelled
            &&& final(app).log()!=old(app).log() ==> sent_empty(old(app).log(),final(app).log(),stamp.route.context)
            &&& c.initial_header() ==> out.1@==zero_header(n)
        })
    }),
{
    let choice=decide(watch,s);
    proof {
        if choice.body().is_some() {real::handoff_poll::at_handoff(app,s,watch);}
    }
    let result=app.observed_prepared(enabled,&choice,deadlines);
    let ghost work=app.seats()[s as int].account()->Active_0;
    proof {
        assert(app.seats()[s as int].valid::<C>(app.log()));
        assert(old(app).seats()[s as int].valid::<C>(old(app).log()));
        if let Some(t)=poll {
            if t!=s && t<old(app).seats().len() {assert(app.seats()[t as int]==old(app).seats()[t as int]);}
        }
        assert(real::response_cut_observer::registration(app.seats(),poll)
            ==real::response_cut_observer::registration(old(app).seats(),poll));
        if app.log()!=old(app).log() {appended(old(app).log(),app.log());}
    }
    let (bytes,delivered,Ghost(c))=real::response_cut_observer::sample_into(app,journal,s,Some(n),poll);
    proof {
        assert(c.work==Some(work));
        if result==Some(real::Outcome::Published) {
            assert(c.initial_header());
            if choice.body().is_some() {
                c.header_bytes::<C>();let reply=work.response().unwrap();
                assert(reply.produced()==old(app).pending(s).unwrap());
                assert(reply.ciphertext().len()==26);
                assert(work.response_write().unwrap().wire()==effects::frame(reply.ciphertext()));
                assert((offer::word_bytes(26)+reply.ciphertext()).take(n as int) =~= zero_header(n));
            }
        } else {assert(c.writer.is_none() && c.bytes.len()==0);}
    }
    (result,bytes,delivered,Ghost(c))
}

}
