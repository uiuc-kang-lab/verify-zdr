//! Full response-size choices from the selected public tokenizer's singleton lengths.
use crate::singleton::Support;
use committed_application as committed;
use confined_boundary::{client, effects, offer, Completion};
#[cfg(verus_keep_ghost)]
use confined_boundary::composition::Handler;
#[cfg(verus_keep_ghost)]
use confined_inference::decoder;
use handoff_calibration::response_deadline_record as rounds;
use issued_outputs::RawPort;
use owned_application as real;
use real::causal_sizing::{PublicSizing,Decision,decide};
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

struct Length(u32);
impl PublicSizing for Length {
    type Past=u32;
    closed spec fn past(&self)->u32 {self.0}
    open spec fn rule()->spec_fn(u32,usize)->Option<u32> {|n,_|Some(n)}
    fn choose(&self,_socket:usize)->Option<u32> {Some(self.0)}
}

pub fn select(support:&Support,cap:u32,rank:usize,socket:usize)->(d:Decision)
    requires support.valid(),rank<support.eligible(cap),
    ensures d.socket()==socket,d.body()==Some(support.lengths()[rank as int]),d.body().unwrap()<=cap,
{
    proof {support.eligible_bounds(cap);support.rank_fits(cap,rank as int);}
    decide(&Length(support.select(rank)),socket)
}

pub proof fn source_length<X:client::Primitives,F:FnMut()->bool>(
    p:real::owned_records::Produced<Selected<'_,X,F>>,req:Seq<u8>,cap:u32,support:&Support,
)
    requires crate::budget::table_bound(),support.valid(),p.valid(req,cap),crate::application::within(req,1),
    ensures ({
        let n=p.bytes().skip(10).len() as u32;
        &&& p.bytes().len()==10+n && n<=cap && support.lengths().contains(n)
        &&& exists|i:int| 0<=i<support.eligible(cap) && i<support.lengths().len()
            && #[trigger] support.lengths()[i]==n
    }),
{
    let n=p.bytes().skip(10).len();
    if n>0 {
        let end=p.completion();
        assert(end is Complete);
        let h=p.before(); let q=req.skip(9);
        assert(h.measured(q,p.output(),end,p.decisions()));
        let (ids,limit,body)=crate::application::rendered(decoder::bf16_weights(h.bytes()),h.shape(),
            q,p.output().len(),p.decisions(),end->Complete_0 as nat);
        support.covers(ids,limit,body);
        assert(n==body.len());
    } else { assert(support.lengths()[0]==0); }
    support.contains_at_rank(n as u32,cap);
}

pub open spec fn header(n:u32)->Seq<u8> {offer::word_bytes((26+n) as u32)}

pub proof fn header_injective(a:u32,b:u32)
    requires a<=61440,b<=61440,
    ensures (header(a)==header(b))==(a==b),
{
    let x=(26+a) as u32; let y=(26+b) as u32;
    if header(a)==header(b) {
        assert(x==y) by(bit_vector) requires (x>>24) as u8==(y>>24) as u8,
            (x>>16) as u8==(y>>16) as u8,(x>>8) as u8==(y>>8) as u8,x as u8==y as u8;
    }
}

pub proof fn source_header<C:client::Primitives,X:client::Primitives,F:FnMut()->bool>(
    c:real::response_cut_observer::Cut<Selected<'_,X,F>>,support:&Support,
)
    requires crate::budget::table_bound(),support.valid(),c.valid::<C>(),c.initial_header(),c.count==Some(4usize),
        crate::application::within(c.work.unwrap().order().request(),1),
    ensures ({
        let cap=c.work.unwrap().order().ep().response;
        &&& exists|i:int| 0<=i<support.eligible(cap) && i<support.lengths().len()
            && c.bytes==header(#[trigger] support.lengths()[i])
        &&& forall|i:int,j:int| 0<=i<j<support.lengths().len()
            ==> !(header(#[trigger] support.lengths()[i])==c.bytes && header(#[trigger] support.lengths()[j])==c.bytes)
    }),
{
    c.header_bytes::<C>();
    let w=c.work.unwrap();let r=w.response().unwrap();let p=r.produced();let o=w.order();
    assert(r.valid(o,w.grant().unwrap()));
    source_length(p,o.request(),o.ep().response,support);
    let n=p.bytes().skip(10).len() as u32;
    assert(r.ciphertext().len()==26+n);
    assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
    assert((header(n)+r.ciphertext()).take(4) =~= header(n));
    assert(c.bytes==header(n));
    assert forall|i:int,j:int| 0<=i<j<support.lengths().len() implies
        !(header(#[trigger] support.lengths()[i])==c.bytes && header(#[trigger] support.lengths()[j])==c.bytes) by {
        header_injective(support.lengths()[i],support.lengths()[j]);
    }
}

/// The fixed-bit game seals its synthetic plaintext at the real submitted
/// length. Both reached seal origins and the common key are explicit premises.
pub proof fn rank_seal<N:confined_boundary::noise_nk::Primitives,C:client::Primitives,
    X:client::Primitives,F:FnMut()->bool,K:committed::Checkpoint>(
    left:real::Order,l:real::Published<Selected<'_,X,F>>,lg:wire_origin::Log,
    right:committed::Order,r:committed::Published<K>,rg:wire_origin::Log,key:Seq<u8>,
    support:&Support,rank:usize,
)
    requires crate::budget::table_bound(),support.valid(),l.valid(left,lg),r.valid(right,rg),
        crate::application::within(left.request(),1),left.ep().response==right.ep().response,
        left.socket()==right.socket(),rank<support.eligible(right.ep().response),
        right.prediction().response_body==support.lengths()[rank as int],
        l.ciphertext()==N::seal_model(key,0,Seq::empty(),committed::socket_prediction::dummy(
            committed::socket_prediction::Role::Response,l.cut().last().1->Response_0@.len())),
        r.ciphertext()==N::seal_model(key,0,Seq::empty(),r.cut().last().1->Response_0@),
    ensures ({
        let n=l.produced().bytes().skip(10).len();
        &&& support.lengths().contains(n as u32)
        &&& (effects::frame(l.ciphertext())==effects::frame(r.ciphertext()))==(support.lengths()[rank as int]==n)
        &&& support.lengths()[rank as int]==n ==> C::digest(l.ciphertext())==C::digest(r.ciphertext())
    }),
{
    source_length(l.produced(),left.request(),left.ep().response,support);
    support.eligible_bounds(right.ep().response);
    support.rank_fits(right.ep().response,rank as int);
    committed::socket_comparison::response_wire::<N,C,Selected<'_,X,F>,K>(left,l,lg,right,r,rg,key);
}

pub fn committed_sample<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>, journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,support:&Support,cap:u32,rank:usize,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
        support.valid(),rank<support.eligible(cap),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=final(journal).rows().last();
        &&& final(journal).rows()==old(journal).rows().push(c) && c.socket==socket && c.poll==poll && c.count==Some(4usize)
        &&& c.bytes==out.1@ && c.reply.is_some()==out.2
        &&& out.1@==(if out.0==Some(committed::Outcome::Published){header(support.lengths()[rank as int])}else{Seq::empty()})
    }),
{
    proof {support.eligible_bounds(cap);}
    let d=select(support,cap,rank,socket);
    let (result,bytes,delivered,Ghost(rec))=rounds::committed_round(app,journal,enabled,&d,4,poll);
    proof {
        let c=rec.cut();let n=support.lengths()[rank as int];
        if c.initial_header() {
            let w=c.work.unwrap();let r=w.response().unwrap();
            c.header_bytes::<C>(); assert(r.valid(w.order(),w.grant().unwrap()));
            assert(w.order().response_packet().len()==10+n && r.ciphertext().len()==26+n);
            assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
            assert((header(n)+r.ciphertext()).take(4) =~= header(n));
        } else { assert(c.bytes =~= Seq::<u8>::empty()); }
    }
    (result,bytes,delivered)
}

/// All 16-bit draws are counted, including the extra word for each of the
/// first remainder ranks. This arithmetic concerns the submitted header.
pub open spec fn hits(end:nat,n:usize,support:&Support,h:Seq<u8>)->nat
    recommends 1<=n<=support.lengths().len(), end<=65536,
    decreases end,
{
    if end==0 {0} else {
        let prev=(end-1) as nat;
        let rank=crate::coins::chosen(prev as u16,n);
        hits(prev,n,support,h) + if header(support.lengths()[rank as int])==h {1nat} else {0nat}
    }
}

proof fn score(s:&Support,n:usize,slot:usize,end:nat)
    requires s.valid(),0<n<=s.lengths().len(),slot<n,end<=65536,
    ensures hits(end,n,s,header(s.lengths()[slot as int]))==crate::coins::words(end,n,slot),
    decreases end,
{
    if end>0 {
        let prev=(end-1) as nat;
        score(s,n,slot,prev);
        let i=crate::coins::chosen(prev as u16,n) as int;
        assert(0<=i<n);
        header_injective(s.lengths()[i],s.lengths()[slot as int]);
        if i<slot { assert(s.lengths()[i]<s.lengths()[slot as int]); }
        if i>slot { assert(s.lengths()[slot as int]<s.lengths()[i]); }
    }
}

/// Compute the exact number of matching words for the private result already
/// held at the decision deadline. This theorem includes seats whose later
/// submission may be withheld or refused.
pub proof fn parked_count<X:client::Primitives,F:FnMut()->bool>(
    p:real::owned_records::Produced<Selected<'_,X,F>>,request:Seq<u8>,cap:u32,s:&Support,
)
    requires crate::budget::table_bound(),s.valid(),p.valid(request,cap),crate::application::within(request,1),
    ensures ({
        let n=s.eligible(cap); let b=p.bytes().skip(10).len() as u32;
        let k=hits(65536,n as usize,s,header(b));
        &&& 1<=n<=145
        &&& exists|i:int| 0<=i<n && #[trigger] s.lengths()[i]==b
            && k==65536nat/n + (if i<65536nat%n {1nat} else {0nat})
        &&& n<=93 ==> k>=704
    }),
{
    source_length(p,request,cap,s);
    s.eligible_bounds(cap);
    let n=s.eligible(cap) as usize; let b=p.bytes().skip(10).len() as u32;
    let i=choose|i:int| 0<=i<s.eligible(cap) && i<s.lengths().len() && #[trigger] s.lengths()[i]==b;
    score(s,n,i as usize,65536);
    crate::coins::exact(n,i as usize);
}

/// Pointwise count for each actual source read. A use as a marginal
/// probability requires a uniform word independent of that source outcome.
pub proof fn source_odds<C:client::Primitives,X:client::Primitives,F:FnMut()->bool>(
    c:real::response_cut_observer::Cut<Selected<'_,X,F>>,support:&Support,
)
    requires crate::budget::table_bound(),support.valid(),c.valid::<C>(),c.initial_header(),c.count==Some(4usize),
        crate::application::within(c.work.unwrap().order().request(),1),
    ensures ({
        let n=support.eligible(c.work.unwrap().order().ep().response);
        let k=hits(65536,n as usize,support,c.bytes);
        &&& 1<=n<=145
        &&& 65536nat/n<=k<=65536nat/n+1
        &&& n<=93 ==> k>=704
    }),
{
    source_header::<C,X,F>(c,support);
    let cap=c.work.unwrap().order().ep().response;
    support.eligible_bounds(cap);
    let n=support.eligible(cap) as usize;
    let i=choose|i:int| 0<=i<support.eligible(cap) && i<support.lengths().len()
        && c.bytes==header(#[trigger] support.lengths()[i]);
    score(support,n,i as usize,65536);
    crate::coins::exact(n,i as usize);
}

/// Submit the previously parked real record and sample the addressed writer.
pub fn real_sample<'p,'a,C:client::Primitives,G:RawPort,R:ApplicationRoute,X:client::Primitives,
    F:FnMut()->bool,P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,
    socket:usize,enabled:bool,poll:Option<usize>,deadlines:&mut real::Deadlines,support:&Support,cap:u32,word:u16,
)->(out:(Option<real::Outcome>,Vec<u8>,bool))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),support.valid(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=final(journal).rows().last();
        let p=old(app).pending(socket).unwrap();
        let published=out.0==Some(real::Outcome::Published);
        &&& final(journal).rows()==old(journal).rows().push(c)
        &&& c.socket==socket && c.count==Some(4usize) && c.poll==poll && c.bytes==out.1@ && c.reply.is_some()==out.2
        &&& c.initial_header()==published
        &&& published ==> c.work.unwrap().response().unwrap().produced()==p
        &&& published ==> ({
            let prior=old(app).seats()[socket as int].account()->Active_0.order();
            let seen=c.work.unwrap().order();
            &&& seen.request()==prior.request() && seen.ep()==prior.ep() && seen.cut()==prior.cut()
            &&& seen.socket()==prior.socket() && seen.ciphertext()==prior.ciphertext()
        })
        &&& out.1@==(if published {header(p.bytes().skip(10).len() as u32)}else{Seq::empty()})
        &&& old(deadlines).first()==final(deadlines).first()
    }),
{
    let n=support.count(cap);
    let rank=crate::coins::rank(word,n);
    let d=select(support,cap,rank,socket);
    let result=app.observed_prepared(enabled,&d,deadlines);
    let ghost w=app.seats()[socket as int].account()->Active_0;
    proof {assert(app.seats()[socket as int].valid::<C>(app.log()));assert(w.valid::<C>());}
    let (bytes,delivered,Ghost(c))=real::response_cut_observer::sample_into(app,journal,socket,Some(4),poll);
    proof {
        assert(c.work==Some(w));
        if result==Some(real::Outcome::Published) {
            assert(c.initial_header());
            c.header_bytes::<C>();
            let r=w.response().unwrap();let p=r.produced();
            assert(r.valid(w.order(),w.grant().unwrap()));
            let b=p.bytes().skip(10).len() as u32;
            assert(r.ciphertext().len()==26+b);
            assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
            assert((header(b)+r.ciphertext()).take(4) =~= header(b));
        } else {assert(c.writer.is_none());assert(c.bytes =~= Seq::<u8>::empty());}
    }
    (result,bytes,delivered)
}

/// The only per-call sizing input beyond public setup and the socket is a
/// policy coin. Its distribution is specified by the enclosing experiment.
pub fn coin_sample<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>, journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,support:&Support,cap:u32,word:u16,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,support.valid(),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=final(journal).rows().last();let rank=crate::coins::chosen(word,support.eligible(cap) as usize);
        &&& final(journal).rows()==old(journal).rows().push(c)
        &&& c.socket==socket && c.poll==poll && c.count==Some(4usize) && c.bytes==out.1@ && c.reply.is_some()==out.2
        &&& out.1@==(if out.0==Some(committed::Outcome::Published){header(support.lengths()[rank as int])}else{Seq::empty()})
    }),
{
    let n=support.count(cap);
    let rank=crate::coins::rank(word,n);
    committed_sample(app,journal,socket,enabled,poll,support,cap,rank)
}

}
