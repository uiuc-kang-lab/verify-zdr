//! One addressed four-byte response read, with both populations' actual empty returns.
use crate::{calibrated,full_record,response_law::{Left,WeightedTicket},singleton::Support,weighted::Policy};
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use owned_application as real;
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

/// The source population also includes parked records whose sample later returns empty.
pub ghost struct Held<H:real::Checkpoint> {
    cut:Left<H>, held:real::owned_records::Produced<H>, request:Seq<u8>, cap:u32, rank:nat,
}
impl<H:real::Checkpoint> Held<H> {
    pub closed spec fn cut(self)->Left<H> {self.cut}
    pub closed spec fn record(self)->real::owned_records::Produced<H> {self.held}
    pub closed spec fn rank(self)->nat {self.rank}
    pub open spec fn addressed<C:Primitives>(self,p:&Policy,socket:usize,rank:nat)->bool {
        self.on::<C>(p.support(),p.cap(),socket,rank)
    }
    pub closed spec fn on<C:Primitives>(self,s:&Support,cap:u32,socket:usize,rank:nat)->bool {
        &&& self.cap==cap && self.rank==rank && rank<s.eligible(cap)
        &&& self.held.valid(self.request,cap) && crate::application::within(self.request,1)
        &&& s.lengths()[rank as int]==self.held.bytes().skip(10).len()
        &&& self.cut.valid::<C>() && self.cut.socket==socket && self.cut.count==Some(4usize)
        &&& self.cut.bytes==(if self.cut.initial_header(){full_record::header(s.lengths()[rank as int])}else{Seq::empty()})
    }
}

pub fn source_sample<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,
    socket:usize,enabled:bool,poll:Option<usize>,deadlines:&mut real::Deadlines,support:&Support,cap:u32,word:u16,
)->(out:(Option<real::Outcome>,Vec<u8>,bool,Ghost<Held<Selected<'a,X,F>>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        support.valid(),crate::budget::table_bound(),({
            let req=old(app).seats()[socket as int].account()->Active_0.order();
            &&& req.ep().response==cap && crate::application::within(req.request(),1)
        }),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let w=out.3@;let c=w.cut();
        &&& w.record()==old(app).pending(socket).unwrap() && w.on::<C>(support,cap,socket,w.rank())
        &&& final(journal).rows()==old(journal).rows().push(c)
        &&& c.bytes==out.1@ && c.poll==poll && c.reply.is_some()==out.2
        &&& c.initial_header()==(out.0==Some(real::Outcome::Published))
    }),
{
    let ghost seat=app.seats()[socket as int];
    let ghost order=seat.account()->Active_0.order();
    let ghost held=app.pending(socket).unwrap();
    proof {
        assert(seat.valid::<C>(app.log()));
        assert(seat.account()->Active_0.valid::<C>());
        full_record::source_length(held,order.request(),cap,support);
    }
    let ghost rank=choose|i:int|0<=i<support.eligible(cap) && i<support.lengths().len()
        && #[trigger] support.lengths()[i]==held.bytes().skip(10).len() as u32;
    let (outcome,bytes,delivered)=full_record::real_sample(app,journal,socket,enabled,poll,deadlines,support,cap,word);
    let ghost c=journal.rows().last();
    let ghost sample=Held{cut:c,held,request:order.request(),cap,rank:rank as nat};
    (outcome,bytes,delivered,Ghost(sample))
}

pub type Test = spec_fn(Seq<u8>)->bool;

pub ghost struct Scores { pub proposed:nat, pub returned:nat, pub absent:nat }

pub open spec fn zero()->Scores {Scores{proposed:0,returned:0,absent:0}}
pub open spec fn add(a:Scores,b:Scores)->Scores {
    Scores{proposed:a.proposed+b.proposed,returned:a.returned+b.returned,absent:a.absent+b.absent}
}
pub open spec fn row(test:Test,full:Seq<u8>,bytes:Seq<u8>,published:bool)->Scores {
    Scores{proposed:if test(full){1}else{0},returned:if test(bytes){1}else{0},absent:if published{0}else{1}}
}
spec fn shift(s:Scores,empty:bool)->bool {
    if empty {s.proposed<=s.returned && s.returned<=s.proposed+s.absent}
    else {s.returned<=s.proposed && s.proposed<=s.returned+s.absent}
}
proof fn shifted(a:Scores,b:Scores,e:bool)
    requires shift(a,e),shift(b,e),
    ensures shift(add(a,b),e),
{}

pub type Source<H> = spec_fn(nat,nat)->Held<H>;
pub type Target<K,S> = spec_fn(nat,nat)->WeightedTicket<K,S>;

pub open spec fn source_bin<H:real::Checkpoint>(xs:Source<H>,p:&Policy,test:Test,i:nat,n:nat)->Scores
    decreases n,
{
    if n==0 {zero()} else {
        let j=(n-1) as nat;let c=xs(i,j).cut();
        add(source_bin(xs,p,test,i,j),row(test,full_record::header(p.support().lengths()[i as int]),c.bytes,c.initial_header()))
    }
}
pub open spec fn source_totals<H:real::Checkpoint>(xs:Source<H>,p:&Policy,c:Seq<u32>,test:Test,k:nat)->Scores
    recommends k<=c.len(),
    decreases k,
{
    if k==0 {zero()} else {
        let i=(k-1) as nat;add(source_totals(xs,p,c,test,i),source_bin(xs,p,test,i,c[i as int] as nat))
    }
}
pub open spec fn target_block<K:committed_application::Checkpoint,S>(xs:Target<K,S>,p:&Policy,test:Test,j:nat,n:nat)->Scores
    recommends n<=65536,
    decreases n,
{
    if n==0 {zero()} else {
        let i=(n-1) as nat;let r=xs(j,i).record();
        let full=full_record::header(p.support().lengths()[p.chosen(i as u16) as int]);
        add(target_block(xs,p,test,j,i),row(test,full,r.cut().bytes,r.result()==Some(committed_application::Outcome::Published)))
    }
}
pub open spec fn target_totals<K:committed_application::Checkpoint,S>(xs:Target<K,S>,p:&Policy,test:Test,q:nat)->Scores
    decreases q,
{
    if q==0 {zero()} else {
        let j=(q-1) as nat;add(target_totals(xs,p,test,j),target_block(xs,p,test,j,65536))
    }
}

pub open spec fn ranks(p:&Policy,test:Test)->spec_fn(nat)->bool {
    |i:nat| test(full_record::header(p.support().lengths()[i as int]))
}
pub open spec fn reference<C:Primitives,H:real::Checkpoint>(xs:Source<H>,p:&Policy,c:Seq<u32>,socket:usize)->bool {
    forall|i:nat,j:nat|i<c.len() && j<c[i as int] ==> (#[trigger] xs(i,j)).addressed::<C>(p,socket,i)
}
pub open spec fn uniform<C:Primitives,K:committed_application::Checkpoint,S>(
    xs:Target<K,S>,p:&Policy,q:nat,socket:usize,
)->bool {
    forall|j:nat,i:nat| j<q && i<65536 ==> ({
        let s=#[trigger] xs(j,i);
        &&& s.sound::<C>(p) && s.word()==i as u16 && s.record().cut().socket==socket
    })
}

proof fn bin<C:Primitives,H:real::Checkpoint>(xs:Source<H>,p:&Policy,c:Seq<u32>,f:Test,s:usize,i:nat,n:nat)
    requires reference::<C,H>(xs,p,c,s),i<c.len(),n<=c[i as int],
    ensures ({
        let t=source_bin(xs,p,f,i,n);
        &&& shift(t,f(Seq::empty())) && t.proposed==(if ranks(p,f)(i){n}else{0nat})
        &&& t.absent<=n && t.returned<=n
    }),
    decreases n,
{
    if n>0 {
        let j=(n-1) as nat;bin::<C,H>(xs,p,c,f,s,i,j);
        let sample=xs(i,j);let cut=sample.cut();
        let h=full_record::header(p.support().lengths()[i as int]);let pubd=cut.initial_header();
        assert(sample.on::<C>(p.support(),p.cap(),s,i));
        assert(cut.bytes==if pubd{h}else{Seq::empty()});
        shifted(source_bin(xs,p,f,i,j),row(f,h,cut.bytes,pubd),f(Seq::empty()));
    }
}
proof fn source_count<C:Primitives,H:real::Checkpoint>(xs:Source<H>,p:&Policy,c:Seq<u32>,f:Test,s:usize,k:nat)
    requires reference::<C,H>(xs,p,c,s),k<=c.len(),calibrated::prefix(c,c.len())>0,
    ensures ({
        let t=source_totals(xs,p,c,f,k);
        &&& calibrated::event(c,ranks(p,f),k).0<=k
        &&& shift(t,f(Seq::empty())) && t.proposed==calibrated::event(c,ranks(p,f),k).1
        &&& t.absent<=calibrated::prefix(c,k) && t.returned<=calibrated::prefix(c,k)
    }),
    decreases k,
{
    if k>0 {
        let i=(k-1) as nat;source_count::<C,H>(xs,p,c,f,s,i);
        bin::<C,H>(xs,p,c,f,s,i,c[i as int] as nat);
        shifted(source_totals(xs,p,c,f,i),source_bin(xs,p,f,i,c[i as int] as nat),f(Seq::empty()));
    }
}
proof fn block<C:Primitives,K:committed_application::Checkpoint,S>(xs:Target<K,S>,p:&Policy,f:Test,s:usize,q:nat,j:nat,n:nat)
    requires uniform::<C,K,S>(xs,p,q,s),j<q,n<=65536,p.tickets().len()==65536,
    ensures ({
        let t=target_block(xs,p,f,j,n);
        &&& shift(t,f(Seq::empty())) && t.proposed==calibrated::words_for(p.tickets(),ranks(p,f),n)
        &&& t.absent<=n && t.returned<=n
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;block::<C,K,S>(xs,p,f,s,q,j,i);
        let t=xs(j,i);let r=t.record();let pubd=r.result()==Some(committed_application::Outcome::Published);
        let h=full_record::header(p.support().lengths()[p.chosen(i as u16) as int]);
        assert(t.sound::<C>(p) && t.word()==i as u16);
        assert(r.cut().bytes==if pubd{h}else{Seq::empty()});
        shifted(target_block(xs,p,f,j,i),row(f,h,r.cut().bytes,pubd),f(Seq::empty()));
    }
}
proof fn blocks<C:Primitives,K:committed_application::Checkpoint,S>(xs:Target<K,S>,p:&Policy,f:Test,s:usize,q:nat,k:nat)
    requires uniform::<C,K,S>(xs,p,q,s),k<=q,p.tickets().len()==65536,
    ensures ({
        let t=target_totals(xs,p,f,k);
        &&& shift(t,f(Seq::empty())) && t.proposed==k*calibrated::words_for(p.tickets(),ranks(p,f),65536)
        &&& t.absent<=65536*k && t.returned<=65536*k
    }),
    decreases k,
{
    if k>0 {
        let j=(k-1) as nat;blocks::<C,K,S>(xs,p,f,s,q,j);
        block::<C,K,S>(xs,p,f,s,q,j,65536);
        let w=calibrated::words_for(p.tickets(),ranks(p,f),65536);
        assert(k*w==j*w+w) by(nonlinear_arith) requires k==j+1;
        shifted(target_totals(xs,p,f,j),target_block(xs,p,f,j,65536),f(Seq::empty()));
    }
}

pub open spec fn maximum(a:nat,b:nat)->nat {if a>b{a}else{b}}
proof fn scale(a:nat,b:nat,n:nat)
    requires a<=b, ensures a*n<=b*n,
{ assert(a*n<=b*n) by(nonlinear_arith) requires a<=b; }
proof fn scaled_shift(t:Scores,e:bool,n:nat)
    requires shift(t,e),
    ensures shift(Scores{proposed:t.proposed*n,returned:t.returned*n,absent:t.absent*n},e),
{
    assert((t.proposed+t.absent)*n==t.proposed*n+t.absent*n) by(nonlinear_arith);
    assert((t.returned+t.absent)*n==t.returned*n+t.absent*n) by(nonlinear_arith);
    if e {scale(t.proposed,t.returned,n);scale(t.returned,t.proposed+t.absent,n);}
    else {scale(t.returned,t.proposed,n);scale(t.proposed,t.returned+t.absent,n);}
}

/// Compare unconditional votes on the concrete, addressed returned bytes.
/// The reference contains c[i] real samples of parked rank i, including all
/// their nonpublications. Every comparison block contains one genuine call for
/// every word. Its outcome may depend on that word and the block arbitrarily.
/// To apply this finite result, both enumerations must represent their own
/// actual populations at the common predeclared public cut.
pub proof fn returned_event<C:Primitives,H:real::Checkpoint,K:committed_application::Checkpoint,S>(
    source:Source<H>,target:Target<K,S>,p:&Policy,c:Seq<u32>,socket:usize,q:nat,f:Test,
)
    requires 0<q,0<calibrated::prefix(c,c.len()),c.len()==p.support().eligible(p.cap()),c.len()<=145,
        reference::<C,H>(source,p,c,socket),uniform::<C,K,S>(target,p,q,socket),
        p.tickets().len()==65536,
        forall|j:int|0<=j<p.tickets().len() ==> #[trigger] p.tickets()[j]<c.len(),
        forall|i:usize|i<c.len() ==> #[trigger] crate::weighted::occurrences(p.tickets(),i,65536)==calibrated::slots(c,i as nat),
    ensures ({
        let m=calibrated::prefix(c,c.len());let d=65536*q;
        let l=source_totals(source,p,c,f,c.len());let r=target_totals(target,p,f,q);
        let n=calibrated::event(c,ranks(p,f),c.len()).0;
        let other=(c.len()-n) as nat;let k=if n<other {n}else{other};
        let missing=maximum(l.absent*d,r.absent*m);let loss=k*m*q+missing;
        &&& l.absent<=m && l.returned<=m && r.absent<=d && r.returned<=d
        &&& l.returned*d<=r.returned*m+loss && r.returned*m<=l.returned*d+loss
        &&& c.len()<=93 ==> (l.returned*d<=r.returned*m+46*m*q+missing && r.returned*m<=l.returned*d+46*m*q+missing)
    }),
{
    source_count::<C,H>(source,p,c,f,socket,c.len());blocks::<C,K,S>(target,p,f,socket,q,q);
    calibrated::compiled_event(p,c,ranks(p,f));
    let l=source_totals(source,p,c,f,c.len());let r=target_totals(target,p,f,q);
    let m=calibrated::prefix(c,c.len());let d=65536*q;
    let w=calibrated::words_for(p.tickets(),ranks(p,f),65536);
    let n=calibrated::event(c,ranks(p,f),c.len()).0;
    let other=(c.len()-n) as nat;let k=if n<other {n}else{other};
    let a=l.proposed;let b=r.proposed;
    scale(w*m,65536*a+k*m,q);scale(65536*a,w*m+k*m,q);
    assert((w*m)*q==b*m && (65536*a)*q==a*d && (65536*a+k*m)*q==a*d+k*m*q
        && (w*m+k*m)*q==b*m+k*m*q) by(nonlinear_arith) requires b==q*w,d==65536*q;
    scaled_shift(l,f(Seq::empty()),d);scaled_shift(r,f(Seq::empty()),m);
    if c.len()<=93 { assert(k<=46);scale(k,46,m);scale(k*m,46*m,q); }
}

}
