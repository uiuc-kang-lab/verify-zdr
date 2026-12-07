//! Choose from the entire public body-length interval at one addressed handoff.
//! The real parked record and both private recipient projections are proof data.
#[cfg(verus_keep_ghost)]
use crate::{buckets, full_record};
use committed_application as committed;
use confined_boundary::client::Primitives;
#[cfg(verus_keep_ghost)]
use confined_boundary::effects;
use handoff_calibration::response_deadline_record as rounds;
use issued_outputs::RawPort;
use owned_application as real;
use real::causal_sizing::{decide,Decision,PublicSizing};
use real::response_cut_observer::Cut;
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
#[cfg(verus_keep_ghost)]
use query_driver::{Call,Input};
#[cfg(verus_keep_ghost)]
use wire_origin::{Log,Payload};
use vstd::prelude::*;

verus! {

pub open spec fn size(upper:u32,cap:u32)->nat { buckets::maximum(upper,cap) as nat + 1 }
pub open spec fn selected(upper:u32,cap:u32,word:u16)->u32 { (word as nat % size(upper,cap)) as u32 }
pub open spec fn prefix(body:u32,k:usize)->Seq<u8> { full_record::header(body).take(k as int) }

struct Body(u32);
impl PublicSizing for Body {
    type Past=u32;
    closed spec fn past(&self)->u32{self.0}
    open spec fn rule()->spec_fn(u32,usize)->Option<u32>{|n,_|Some(n)}
    fn choose(&self,_socket:usize)->Option<u32>{Some(self.0)}
}

/// The ceiling is a public campaign limit. 256 applies to every admitted
/// stock request. The proposed word and bound require no private input.
pub fn decision(socket:usize,upper:u32,cap:u32,word:u16)->(d:Decision)
    requires 1<=upper<=256,cap<=61440,
    ensures d.socket()==socket,d.body()==Some(selected(upper,cap,word)),
        selected(upper,cap,word)<size(upper,cap)<=36865,
{
    let by_tokens=144*upper;
    let maximum=if by_tokens<cap{by_tokens}else{cap};
    let body=(word as u32)%(maximum+1);
    proof {buckets::band_limits(upper,cap);}
    decide(&Body(body),socket)
}

pub ghost struct Source<H:real::Checkpoint> {
    prior:real::Order, held:real::owned_records::Produced<H>, sampled:Cut<H>, configured:u32,
}
impl<H:real::Checkpoint> Source<H> {
    pub closed spec fn ceiling(self)->u32{self.configured}
    pub closed spec fn order(self)->real::Order{self.prior}
    pub closed spec fn record(self)->real::owned_records::Produced<H>{self.held}
    pub closed spec fn cut(self)->Cut<H>{self.sampled}
    pub open spec fn origin(self,before:Log,after:Log,enabled:bool)->bool {
        &&& before.is_prefix_of(after) && after.len()<=before.len()+1
        &&& self.cut().initial_header()==(before.len()<after.len() && after.last().2 is Cipher)
        &&& before.len()<after.len() ==> ({
            let row=after.last();
            &&& enabled && row.0==Call{channel:Input::ResponderSend,context:self.order().ep().context,session:0}
            &&& row.1 matches Payload::Response(v,false) && v@==self.record().bytes()
        })
    }
    pub open spec fn body(self)->u32{self.record().bytes().skip(10).len() as u32}
    pub open spec fn valid<C:Primitives>(self,s:usize,upper:u32,cap:u32,k:usize)->bool {
        let c=self.cut();let p=self.record();let o=self.order();
        &&& self.ceiling()==upper && 1<=upper<=256 && cap<=61440 && 0<k<=4
        &&& c.valid::<C>() && c.socket==s && c.count==Some(k)
        &&& o.socket()==s && o.ep().response==cap && p.valid(o.request(),cap)
        &&& crate::application::within(o.request(),upper as nat)
        &&& p.bytes().skip(10).len()==self.body() && self.body()<size(upper,cap)
        &&& c.initial_header() ==> c.work.unwrap().response().unwrap().produced()==p
        &&& c.bytes==if c.initial_header(){prefix(self.body(),k)}else{Seq::empty()}
    }
}

pub ghost struct Chosen<K:committed::Checkpoint> { drawn:u16, receipt:rounds::DecisionRecord<K>, configured:u32 }
impl<K:committed::Checkpoint> Chosen<K> {
    pub closed spec fn ceiling(self)->u32{self.configured}
    pub closed spec fn word(self)->u16{self.drawn}
    pub closed spec fn record(self)->rounds::DecisionRecord<K>{self.receipt}
    pub open spec fn valid<C:Primitives>(self,s:usize,upper:u32,cap:u32,k:usize)->bool {
        let rec=self.record();let c=rec.cut();let m=selected(upper,cap,self.word());
        &&& self.ceiling()==upper && 1<=upper<=256 && cap<=61440 && 0<k<=4
        &&& rec.valid::<C>() && rec.cap()==cap && rec.decision().socket()==s && rec.decision().body()==Some(m)
        &&& c.socket==s && c.count==Some(k)
        &&& c.bytes==if c.initial_header(){prefix(m,k)}else{Seq::empty()}
    }
}

pub fn real_sample_unit<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,
    deadlines:&mut real::Deadlines,socket:usize,enabled:bool,poll:Option<usize>,k:usize,upper:u32,cap:u32,
)->(out:(Option<real::Outcome>,Vec<u8>,bool,Ghost<Source<Selected<'a,X,F>>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        0<k<=4,1<=upper<=256,cap<=61440,crate::budget::table_bound(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
        upper<256 ==> crate::application::within(old(app).seats()[socket as int].account()->Active_0.order().request(),upper as nat),
    ensures final(app).valid(),final(journal).valid::<C>(),*final(deadlines)==*old(deadlines),({
        let t=out.3@;let c=t.cut();
        &&& t.origin(old(app).log(),final(app).log(),enabled)
        &&& t.valid::<C>(socket,upper,cap,k) && t.record()==old(app).pending(socket).unwrap()
        &&& t.order()==old(app).seats()[socket as int].account()->Active_0.order()
        &&& c.poll==poll && c.registered(real::response_cut_observer::registration(old(app).seats(),poll))
        &&& final(journal).rows()==old(journal).rows().push(c)
        &&& out.1@==c.bytes && out.2==c.reply.is_some() && out.0.is_some()==enabled
        &&& c.initial_header()==(out.0==Some(real::Outcome::Published))
    }),
{
    let ghost prior=app.seats()[socket as int].account()->Active_0.order();
    let ghost held=app.pending(socket).unwrap();
    proof {
        assert(app.seats()[socket as int].valid::<C>(app.log()));
        assert(app.seats()[socket as int].account()->Active_0.valid::<C>());
        assert(crate::application::within(prior.request(),upper as nat));
        crate::application::selected_record(held,prior.request(),cap,upper as nat);
        buckets::band_limits(upper,cap);
    }
    let result=app.submit_prepared_real(enabled,socket);
    let ghost w=app.seats()[socket as int].account()->Active_0;
    proof {
        assert(app.seats()[socket as int].valid::<C>(app.log()));assert(w.valid::<C>());
        if let Some(p)=poll {
            if p!=socket && p<old(app).seats().len(){assert(app.seats()[p as int]==old(app).seats()[p as int]);}
        }
        assert(real::response_cut_observer::registration(app.seats(),poll)==real::response_cut_observer::registration(old(app).seats(),poll));
    }
    let (bytes,private,Ghost(c))=real::response_cut_observer::sample_into(app,journal,socket,Some(k),poll);
    proof {
        assert(c.work==Some(w));
        if result==Some(real::Outcome::Published) {
            assert(c.initial_header());c.header_bytes::<C>();
            let r=w.response().unwrap();let b=held.bytes().skip(10).len() as u32;
            assert(r.valid(w.order(),w.grant().unwrap()) && r.produced()==held);
            assert(r.ciphertext().len()==26+b);
            assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
            assert((full_record::header(b)+r.ciphertext()).take(k as int) =~= prefix(b,k));
        } else {assert(c.writer.is_none() && c.bytes.len()==0);}
    }
    (result,bytes,private,Ghost(Source{prior,held,sampled:c,configured:upper}))
}

pub fn real_sample<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,
    deadlines:&mut real::Deadlines,socket:usize,enabled:bool,poll:Option<usize>,k:usize,upper:u32,cap:u32,_word:u16,
)->(out:(Option<real::Outcome>,Vec<u8>,bool,Ghost<Source<Selected<'a,X,F>>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        0<k<=4,1<=upper<=256,cap<=61440,crate::budget::table_bound(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
        upper<256 ==> crate::application::within(old(app).seats()[socket as int].account()->Active_0.order().request(),upper as nat),
    ensures final(app).valid(),final(journal).valid::<C>(),*final(deadlines)==*old(deadlines),({
        let t=out.3@;let c=t.cut();
        &&& t.origin(old(app).log(),final(app).log(),enabled)
        &&& t.valid::<C>(socket,upper,cap,k) && t.record()==old(app).pending(socket).unwrap()
        &&& t.order()==old(app).seats()[socket as int].account()->Active_0.order()
        &&& c.poll==poll && c.registered(real::response_cut_observer::registration(old(app).seats(),poll))
        &&& final(journal).rows()==old(journal).rows().push(c)
        &&& out.1@==c.bytes && out.2==c.reply.is_some() && out.0.is_some()==enabled
        &&& c.initial_header()==(out.0==Some(real::Outcome::Published))
    }),
{
    real_sample_unit(app,journal,deadlines,socket,enabled,poll,k,upper,cap)
}

pub fn committed_sample<'p,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,k:usize,upper:u32,cap:u32,word:u16,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<Chosen<K>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        0<k<=4,1<=upper<=256,cap<=61440,old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let t=out.3@;let rec=t.record();let c=rec.cut();
        &&& t.valid::<C>(socket,upper,cap,k) && t.word()==word && rec.result()==out.0
        &&& rec.order()==old(app).seats()[socket as int].account()->Active_0.order()
        &&& rec.before()==old(journal).rows() && final(journal).rows()==rec.before().push(c)
        &&& c.poll==poll && c.registered(committed::response_cut_observer::registration(old(app).seats(),poll))
        &&& out.1@==c.bytes && out.2==c.reply.is_some() && out.0.is_some()==enabled
        &&& !enabled ==> c.work.unwrap().prepared()==old(app).pending(socket)
    }),
{
    let d=decision(socket,upper,cap,word);
    let (result,bytes,private,Ghost(rec))=rounds::committed_round(app,journal,enabled,&d,k,poll);
    proof {
        let c=rec.cut();let b=selected(upper,cap,word);
        if c.initial_header() {
            c.header_bytes::<C>();
            let w=c.work.unwrap();let r=w.response().unwrap();
            assert(r.valid(w.order(),w.grant().unwrap()) && w.order().response_packet().len()==10+b);
            assert(r.ciphertext().len()==26+b);
            assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
            assert((full_record::header(b)+r.ciphertext()).take(k as int) =~= prefix(b,k));
        } else {assert(c.bytes.len()==0);}
    }
    (result,bytes,private,Ghost(Chosen{drawn:word,receipt:rec,configured:upper}))
}

/// The first two octets are constant over the admitted sizes. The third
/// identifies a band of lengths, and the fourth identifies an exact length.
pub open spec fn class(body:u32,k:usize)->usize {
    if k<=2 {0} else if k==3 {buckets::bucket(body) as usize} else {body as usize}
}
pub proof fn prefix_class(a:u32,b:u32,k:usize)
    requires a<=61440,b<=61440,1<=k<=4,
    ensures (prefix(a,k)==prefix(b,k))==(class(a,k)==class(b,k)),
{
    if k==4 {
        assert(prefix(a,k) =~= full_record::header(a));
        assert(prefix(b,k) =~= full_record::header(b));
        full_record::header_injective(a,b);
    } else {
        let x=(26+a) as u32;let y=(26+b) as u32;
        assert((x>>24) as u8==0 && (x>>16) as u8==0 && x>>8==x/256u32)
            by(bit_vector) requires x<=61466u32;
        assert((y>>24) as u8==0 && (y>>16) as u8==0 && y>>8==y/256u32)
            by(bit_vector) requires y<=61466u32;
        if k==3 {
            assert(prefix(a,k) =~= seq![0u8,0u8,buckets::bucket(a) as u8]);
            assert(prefix(b,k) =~= seq![0u8,0u8,buckets::bucket(b) as u8]);
            if class(a,k)!=class(b,k){assert(prefix(a,k)[2]!=prefix(b,k)[2]);}
        } else {assert(prefix(a,k) =~= prefix(b,k));}
    }
}

/// Compare the actual returns. A disabled, refused or silent response carries
/// its own empty return. No coupling between publication and the word is used.
pub proof fn compare<C:Primitives,H:real::Checkpoint,K:committed::Checkpoint>(
    a:Source<H>,b:Chosen<K>,socket:usize,upper:u32,cap:u32,k:usize,
)
    requires a.valid::<C>(socket,upper,cap,k),b.valid::<C>(socket,upper,cap,k),
    ensures ({
        let x=a.cut();let y=b.record().cut();let z=selected(upper,cap,b.word());
        &&& (x.bytes==y.bytes)==((!x.initial_header() && !y.initial_header())
            || (x.initial_header() && y.initial_header() && class(a.body(),k)==class(z,k)))
        &&& x.initial_header() && y.initial_header() && (k<=2 || (k==3 && size(upper,cap)<=230)) ==> x.bytes==y.bytes
    }),
{
    let n=size(upper,cap);let z=selected(upper,cap,b.word());
    buckets::band_limits(upper,cap);
    assert(z<n && n<=61441);
    prefix_class(a.body(),z,k);
    assert(prefix(a.body(),k).len()==k && prefix(z,k).len()==k);
}

/// Reuse the existing finite-word table theorem on a proof-only sequence.
/// The ordinary policy computes a remainder directly and allocates no table.
pub open spec fn labels(n:nat,k:usize)->Seq<usize> {Seq::new(n,|i:int|class(i as u32,k))}
pub open spec fn lower(body:u32,k:usize)->nat {
    if k<=2 {0} else if k==3 {
        let bucket=buckets::bucket(body) as nat;
        if bucket==0 {0} else {(256*bucket-26) as nat}
    } else {body as nat}
}
pub open spec fn upper_exclusive(body:u32,k:usize)->nat {
    if k<=2 {61441} else if k==3 {(256*(1+buckets::bucket(body) as nat)-26) as nat}
    else {body as nat+1}
}
/// Number of body lengths in this prefix class strictly below end.
pub open spec fn width(body:u32,k:usize,end:nat)->nat {
    let lo=lower(body,k);let hi=upper_exclusive(body,k);
    if end<=lo {0} else if end<=hi {(end-lo) as nat} else {(hi-lo) as nat}
}
pub open spec fn match_count(body:u32,n:nat,k:usize)->nat
    recommends 0<n<=36865, body<n, 1<=k<=4,
{
    (65536nat/n)*width(body,k,n) + width(body,k,65536nat%n)
}

proof fn count_class(body:u32,n:nat,k:usize,end:nat)
    requires end<=n<=36865,body<n,1<=k<=4,
    ensures crate::weighted::occurrences(labels(n,k),class(body,k),end)==width(body,k,end),
    decreases end,
{
    if end>0 {
        let i=(end-1) as nat;
        count_class(body,n,k,i);
        assert(labels(n,k)[i as int]==class(i as u32,k));
        assert((lower(body,k)<=i<upper_exclusive(body,k))==(class(i as u32,k)==class(body,k)));
        assert(width(body,k,end)==width(body,k,i) + if class(i as u32,k)==class(body,k){1nat}else{0nat});
    }
}

pub proof fn word_counts(body:u32,n:nat,k:usize)
    requires 0<n<=36865, body<n, 1<=k<=4,
    ensures crate::weighted::draws(labels(n,k),class(body,k),65536)==match_count(body,n,k),
        k<=2 ==> match_count(body,n,k)==65536,
        k==4 ==> match_count(body,n,k)==65536nat/n + if body<65536nat%n {1nat}else{0nat},
        k==3 ==> 1<=width(body,k,n)<=256,
{
    let t=labels(n,k);let rank=class(body,k);
    crate::weighted::cycles(t,rank,65536);
    count_class(body,n,k,n);
    count_class(body,n,k,65536nat%n);
    if k<=2 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(65536,n as int);
        assert((65536nat/n)*n==n*(65536nat/n)) by(nonlinear_arith);
    } else if k==4 {
        assert(width(body,k,n)==1);
        assert(width(body,k,65536nat%n)==if body<65536nat%n {1nat}else{0nat});
        assert(match_count(body,n,k)==(65536nat/n)*1+width(body,k,65536nat%n));
    }
}

/// A fixed parked body has these matching proposed words, including when its
/// own later return is empty. Converting counts into probabilities additionally
/// requires a uniform word independent of that selected source outcome.
pub proof fn source_words<C:Primitives,H:real::Checkpoint>(
    a:Source<H>,socket:usize,upper:u32,cap:u32,k:usize,
)
    requires a.valid::<C>(socket,upper,cap,k),
    ensures ({
        let n=size(upper,cap);let m=a.body();
        &&& crate::weighted::draws(labels(n,k),class(m,k),65536)==match_count(m,n,k)
        &&& forall|w:u16| prefix(m,k)==prefix(#[trigger] selected(upper,cap,w),k)
            <==> labels(n,k)[(w as nat%n) as int]==class(m,k)
    }),
{
    let n=size(upper,cap);let m=a.body();
    buckets::band_limits(upper,cap);
    word_counts(m,n,k);
    assert forall|w:u16| prefix(m,k)==prefix(#[trigger] selected(upper,cap,w),k)
        <==> labels(n,k)[(w as nat%n) as int]==class(m,k) by {
        let body=selected(upper,cap,w);
        assert(labels(n,k)[(w as nat%n) as int]==class(body,k));
        prefix_class(m,body,k);
    }
}
}
