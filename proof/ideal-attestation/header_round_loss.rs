include!("causal_round_loss.rs");
#[path="../noise-packets/application_frame.rs"]
pub mod ordinary;

pub mod header_round {
use super::*;
use causal_coin_tree::{Tape, fair, fair_support};
use ordinary::FrameWrite;
use ordinary::header_deadline as header;
use header::{Attempt, Bin, Domain, Observation, due};
use round_loss::{Arm, Cursor};
verus! {

pub enum TransferView {
    Response(Address, Bytes),
    Other(Bytes),
}
pub struct Visible<M> {
    pub transfer: TransferView,
    pub feedback: M,
}

pub struct PublicKey<M,A> {
    pub past: HostHistory<Visible<M>>,
    pub signal: Bytes,
    pub command: A,
}

pub struct Offer {
    pub owner: Address,
    pub domain: Domain,
    pub profile: Seq<Observation>,
    pub bins: Seq<Bin>,
    pub bytes: Bytes,
}
pub open spec fn prepared(o:Offer)->bool {
    header::from_profile(o.bins,o.domain,o.profile) && header::selected(o.bins,Some(o.bytes))
}

// Selection consumes the public profile before any acknowledgement is supplied.
pub struct Commitment {
    bytes: Vec<u8>,
    owner: (usize,usize),
    info: Ghost<Offer>,
}
impl Commitment {
    pub closed spec fn value(&self)->Offer {self.info@}
    pub fn published(&self)->(bytes:&[u8])
        requires self.valid(), ensures bytes@==self.value().bytes,
    {self.bytes.as_slice()}
    pub closed spec fn valid(&self)->bool {
        prepared(self.value()) && self.value().bytes==self.bytes@ && self.value().owner==self.owner
    }
}
pub fn commit(owner:(usize,usize),cap:u32,prefix:&[u8],profile:&[Observation])->(out:Option<Commitment>)
    ensures
        cap<=ordinary::RESPONSE_BODY && prefix.len()<4 && header::total(profile@)<=u64::MAX
            && (exists|s:Bytes| (Domain{cap,prefix:prefix@}).permits(Some(s))) ==> out.is_some(),
        out matches Some(c) ==> c.valid() && prepared(c.value()) && c.value().owner==owner &&
        c.value().domain==(Domain{cap,prefix:prefix@}) && c.value().profile==profile@,
{
    let bins=match header::prepare(cap,prefix,profile) {Some(b)=>b,None=>return None};
    let pick=match header::publish(&bins) {
        Some(p)=>p,
        None=>{
            proof {
                let d=Domain{cap,prefix:prefix@};
                if exists|s:Bytes| d.permits(Some(s)) {
                    let s=choose|s:Bytes| d.permits(Some(s));
                    assert(header::listed(bins@,s));
                }
            }
            return None;
        }
    };
    assert(header::selected(bins@,Some(pick@)));
    let mut bytes=Vec::<u8>::new(); bytes.extend_from_slice(pick);
    assert(bytes@ =~= pick@);
    let ghost info=Offer{owner,domain:Domain{cap,prefix:prefix@},profile:profile@,bins:bins@,bytes:bytes@};
    Some(Commitment{owner,bytes,info:Ghost(info)})
}

pub struct WritePair {
    pub source: Attempt,
    pub peer: FrameWrite,
}
pub open spec fn source_chunk(a:Attempt)->Bytes{
    due(a.writer,(a.writer.cursor()+a.accepted) as int)
}
pub open spec fn peer_chunk(row:WritePair)->Bytes{
    due(row.peer,(row.peer.cursor()+row.source.accepted) as int)
}
pub open spec fn admits(row:WritePair,o:Offer)->bool {
    let a=row.source;
    &&& o.domain.contains(a)
    &&& o.domain.contains(Attempt{writer:row.peer,accepted:a.accepted})
    &&& due(row.peer,4)==o.bytes
}
pub proof fn common_ack(row:WritePair,o:Offer)
    requires admits(row,o),
    ensures peer_chunk(row)==o.bytes.take(row.source.accepted as int),
        header::matches(row.source,Some(o.bytes))==(source_chunk(row.source)==peer_chunk(row)),
{
    let at=row.peer.cursor() as int; let n=row.source.accepted as int;
    row.peer.bounds();
    assert(at<at+n<=4<=row.peer.wire().len());
    assert(due(row.peer,at+n) =~= due(row.peer,4).take(n));
}

pub struct Acknowledged {
    pub owner:(usize,usize),
    pub source:Vec<u8>,
    pub peer:Vec<u8>,
}

// This observer consumes the same positive write result on two ordinary cursors.
pub fn acknowledged(w:&mut FrameWrite,peer:&mut FrameWrite,n:usize,cap:u32,offer:&Commitment)
    ->(chunks:Acknowledged)
    requires offer.valid(),cap==offer.value().domain.cap,
        admits(WritePair{source:Attempt{writer:*old(w),accepted:n},peer:*old(peer)},offer.value()),
    ensures ({
        let a=Attempt{writer:*old(w),accepted:n};
        let row=WritePair{source:a,peer:*old(peer)};
        &&& chunks.owner==offer.value().owner
        &&& chunks.source@==source_chunk(a) && chunks.peer@==peer_chunk(row)
        &&& final(w).prefix()==old(w).prefix()+chunks.source@ && final(peer).prefix()==old(peer).prefix()+chunks.peer@
        &&& (chunks.source@==chunks.peer@)==header::matches(a,Some(offer.value().bytes))
    }),
{
    proof { common_ack(WritePair{source:Attempt{writer:*w,accepted:n},peer:*peer},offer.value()); }
    let raw_x=header::accept_with_limit(w,n,cap);
    let mut x=Vec::<u8>::new(); x.extend_from_slice(raw_x);
    assert(x@ =~= raw_x@);
    let raw_y=header::accept_with_limit(peer,n,cap);
    let mut y=Vec::<u8>::new(); y.extend_from_slice(raw_y);
    assert(y@ =~= raw_y@);
    Acknowledged{owner:offer.owner,source:x,peer:y}
}

#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Local<Z,S,R,C,T,M,U,A>{
    pub arm:Arm<Z,S,R,C,T,Visible<M>,U,A>,
    pub setup:Z,
    pub round:nat,
    pub prefix:Tape,
}
impl<Z,S,R,C,T,M,U,A> Local<Z,S,R,C,T,M,U,A>{
    pub open spec fn live(self)->bool {
        self.prefix.len()==self.round*self.arm.width && self.arm.live(self.setup,self.round,self.prefix)
    }
    pub open spec fn past(self)->History<Visible<M>>{
        self.arm.cursor(self.setup,self.round,self.prefix)->Matched_2
    }
    pub open spec fn key(self)->PublicKey<M,A>{
        let h=self.past(); let obs=(self.arm.observer)(self.setup);
        let cmd=(obs.env)(h).unwrap();
        PublicKey{past:host_history(h),signal:cmd.1,command:(obs.host)(host_history(h),cmd.1)}
    }
    pub open spec fn outputs(self,block:Tape)->(Round<Visible<M>>,Round<Visible<M>>){
        let arm=self.arm;let z=self.setup;
        let cur=arm.cursor(z,self.round,self.prefix);
        let h=self.past();let obs=(arm.observer)(z);
        let cmd=(obs.env)(h).unwrap();
        let coins=arm.pair(z,self.round+1,self.prefix+block).tape[self.round as int];
        (advance(arm.left,obs.host,cur->Matched_0,h,cmd,coins.0).1,
         advance(arm.right,obs.host,cur->Matched_1,h,cmd,coins.1).1)
    }
    pub proof fn observed(self,b:Tape)
        requires self.live(),b.len()==self.arm.width,
        ensures ({
            let (x,y)=self.outputs(b);
            let a=self.arm;let k=self.round; let p=self.prefix+b;let z=self.setup;
            &&& a.seen(z,k+1,p,Difference::Public)==(if x.public!=y.public{1nat}else{0nat})
            &&& a.seen(z,k+1,p,Difference::Private)==(if x.public==y.public && x.private!=y.private{1nat}else{0nat})
        }),
    {
        self.arm.new_block(self.setup,self.round,self.prefix,b);
        match self.arm.cursor(self.setup,self.round,self.prefix) {
            Cursor::Matched(_,_,h)=>{assert(((self.arm.observer)(self.setup).env)(h).is_some());},
            _=>{},
        }
    }
}
pub type Policy<M,A> = spec_fn(PublicKey<M,A>)->Offer;
pub type Cases = spec_fn(Tape)->Option<WritePair>;

// Feedback can include every public field beyond transfer address and bytes.
// On blocks outside the positive write case, the original observations are used.
pub open spec fn fits_case<M>(x:Round<Visible<M>>,y:Round<Visible<M>>,c:Option<WritePair>,o:Offer)->bool {
    match c {
        None=>true,
        Some(row)=> admits(row,o) && x.public.transfer==TransferView::Response(o.owner,source_chunk(row.source))
             && y.public.transfer==TransferView::Response(o.owner,peer_chunk(row)),
    }
}
pub open spec fn residual<M>(x:Round<Visible<M>>,y:Round<Visible<M>>,c:Option<WritePair>,o:Offer)->nat {
    match c {
        None=>if x.public!=y.public {1}else{0},
        Some(row)=>if header::matches(row.source,Some(o.bytes)) && x.public.feedback!=y.public.feedback {1}else{0},
    }
}
pub open spec fn eligible(rows:Law<Tape>,pick:Cases)->Law<Attempt> decreases rows.len() {
    if rows.len()==0 {Seq::empty()} else {
        let (b,w)=rows.last(); let prior=eligible(rows.drop_last(),pick);
        match pick(b) {None=>prior,Some(row)=>prior.push((row.source,w))}
    }
}
pub open spec fn failed(b:Tape,pick:Cases,o:Offer)->nat {
    match pick(b){None=>0,Some(row)=>if header::matches(row.source,Some(o.bytes)){0}else{1}}
}
proof fn selected_count(rows:Law<Tape>,pick:Cases,o:Offer)
    ensures expectation(rows,|b:Tape|failed(b,pick,o))==header::miss(eligible(rows,pick),Some(o.bytes)),
    decreases rows.len(),
{
    let f=|b:Tape|failed(b,pick,o);
    if rows.len()>0 {
        let (b,w)=rows.last();let old=eligible(rows.drop_last(),pick);
        selected_count(rows.drop_last(),pick,o);
        assert(expectation(rows.drop_last(),f)==header::miss(old,Some(o.bytes)));
        if let Some(r)=pick(b) {
            assert(old.push((r.source,w)).drop_last() =~= old);
            assert(old.push((r.source,w)).last()==(r.source,w));
            assert(eligible(rows,pick)==old.push((r.source,w)));
            let step=if header::matches(r.source,Some(o.bytes)){0nat}else{1nat};
            assert(header::miss(eligible(rows,pick),Some(o.bytes))==header::miss(old,Some(o.bytes))+w*step);
            assert(f(b)==step);
        } else {assert(f(b)==0); assert(w*f(b)==0) by(nonlinear_arith) requires f(b)==0; assert(eligible(rows,pick)==old);}
        assert(expectation(rows,f)==expectation(rows.drop_last(),f)+w*f(b));
        assert(expectation(rows,f)==header::miss(eligible(rows,pick),Some(o.bytes)));
    } else {
        assert(eligible(rows,pick).len()==0);
        assert(header::miss(eligible(rows,pick),Some(o.bytes))==0);
    }
}
proof fn added<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    ensures expectation(rows,|x:X|f(x)+g(x))==expectation(rows,f)+expectation(rows,g),
    decreases rows.len(),
{
    if rows.len()>0 {
        added(rows.drop_last(),f,g);
        let (x,w)=rows.last();
        assert(w*(f(x)+g(x))==w*f(x)+w*g(x)) by(nonlinear_arith);
    }
}
proof fn on_support<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<rows.len() ==> #[trigger] f(rows[i].0)==g(rows[i].0),
    ensures expectation(rows,f)==expectation(rows,g),
    decreases rows.len(),
{
    if rows.len()>0 {
        let pre=rows.drop_last();let (x,w)=rows.last();
        assert forall|i:int|0<=i<pre.len() implies #[trigger] f(pre[i].0)==g(pre[i].0) by {assert(pre[i]==rows[i]);}
        on_support(pre,f,g);
        assert(rows[rows.len()-1]==(x,w));
        assert(f(x)==g(x));
        assert(w*f(x)==w*g(x));
        assert(expectation(rows,f)==expectation(pre,f)+w*f(x));
        assert(expectation(rows,g)==expectation(pre,g)+w*g(x));
    }
}

impl<Z,S,R,C,T,M,U,A> Local<Z,S,R,C,T,M,U,A>{
    pub open spec fn ready(self,pick:Cases,policy:Policy<M,A>)->bool{
        self.live() && prepared(policy(self.key())) &&
        forall|b:Tape| b.len()==self.arm.width ==> #[trigger]
            fits_case(self.outputs(b).0,self.outputs(b).1,pick(b),policy(self.key()))
    }
    pub open spec fn other_public(self,pick:Cases,o:Offer)->nat{
        expectation(fair(self.arm.width),|b:Tape|residual(self.outputs(b).0,self.outputs(b).1,pick(b),o))
    }
    pub open spec fn private_only(self,b:Tape)->nat{
        let (x,y)=self.outputs(b);
        if x.public==y.public && x.private!=y.private {1nat} else {0nat}
    }
    pub open spec fn private_event(self)->nat{
        expectation(fair(self.arm.width),|b:Tape|self.private_only(b))
    }
    pub proof fn decompose(self,pick:Cases,policy:Policy<M,A>)
        requires self.ready(pick,policy),
        ensures ({
            let o=policy(self.key());let a=self.arm;let raw=fair(a.width);
            &&& a.first_hits(self.setup,self.round,self.prefix,Difference::Public)
                ==header::miss(eligible(raw,pick),Some(o.bytes))+self.other_public(pick,o)
            &&& a.first_hits(self.setup,self.round,self.prefix,Difference::Private)==self.private_event()
        }),
    {
        let a=self.arm;let z=self.setup;let k=self.round;let pre=self.prefix;let raw=fair(a.width);
        let o=policy(self.key());
        let pubhit=|b:Tape|a.seen(z,k+1,pre+b,Difference::Public);
        let privhit=|b:Tape|a.seen(z,k+1,pre+b,Difference::Private);
        let missing=|b:Tape|failed(b,pick,o);
        let other=|b:Tape|residual(self.outputs(b).0,self.outputs(b).1,pick(b),o);
        let private_only=|b:Tape|self.private_only(b);
        fair_support(a.width);
        assert forall|i:int|0<=i<raw.len() implies #[trigger] pubhit(raw[i].0)==missing(raw[i].0)+other(raw[i].0) by {
            let b=raw[i].0; self.observed(b);
            assert(fits_case(self.outputs(b).0,self.outputs(b).1,pick(b),o));
            if let Some(row)=pick(b) {common_ack(row,o);}
        }
        assert forall|i:int|0<=i<raw.len() implies #[trigger] privhit(raw[i].0)==private_only(raw[i].0) by {
            self.observed(raw[i].0);
        }
        on_support(raw,pubhit,|b:Tape|missing(b)+other(b));added(raw,missing,other);
        on_support(raw,privhit,private_only);
        selected_count(raw,pick,o);
        assert(pubhit =~= (|b:Tape| a.seen(z,k+1,pre+b,Difference::Public)));
        assert(privhit =~= (|b:Tape| a.seen(z,k+1,pre+b,Difference::Private)));
        assert(a.first_hits(z,k,pre,Difference::Public)==expectation(raw,pubhit));
        assert(a.first_hits(z,k,pre,Difference::Private)==expectation(raw,privhit));
        assert(self.other_public(pick,o)==expectation(raw,other));
        assert(self.private_event()==expectation(raw,private_only));
    }
    pub proof fn profile_budget(self,pick:Cases,policy:Policy<M,A>)
        requires self.ready(pick,policy), ({
            let o=policy(self.key());
            header::aligned(o.profile,eligible(fair(self.arm.width),pick),o.domain)
        }),
        ensures ({
            let a=self.arm;let o=policy(self.key());
            &&& a.first_hits(self.setup,self.round,self.prefix,Difference::Public)+header::score(o.profile,o.bytes)
                ==header::total(o.profile)+self.other_public(pick,o)
            &&& a.first_hits(self.setup,self.round,self.prefix,Difference::Private)==self.private_event()
            &&& weight(fair(a.width))==finite_oracle::power(2,a.width) && weight(fair(a.width))>0
            &&& forall|b:Bytes| o.domain.permits(Some(b)) ==> #[trigger] header::score(o.profile,b)<=header::score(o.profile,o.bytes)
        }),
    {
        self.decompose(pick,policy);
        fair_support(self.arm.width);
        let o=policy(self.key()); let rows=eligible(fair(self.arm.width),pick);
        assert(prepared(o));
        assert(header::from_profile(o.bins,o.domain,o.profile));
        assert(header::selected(o.bins,Some(o.bytes)));
        header::certify(o.profile,rows,o.domain,o.bins);
        header::profile_mass(o.profile,rows,o.domain,o.bytes);
        assert forall|b:Bytes| o.domain.permits(Some(b)) implies #[trigger] header::score(o.profile,b)<=header::score(o.profile,o.bytes) by {
            assert(header::listed(o.bins,b));
            let i=choose|i:int| 0<=i<o.bins.len() && #[trigger] o.bins[i].bytes@==b;
            let j=choose|j:int| 0<=j<o.bins.len() && #[trigger] o.bins[j].bytes@==o.bytes &&
                forall|k:int| 0<=k<o.bins.len() ==> #[trigger] o.bins[k].weight<=o.bins[j].weight;
            assert(o.bins[i].weight<=o.bins[j].weight);
        }
        header_counts(rows,o.bytes);
        total_matches(o.profile,rows,o.domain);
    }
    // A sufficient observable condition for the residual public mass to vanish.
    pub proof fn aligned_feedback(self,pick:Cases,policy:Policy<M,A>)
        requires self.ready(pick,policy), ({
            let o=policy(self.key());
            header::aligned(o.profile,eligible(fair(self.arm.width),pick),o.domain)
        }), forall|b:Tape| b.len()==self.arm.width ==> ({
            let (x,y)=#[trigger] self.outputs(b);
            match pick(b) {
                None=>x.public==y.public,
                Some(row)=>header::matches(row.source,Some(policy(self.key()).bytes)) ==> x.public.feedback==y.public.feedback,
            }
        }),
        ensures ({
            let o=policy(self.key()); let a=self.arm;
            &&& a.first_hits(self.setup,self.round,self.prefix,Difference::Public)+header::score(o.profile,o.bytes)==header::total(o.profile)
            &&& a.first_hits(self.setup,self.round,self.prefix,Difference::Private)==self.private_event()
        }),
    {
        self.profile_budget(pick,policy);
        let o=policy(self.key());let w=self.arm.width;let raw=fair(w);
        let other=|b:Tape|residual(self.outputs(b).0,self.outputs(b).1,pick(b),o);
        let zero=|_:Tape|0nat;
        fair_support(w);
        assert forall|i:int|0<=i<raw.len() implies #[trigger]other(raw[i].0)==zero(raw[i].0) by {
            let b=raw[i].0; let (x,y)=self.outputs(b);
            if let Some(row)=pick(b) {if header::matches(row.source,Some(o.bytes)) {} else {}}
        }
        on_support(raw,other,zero);
        finite_oracle::constant(raw,zero,0);
        assert(weight(raw)*0nat==0) by(nonlinear_arith);
    }

}
proof fn header_counts(rows:Law<Attempt>,b:Bytes)
    ensures header::miss(rows,Some(b))+header::hit(rows,Some(b))==weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        header_counts(rows.drop_last(),b);
        if header::matches(rows.last().0,Some(b)) {} else {}
    }
}
proof fn total_matches(obs:Seq<Observation>,rows:Law<Attempt>,dom:Domain)
    requires header::aligned(obs,rows,dom),
    ensures header::total(obs)==weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        assert forall|i:int|0<=i<obs.drop_last().len() implies header::describes(#[trigger]obs.drop_last()[i],rows.drop_last()[i],dom)
            by {assert(header::describes(obs[i],rows[i],dom));}
        total_matches(obs.drop_last(),rows.drop_last(),dom);
        let i=rows.len() as int-1;assert(header::describes(obs[i],rows[i],dom));
    }
}
// A finite two-command experiment reaches the addressed cut before its second
// command. Only the continuation's fair block determines its acknowledgement.
pub struct Continuation {
    pub writes:Option<WritePair>,
    pub fallback:(TransferView,TransferView),
    pub feedback:(Bytes,Bytes),
    pub replies:(Seq<PrivateReply>,Seq<PrivateReply>),
}
pub type Table=spec_fn(Tape)->Continuation;
pub type Second=Local<(),bool,bool,Tape,Tape,Bytes,(),()>;

pub open spec fn next_transfer(o:Offer,c:Continuation,left:bool)->TransferView{
    match c.writes {
        Some(row)=>TransferView::Response(o.owner,if left {source_chunk(row.source)}else{peer_chunk(row)}),
        None=>if left {c.fallback.0}else{c.fallback.1},
    }
}
pub open spec fn fixture_world(o:Offer,table:Table,left:bool)->World<bool,Tape,Visible<Bytes>,(),()> {
    |at_cut:bool,_u:(),_a:(),b:Tape|{
        let c=table(b);
        if at_cut {
            (true, Visible{transfer:next_transfer(o,c,left),feedback:if left{c.feedback.0}else{c.feedback.1}},
             if left{c.replies.0}else{c.replies.1})
        } else {
            (true, Visible{transfer:TransferView::Response(o.owner,o.domain.prefix),feedback:Seq::empty()},
             Seq::empty())
        }
    }
}
pub open spec fn second(o:Offer,table:Table,w:nat,p:Tape)->Second {
    let draw=trial_sampling::Sampling{
        initial:|_:()|false,
        draw:|_:(),_i:int,raw:Tape|raw.skip(w as int),
    };
    let strategies=trial_sampling::Strategies{
        env:|h:History<Visible<Bytes>>| if h.len()<2 {Some(((),Seq::empty()))}else{None},
        host:|_:HostHistory<Visible<Bytes>>,_:Bytes|(),
        test:|_:History<Visible<Bytes>>|false,
    };
    Local{setup:(),round:1,prefix:p,arm:Arm{
        left:fixture_world(o,table,true),right:fixture_world(o,table,false),width:w,
        source:draw,game:draw,observer:|_:()|strategies,mask:|_:()| (|_:Tape|false),
    }}
}
proof fn unmasked(b:Tape)
    ensures causal_coin_tree::transform(|_:Tape|false,b)==b,
    decreases b.len(),
{
    if b.len()>0 {unmasked(b.drop_last()); assert(b.drop_last().push(b.last()) =~= b);}
    else {assert(b =~= Seq::<bool>::empty());}
}
pub proof fn reached_second(o:Offer,table:Table,w:nat,p:Tape)
    requires p.len()==w,prepared(o),
        forall|b:Tape| b.len()==w && (#[trigger]table(b)).writes.is_some() ==> admits(table(b).writes.unwrap(),o),
        header::aligned(o.profile,eligible(fair(w),|b:Tape|table(b).writes),o.domain),
    ensures ({
        let l=second(o,table,w,p); let pick=|b:Tape|table(b).writes;
        &&& l.live() && l.past().len()==1
        &&& l.past()[0].public.transfer==TransferView::Response(o.owner,o.domain.prefix)
        &&& l.arm.first_hits((),1,p,Difference::Public)+header::score(o.profile,o.bytes)
            ==header::total(o.profile)+l.other_public(pick,o)
        &&& l.arm.first_hits((),1,p,Difference::Private)==l.private_event()
    }),
{
    let l=second(o,table,w,p);let a=l.arm;
    let empty=Seq::<bool>::empty();
    assert(empty+p =~= p);
    a.new_block((),0,empty,p);
    assert(a.cursor((),0,empty)==Cursor::<bool,bool,Visible<Bytes>>::Matched(false,false,Seq::empty()));
    let h:History<Visible<Bytes>>=seq![Round{
        signal:Seq::empty(),public:Visible{transfer:TransferView::Response(o.owner,o.domain.prefix),feedback:Seq::empty()},
        private:Seq::empty(),
    }];
    assert(a.cursor((),1,p)==Cursor::<bool,bool,Visible<Bytes>>::Matched(true,true,h));
    assert(l.live());
    let pick=|b:Tape|table(b).writes;
    let policy=|_:PublicKey<Bytes,()>|o;
    assert forall|b:Tape| b.len()==w implies #[trigger]
        fits_case(l.outputs(b).0,l.outputs(b).1,pick(b),policy(l.key())) by {
        let raw=p+b;
        unmasked(raw);
        assert(raw.take(2*w as int) =~= raw);
        assert(raw.skip(w as int) =~= b);
        assert(a.pair((),2,raw).tape[1]==(b,b));
        if let Some(row)=table(b).writes { assert(admits(row,o)); }
    }
    l.profile_budget(pick,policy);
}

}
}
