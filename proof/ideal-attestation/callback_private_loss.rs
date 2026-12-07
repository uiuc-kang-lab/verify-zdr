include!("causal_round_loss.rs");

pub mod callback_loss {
use super::*;
use causal_coin_tree::{Tape, fair, fair_support};
use public_external::addressed_callback_model::{Receipt, compare};
use round_loss::{Arm, Budget, Cursor};

verus! {

pub type Deliveries = Seq<PrivateReply>;
pub type Hash = spec_fn(Bytes)->[u8;32];

pub open spec fn slot(address:Address, record:Option<Bytes>)->Deliveries {
    match record {
        None => Seq::empty(),
        Some(bytes) => seq![PrivateReply{address,reply:Reply::Record(bytes)}],
    }
}

pub struct Frame {
    pub before:Deliveries, pub after:Deliveries,
}
impl Frame {
    pub open spec fn insert(self, selected:Deliveries)->Deliveries {
        self.before + selected + self.after
    }
}

// Both surrounding slices stay in order. This also distinguishes None from
// a reply carrying the empty byte string, even if another address is present.
pub proof fn cancel_frame(f:Frame, a:Deliveries, b:Deliveries)
    ensures (f.insert(a)==f.insert(b))==(a==b),
{
    if f.insert(a)==f.insert(b) {
        assert(f.insert(a).len()==f.before.len()+a.len()+f.after.len());
        assert(f.insert(b).len()==f.before.len()+b.len()+f.after.len());
        assert(a.len()==b.len());
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==b[i] by {
            let j=f.before.len() as int+i;
            assert(f.insert(a)[j]==a[i] && f.insert(b)[j]==b[i]);
        }
        assert(a =~= b);
    }
}

pub struct Candidate {
    pub left:Receipt, pub right:Receipt, pub lf:Frame, pub rf:Frame,
    pub left_loaded:Bytes, pub right_loaded:Bytes, pub digest:[u8;32],
}
impl Candidate {
    pub open spec fn slots(self)->(Deliveries,Deliveries) {
        let a=self.left.evidence().route;let b=self.right.evidence().route;
        (slot((a.row,a.context),self.left.record()),slot((b.row,b.context),self.right.record()))
    }
    pub open spec fn fits<P>(self,x:Round<P>,y:Round<P>,hash:Hash)->bool {
        let (a,b)=self.slots();
        &&& self.left.valid() && self.right.valid()
        &&& x.private==self.lf.insert(a) && y.private==self.rf.insert(b)
        &&& self.left.evidence().weights==confined_inference::decoder::bf16_weights(self.left_loaded)
        &&& self.right.evidence().weights==confined_inference::decoder::bf16_weights(self.right_loaded)
        &&& hash(self.left_loaded)==self.digest && hash(self.right_loaded)==self.digest
    }
    pub open spec fn aligned(self)->bool {
        let a=self.left.evidence();let b=self.right.evidence();
        &&& a.route==b.route && a.request==b.request && a.capacity==b.capacity && a.shape==b.shape
        &&& (a.word.is_prefix_of(b.word) || b.word.is_prefix_of(a.word))
    }
    pub open spec fn collision(self,hash:Hash)->bool {
        self.left_loaded!=self.right_loaded && hash(self.left_loaded)==hash(self.right_loaded)
    }
    pub proof fn qualified(self)
        requires self.aligned(),self.left.valid(),self.right.valid(),self.left.record().is_some(),
            self.right.record().is_some(),self.left.evidence().weights==self.right.evidence().weights,
        ensures self.slots().0==self.slots().1, self.left.evidence().raw==self.right.evidence().raw,
    {
        if self.left.evidence().word.is_prefix_of(self.right.evidence().word) {
            compare(&self.left,&self.right);
        } else {
            compare(&self.right,&self.left);
        }
    }
}

// The original owned artifact loader supplies the digest relation. A run
// still has to identify the bytes passed into each actual model invocation.
pub struct Loaded<L:confined_boundary::artifact_loader::Primitives> {
    artifact:confined_boundary::artifact_loader::Authenticated<L::Buffer>,
}
impl<L:confined_boundary::artifact_loader::Primitives> Loaded<L> {
    pub closed spec fn bytes(&self)->Bytes {self.artifact.contents()}
    pub closed spec fn digest(&self)->[u8;32] {self.artifact.expected_digest()}
    pub open spec fn valid(&self)->bool {L::hash_model(self.bytes())==self.digest()}
    pub fn load(loader:&mut L,expected:usize,maximum:usize,digest:&[u8;32])
        ->(r:Result<Self,confined_boundary::artifact_loader::Error<L::Error>>)
        ensures r matches Ok(x) ==> x.valid() && x.digest()==*digest &&
            x.bytes().len()==expected && final(loader).received()==old(loader).received()+x.bytes() && final(loader).eof(),
    {
        let artifact=confined_boundary::artifact_loader::load(loader,expected,maximum,digest)?;
        Ok(Loaded{artifact})
    }
    pub fn model_bytes(&self)->(r:&[u8]) ensures r@==self.bytes(), {self.artifact.bytes()}
}
pub proof fn from_loads<L:confined_boundary::artifact_loader::Primitives,P>(
    x:Round<P>,y:Round<P>,c:Candidate,left:&Loaded<L>,right:&Loaded<L>)
    requires left.valid(),right.valid(),left.digest()==right.digest(),c.digest==left.digest(),
        c.left_loaded==left.bytes(),c.right_loaded==right.bytes(),
        c.left.valid(),c.right.valid(),c.left.evidence().weights==confined_inference::decoder::bf16_weights(left.bytes()),
        c.right.evidence().weights==confined_inference::decoder::bf16_weights(right.bytes()),
        x.private==c.lf.insert(c.slots().0),y.private==c.rf.insert(c.slots().1),
    ensures c.fits(x,y,|s:Bytes|L::hash_model(s)),
        classify(x,y,Some(c))==Some(Class::Collision) ==>
            confined_producer::checkpoint_port::collision::<L>(left.bytes(),right.bytes()),
{
    let hash=|s:Bytes|L::hash_model(s);
    assert(c.fits(x,y,hash));
    classify_row(x,y,Some(c),hash);
}

pub enum Class {
    LeftWithheld, RightWithheld, Collision, DifferentQualified, OtherPrivate,
}
pub type Cases=spec_fn(Tape)->Option<Candidate>;

// On unmatched surrounding deliveries the complete private lists decide the
// residual. Surroundings can mask a selected-slot mismatch, so falsely
// charging every mismatched frame would lose exactness.
pub open spec fn classify<P>(x:Round<P>,y:Round<P>,candidate:Option<Candidate>)->Option<Class> {
    if x.public!=y.public {None} else {match candidate {
        Some(c) if c.lf==c.rf => {
            let (a,b)=c.slots();
            if a==b {None}
            else if c.left.record().is_none() {Some(Class::LeftWithheld)}
            else if c.right.record().is_none() {Some(Class::RightWithheld)}
            else if c.aligned() {Some(Class::Collision)}
            else {Some(Class::DifferentQualified)}
        },
        _ => if x.private!=y.private {Some(Class::OtherPrivate)} else {None},
    }}
}

pub proof fn classify_row<P>(x:Round<P>,y:Round<P>,candidate:Option<Candidate>,hash:Hash)
    requires candidate matches Some(c) ==> c.fits(x,y,hash),
    ensures classify(x,y,candidate).is_some()==(x.public==y.public && x.private!=y.private),
        classify(x,y,candidate)==Some(Class::Collision) ==> ({
            let c=candidate.unwrap(); c.aligned() && c.collision(hash) &&
            c.left.record().is_some() && c.right.record().is_some() && c.left.record()!=c.right.record()
        }),
        classify(x,y,candidate)==Some(Class::DifferentQualified) ==> ({
            let c=candidate.unwrap(); !c.aligned() && c.left.record().is_some() && c.right.record().is_some()
                && c.slots().0!=c.slots().1
        }),
        classify(x,y,candidate)==Some(Class::LeftWithheld) ==> ({
            let c=candidate.unwrap(); c.left.evidence().missing && c.right.record().is_some()
        }),
        classify(x,y,candidate)==Some(Class::RightWithheld) ==> ({
            let c=candidate.unwrap(); c.right.evidence().missing && c.left.record().is_some()
        }),
{
    if x.public==y.public {
        if let Some(c)=candidate {
            if c.lf==c.rf {
                let (a,b)=c.slots();
                cancel_frame(c.lf,a,b);
                if a!=b && c.left.record().is_some() && c.right.record().is_some() && c.aligned() {
                    if c.left.evidence().weights==c.right.evidence().weights {c.qualified();}
                }
            }
        }
    }
}

#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Local<Z,S,R,C,T,P,U,A> {
    pub arm:Arm<Z,S,R,C,T,P,U,A>,pub z:Z,pub k:nat,pub past:Tape,
}
impl<Z,S,R,C,T,P,U,A> Local<Z,S,R,C,T,P,U,A> {
    pub open spec fn active(self)->bool {
        self.past.len()==self.k*self.arm.width && self.arm.live(self.z,self.k,self.past)
    }
    pub open spec fn outputs(self,b:Tape)->(Round<P>,Round<P>){
        let a=self.arm;let cur=a.cursor(self.z,self.k,self.past);
        let h=cur->Matched_2;let obs=(a.observer)(self.z);let cmd=(obs.env)(h).unwrap();
        let coin=a.pair(self.z,self.k+1,self.past+b).tape[self.k as int];
        (advance(a.left,obs.host,cur->Matched_0,h,cmd,coin.0).1,
         advance(a.right,obs.host,cur->Matched_1,h,cmd,coin.1).1)
    }
    pub open spec fn valid(self,cases:Cases,hash:Hash)->bool {
        forall|b:Tape| b.len()==self.arm.width ==> ({
            let (x,y)=self.outputs(b);
            #[trigger] cases(b) matches Some(c) ==> c.fits(x,y,hash)
        })
    }
    pub open spec fn cause(self,b:Tape,cases:Cases)->Option<Class> {
        let (x,y)=self.outputs(b); classify(x,y,cases(b))
    }
    pub open spec fn mass(self,cases:Cases,class:Class)->nat {
        expectation(fair(self.arm.width),|b:Tape| if self.cause(b,cases)==Some(class){1nat}else{0nat})
    }
    pub open spec fn total(self,cases:Cases)->nat {
        self.mass(cases,Class::LeftWithheld)+self.mass(cases,Class::RightWithheld)
        +self.mass(cases,Class::Collision)+self.mass(cases,Class::DifferentQualified)
        +self.mass(cases,Class::OtherPrivate)
    }

    pub proof fn one(self,b:Tape,cases:Cases,hash:Hash)
        requires self.active(),b.len()==self.arm.width,self.valid(cases,hash),
        ensures self.arm.seen(self.z,self.k+1,self.past+b,Difference::Private)==
            (if self.cause(b,cases).is_some(){1nat}else{0nat}),
    {
        let (x,y)=self.outputs(b);
        if let Some(c)=cases(b){assert(c.fits(x,y,hash));}
        classify_row(x,y,cases(b),hash);
        self.arm.new_block(self.z,self.k,self.past,b);
        match self.arm.cursor(self.z,self.k,self.past) {
            Cursor::Matched(_,_,h)=>{assert(((self.arm.observer)(self.z).env)(h).is_some());},
            _=>{},
        }
    }
    pub proof fn local_budget(self,cases:Cases,hash:Hash)
        requires self.active(),self.valid(cases,hash),
        ensures self.arm.first_hits(self.z,self.k,self.past,Difference::Private)==self.total(cases),
    {
        let rows=fair(self.arm.width); fair_support(self.arm.width);
        let hit=|b:Tape|self.arm.seen(self.z,self.k+1,self.past+b,Difference::Private);
        let cause=|b:Tape|self.cause(b,cases);
        assert forall|i:int|0<=i<rows.len() implies #[trigger] hit(rows[i].0)==(if cause(rows[i].0).is_some(){1nat}else{0nat}) by {
            self.one(rows[i].0,cases,hash);
        }
        sum_rows(rows,hit,cause);
        assert(self.arm.first_hits(self.z,self.k,self.past,Difference::Private)==expectation(rows,hit));
        assert forall|class:Class| #[trigger] self.mass(cases,class)==bin(rows,cause,class) by {
            assert((|b:Tape| if cause(b)==Some(class){1nat}else{0nat}) =~=
                (|b:Tape| if self.cause(b,cases)==Some(class){1nat}else{0nat}));
        }
        assert(self.mass(cases,Class::LeftWithheld)==bin(rows,cause,Class::LeftWithheld));
        assert(self.mass(cases,Class::RightWithheld)==bin(rows,cause,Class::RightWithheld));
        assert(self.mass(cases,Class::Collision)==bin(rows,cause,Class::Collision));
        assert(self.mass(cases,Class::DifferentQualified)==bin(rows,cause,Class::DifferentQualified));
        assert(self.mass(cases,Class::OtherPrivate)==bin(rows,cause,Class::OtherPrivate));
    }
}

pub open spec fn bin(rows:Law<Tape>,cause:spec_fn(Tape)->Option<Class>,class:Class)->nat {
    expectation(rows,|b:Tape| if cause(b)==Some(class){1nat}else{0nat})
}
proof fn sum_rows(rows:Law<Tape>,hit:spec_fn(Tape)->nat,cause:spec_fn(Tape)->Option<Class>)
    requires forall|i:int| 0<=i<rows.len() ==> #[trigger] hit(rows[i].0)==(if cause(rows[i].0).is_some(){1nat}else{0nat}),
    ensures expectation(rows,hit)==bin(rows,cause,Class::LeftWithheld)+bin(rows,cause,Class::RightWithheld)
            +bin(rows,cause,Class::Collision)+bin(rows,cause,Class::DifferentQualified)+bin(rows,cause,Class::OtherPrivate),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last(); let (b,w)=rows.last();
        assert forall|i:int|0<=i<p.len() implies #[trigger] hit(p[i].0)==(if cause(p[i].0).is_some(){1nat}else{0nat}) by {
            assert(p[i]==rows[i]);
        }
        sum_rows(p,hit,cause);
        assert(rows[rows.len()-1]==(b,w)); assert(hit(b)==(if cause(b).is_some(){1nat}else{0nat}));
        match cause(b) {
            None=>{},Some(Class::LeftWithheld)=>{},Some(Class::RightWithheld)=>{},Some(Class::Collision)=>{},
            Some(Class::DifferentQualified)=>{},Some(Class::OtherPrivate)=>{},
        }
    }
}

proof fn equal_integrals<X>(rows:Law<X>,left:spec_fn(X)->nat,right:spec_fn(X)->nat)
    requires forall|i:int| 0<=i<rows.len() ==> #[trigger] left(rows[i].0)==right(rows[i].0),
    ensures expectation(rows,left)==expectation(rows,right),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let (b,w)=rows.last();
        assert forall|i:int| 0<=i<p.len() implies #[trigger] left(p[i].0)==right(p[i].0) by {assert(p[i]==rows[i]);}
        equal_integrals(p,left,right);
        assert(rows[rows.len()-1]==(b,w));assert(left(b)==right(b));
    }
}

pub type Schedule<Z>=spec_fn(Z,nat,Tape)->Cases;
pub open spec fn budget<Z,S,R,C,T,P,U,A>(arm:Arm<Z,S,R,C,T,P,U,A>,schedule:Schedule<Z>,public:Budget<Z>)->Budget<Z> {
    |z:Z,k:nat,p:Tape,d:Difference| if d==Difference::Private {
        Local{arm,z,k,past:p}.total(schedule(z,k,p))
    }else{public(z,k,p,d)}
}
pub proof fn finite<Z,S,R,C,T,P,U,A>(arm:Arm<Z,S,R,C,T,P,U,A>,z:Z,n:nat,schedule:Schedule<Z>,hash:Hash,public:Budget<Z>)
    requires forall|k:nat,p:Tape| k<n && #[trigger] (Local{arm,z,k,past:p}).active()
        ==> (Local{arm,z,k,past:p}).valid(schedule(z,k,p),hash),
    ensures ({
        let bound=budget(arm,schedule,public);
        &&& arm.covers(bound,z,n,Difference::Private)
        &&& expectation(fair(n*arm.width),|b:Tape| if cause(arm.left,arm.right,arm.pair(z,n,b))==Some(Difference::Private){1nat}else{0nat})
            ==expectation(fair(n*arm.width),|b:Tape|arm.seen(z,n,b,Difference::Private))
        &&& expectation(fair(n*arm.width),|b:Tape|arm.seen(z,n,b,Difference::Private))
            <=arm.cap(bound,z,n,Difference::Private)
    }),
{
    let bound=budget(arm,schedule,public);
    assert forall|k:nat,p:Tape| k<n && p.len()==k*arm.width && arm.live(z,k,p)
        implies #[trigger] arm.first_hits(z,k,p,Difference::Private)<=bound(z,k,p,Difference::Private) by {
        let local=Local{arm,z,k,past:p}; assert(local.active()); assert(local.valid(schedule(z,k,p),hash));
        local.local_budget(schedule(z,k,p),hash);
    }
    arm.class_bound(bound,z,n,Difference::Private);
    let raw=fair(n*arm.width);fair_support(n*arm.width);
    let joint=|b:Tape|if cause(arm.left,arm.right,arm.pair(z,n,b))==Some(Difference::Private){1nat}else{0nat};
    let seen=|b:Tape|arm.seen(z,n,b,Difference::Private);
    assert forall|i:int|0<=i<raw.len() implies #[trigger] joint(raw[i].0)==seen(raw[i].0) by {
        arm.new_block(z,n,raw[i].0,Seq::new(arm.width,|_:int|false));
    }
    equal_integrals(raw,joint,seen);
}

// A specialization with no comparison of qualified response bytes on its
// right-hand side. Coincident public differences keep their prior priority.
pub open spec fn comparable<P>(x:Round<P>,y:Round<P>,candidate:Option<Candidate>)->bool {
    x.public==y.public ==> match candidate {
        None=>x.private==y.private,
        Some(c)=>c.lf==c.rf && (c.left.record().is_some() && c.right.record().is_some()
            ==> c.aligned() && c.left.evidence().weights==c.right.evidence().weights),
    }
}
pub open spec fn late<P>(x:Round<P>,y:Round<P>,candidate:Option<Candidate>)->nat {
    if x.public==y.public && (candidate matches Some(c) && c.left.evidence().missing!=c.right.evidence().missing)
        {1}else{0}
}
pub proof fn availability_row<P>(x:Round<P>,y:Round<P>,candidate:Option<Candidate>,hash:Hash)
    requires candidate matches Some(c) ==> c.fits(x,y,hash),comparable(x,y,candidate),
    ensures (if classify(x,y,candidate).is_some(){1nat}else{0nat})==late(x,y,candidate),
{
    classify_row(x,y,candidate,hash);
    if let Some(c)=candidate {
        if x.public==y.public && c.left.record().is_some() && c.right.record().is_some() {c.qualified();}
    }
}
impl<Z,S,R,C,T,P,U,A> Local<Z,S,R,C,T,P,U,A> {
    pub open spec fn comparable(self,cases:Cases)->bool {
        forall|b:Tape| b.len()==self.arm.width ==> ({
            let (x,y)=self.outputs(b);comparable(x,y,#[trigger] cases(b))
        })
    }
    pub open spec fn unilateral(self,cases:Cases)->nat {
        expectation(fair(self.arm.width),|b:Tape|{let (x,y)=self.outputs(b);late(x,y,cases(b))})
    }
    pub proof fn availability(self,cases:Cases,hash:Hash)
        requires self.active(),self.valid(cases,hash),self.comparable(cases),
        ensures self.arm.first_hits(self.z,self.k,self.past,Difference::Private)==self.unilateral(cases),
    {
        let rows=fair(self.arm.width);fair_support(self.arm.width);
        let event=|b:Tape|self.arm.seen(self.z,self.k+1,self.past+b,Difference::Private);
        let timing=|b:Tape|{let (x,y)=self.outputs(b);late(x,y,cases(b))};
        assert forall|i:int| 0<=i<rows.len() implies #[trigger] event(rows[i].0)==timing(rows[i].0) by {
            let b=rows[i].0;let (x,y)=self.outputs(b);
            if let Some(c)=cases(b){assert(c.fits(x,y,hash));}
            assert(comparable(x,y,cases(b)));
            self.one(b,cases,hash);availability_row(x,y,cases(b),hash);
        }
        equal_integrals(rows,event,timing);
        assert(self.arm.first_hits(self.z,self.k,self.past,Difference::Private)==expectation(rows,event));
    }
}
pub open spec fn availability_budget<Z,S,R,C,T,P,U,A>(arm:Arm<Z,S,R,C,T,P,U,A>,schedule:Schedule<Z>,public:Budget<Z>)->Budget<Z> {
    |z:Z,k:nat,p:Tape,d:Difference| if d==Difference::Private {
        Local{arm,z,k,past:p}.unilateral(schedule(z,k,p))
    }else{public(z,k,p,d)}
}
pub proof fn availability_horizon<Z,S,R,C,T,P,U,A>(
    arm:Arm<Z,S,R,C,T,P,U,A>,z:Z,n:nat,schedule:Schedule<Z>,hash:Hash,public:Budget<Z>)
    requires forall|k:nat,p:Tape| k<n && #[trigger] (Local{arm,z,k,past:p}).active() ==> ({
        let local=Local{arm,z,k,past:p};local.valid(schedule(z,k,p),hash) && local.comparable(schedule(z,k,p))
    }),
    ensures ({
        let bound=availability_budget(arm,schedule,public);
        &&& arm.covers(bound,z,n,Difference::Private)
        &&& expectation(fair(n*arm.width),|b:Tape| if cause(arm.left,arm.right,arm.pair(z,n,b))==Some(Difference::Private){1nat}else{0nat})
            <=arm.cap(bound,z,n,Difference::Private)
    }),
{
    let bound=availability_budget(arm,schedule,public);
    finite(arm,z,n,schedule,hash,public);
    assert forall|k:nat,p:Tape| k<n && p.len()==k*arm.width && arm.live(z,k,p)
        implies #[trigger] arm.first_hits(z,k,p,Difference::Private)<=bound(z,k,p,Difference::Private) by {
        let local=Local{arm,z,k,past:p}; assert(local.active());assert(local.valid(schedule(z,k,p),hash));
        local.availability(schedule(z,k,p),hash);
    }
    arm.class_bound(bound,z,n,Difference::Private);
}

// An explicit addressed empty record remains a private event in the presence
// of other clients' traffic. Both missing adds nothing to either side.
pub proof fn missing_example(f:Frame,owner:Address)
    ensures f.insert(slot(owner,None))==f.before+f.after,
        f.insert(slot(owner,Some(Seq::empty())))!=f.insert(slot(owner,None)),
        f.insert(slot(owner,Some(Seq::empty()))).len()==f.before.len()+f.after.len()+1,
{
    cancel_frame(f,slot(owner,None),slot(owner,Some(Seq::empty())));
}
}
}
