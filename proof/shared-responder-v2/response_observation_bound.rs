//! Public response transfers and addressed private returns on independently stopped schedules.
use crate::Checkpoint;
use crate::response_cut_observer::Cut as Right;
use owned_application::{Checkpoint as RealCheckpoint, response_cut_observer::Cut as Left};
use vstd::prelude::*;
use confined_boundary::client;
#[cfg(verus_keep_ghost)]
use joint_environment::pushforward;

verus! {

pub type Wire = Option<(usize,usize,Seq<u8>)>;
pub type Private = (Option<usize>,Option<(nat,Seq<u8>)>);
pub type View = (Wire,Private);

pub open spec fn public(socket:usize, count:Option<usize>, bytes:Seq<u8>)->Wire {
    match count { Some(n)=>Some((socket,n,bytes)), None=>None }
}
pub open spec fn left<H:RealCheckpoint>(c:Left<H>)->View {
    (public(c.socket,c.count,c.bytes),(c.poll,c.private()))
}
pub open spec fn right<K:Checkpoint>(c:Right<K>)->View {
    (public(c.socket,c.count,c.bytes),(c.poll,c.private()))
}

pub enum End { Agree, Public, Private, Unmatched }

pub open spec fn first(a:Seq<View>,b:Seq<View>)->(nat,End)
    decreases a.len(),
{
    if a.len()==0 && b.len()==0 {(0,End::Agree)}
    else if a.len()==0 || b.len()==0 {(0,End::Unmatched)}
    else if a[0].0!=b[0].0 {(0,End::Public)}
    else if a[0].1!=b[0].1 {(0,End::Private)}
    else {let (i,e)=first(a.skip(1),b.skip(1)); (i+1,e)}
}

pub proof fn first_cut(a:Seq<View>,b:Seq<View>)
    ensures ({
        let (k,e)=first(a,b);
        &&& k<=a.len() && k<=b.len() && a.take(k as int)==b.take(k as int)
        &&& (e==End::Agree)==(a==b)
        &&& e==End::Public ==> k<a.len() && k<b.len() && a[k as int].0!=b[k as int].0
        &&& e==End::Private ==> k<a.len() && k<b.len() && a[k as int].0==b[k as int].0
            && a[k as int].1!=b[k as int].1
        &&& e==End::Unmatched ==> (k==a.len() && k<b.len() || k==b.len() && k<a.len())
    }),
    decreases a.len(),
{
    if a.len()>0 && b.len()>0 && a[0]==b[0] {
        let x=a.skip(1);let y=b.skip(1);
        first_cut(x,y);
        let k=first(x,y).0 as int;
        assert(a.take(k+1) =~= seq![a[0]]+x.take(k));
        assert(b.take(k+1) =~= seq![b[0]]+y.take(k));
        assert(a =~= seq![a[0]]+x);
        assert(b =~= seq![b[0]]+y);
        if k<x.len() {assert(a[k+1]==x[k]);}
        if k<y.len() {assert(b[k+1]==y[k]);}
        if x==y {assert(a==b);}
    } else {
        assert(a.take(0) =~= b.take(0));
        if a.len()==0 && b.len()==0 {assert(a =~= b);}
    }
}

// Only bytes actually returned at the two independent cuts enter this test.
// A correct publication alone cannot force a return on a stopped writer.
pub proof fn header_cut<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(l:Left<H>,r:Right<K>)
    requires l.valid::<C>(),r.valid::<C>(),l.initial_header(),r.initial_header(),
        l.bytes.len()==r.bytes.len(),
    ensures ({
        let a=l.work.unwrap().response().unwrap(); let b=r.work.unwrap().response().unwrap();
        let common=crate::socket_comparison::shared_header(a.ciphertext().len() as u32,b.ciphertext().len() as u32);
        &&& (l.bytes==r.bytes)==(l.bytes.len()<=common)
        &&& l.bytes!=r.bytes ==> a.ciphertext().len()!=b.ciphertext().len()
        &&& l.bytes.len()==4 ==> ((l.bytes==r.bytes)==(a.ciphertext().len()==b.ciphertext().len()))
    }),
{
    l.header_bytes::<C>();r.header_bytes::<C>();
    let a=l.work.unwrap();let b=r.work.unwrap();
    crate::socket_comparison::response_header::<C,H,K>(&a,&b,l.bytes.len() as int);
    crate::socket_comparison::response_at_publication(a.order(),a.response().unwrap(),a.grant().unwrap(),
        b.order(),b.response().unwrap(),b.grant().unwrap());
}

// A committed seat parked after production has no response writer for this order.
// Its true private output need not be read to evaluate the public difference.
pub proof fn waiting_cut<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(l:Left<H>,r:Right<K>,n:usize)
    requires l.valid::<C>(),r.valid::<C>(),l.initial_header(),
        r.work matches Some(w) && w.prepared().is_some(),
        l.socket==r.socket,l.count==Some(n),r.count==Some(n),n<=4,
    ensures l.bytes.len()==n && r.bytes.len()==0,
        (left(l).0!=right(r).0)==(n>0),
        r.poll==Some(r.socket) ==> r.private().is_none(),
{
    l.header_bytes::<C>();
    assert(r.work.unwrap().response().is_none());
    assert(r.writer.is_none() && r.bytes.len()==0);
    if n==0 {assert(l.bytes =~= r.bytes);}
}

pub ghost struct Trial<H:RealCheckpoint,K:Checkpoint> {pub a:owned_application::response_cut_observer::Journal<H>,pub b:crate::response_cut_observer::Journal<K>}
impl<H:RealCheckpoint,K:Checkpoint> Trial<H,K> {
    pub open spec fn lv(self)->Seq<View> {self.a.rows().map(|_i:int,c:Left<H>| left(c))}
    pub open spec fn rv(self)->Seq<View> {self.b.rows().map(|_i:int,c:Right<K>| right(c))}
    pub open spec fn end(self)->End {first(self.lv(),self.rv()).1}
}

pub type Law<X> = Seq<(X,nat)>;
pub open spec fn mass<X>(rows:Law<X>, event:spec_fn(X)->bool)->nat decreases rows.len() {
    if rows.len()==0 {0} else {
        mass(rows.drop_last(),event) + if event(rows.last().0) {rows.last().1} else {0nat}
    }
}

proof fn projected<X,Y>(rows:Law<X>,f:spec_fn(X)->Y,t:spec_fn(Y)->bool)
    ensures mass(pushforward(rows,f),t)==mass(rows,|x:X| t(f(x))),
    decreases rows.len(),
{
    if rows.len()>0 {
        projected(rows.drop_last(),f,t);
        assert(pushforward(rows,f).drop_last() =~= pushforward(rows.drop_last(),f));
    }
}

pub open spec fn charged<H:RealCheckpoint,K:Checkpoint>(rows:Law<Trial<H,K>>,end:End)->nat {
    mass(rows,|p:Trial<H,K>| p.end()==end)
}

proof fn sum<H:RealCheckpoint,K:Checkpoint>(rows:Law<Trial<H,K>>,test:spec_fn(Seq<View>)->bool)
    ensures ({
        let a=mass(rows,|p:Trial<H,K>| test(p.lv()));let b=mass(rows,|p:Trial<H,K>| test(p.rv()));
        let loss=charged(rows,End::Public)+charged(rows,End::Private)+charged(rows,End::Unmatched);
        &&& a<=b+loss && b<=a+loss
        &&& loss+charged(rows,End::Agree)==mass(rows,|_p:Trial<H,K>| true)
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        sum(rows.drop_last(),test);
        let p=rows.last().0;
        first_cut(p.lv(),p.rv());
        match p.end(){End::Agree=>{},End::Public=>{},End::Private=>{},End::Unmatched=>{}}
    }
}

// The projections carry every returned row of each arm up to its supplied cut.
// Application to a release requires the two actual stopped marginal laws.
pub proof fn stopped_mass<H:RealCheckpoint,K:Checkpoint>(rows:Law<Trial<H,K>>,test:spec_fn(Seq<View>)->bool)
    ensures ({
        let a=mass(pushforward(rows,|p:Trial<H,K>| p.lv()),test);
        let b=mass(pushforward(rows,|p:Trial<H,K>| p.rv()),test);
        let loss=charged(rows,End::Public)+charged(rows,End::Private)+charged(rows,End::Unmatched);
        &&& a<=b+loss && b<=a+loss && loss<=mass(rows,|_p:Trial<H,K>|true)
    }),
{
    sum(rows,test);
    let l=|p:Trial<H,K>| p.lv();
    let r=|p:Trial<H,K>| p.rv();
    assert((|p:Trial<H,K>| test(l(p))) =~= (|p:Trial<H,K>| test(p.lv())));
    assert((|p:Trial<H,K>| test(r(p))) =~= (|p:Trial<H,K>| test(p.rv())));
    projected(rows,l,test);
    projected(rows,r,test);
}
}
