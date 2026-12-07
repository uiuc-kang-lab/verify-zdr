//! Returned, private-only cuts of two independently scheduled recipients.
use super::*;
use joint_environment::{self as env,PrivateReply,Reply};
#[cfg(verus_keep_ghost)] use joint_environment::joint_routing as route;

verus! {
pub struct Output {pub address:(usize,usize),pub socket:usize,pub home:nat,pub bytes:Seq<u8>}
pub struct Turn { left:Option<Output>,right:LegacyStep,old_address:Option<Grant>,v2_called:bool,old_scheduled:bool }
impl Turn{
    pub closed spec fn v2(&self)->Option<Output>{self.left}
    pub closed spec fn original(&self)->LegacyStep{self.right}
    pub closed spec fn recipient(&self)->Option<Grant>{self.old_address}
    pub closed spec fn activations(&self)->(bool,bool){(self.v2_called,self.old_scheduled)}
    pub open spec fn left_row(&self)->Seq<PrivateReply>{match self.v2(){Some(v)=>seq![PrivateReply{address:v.address,reply:Reply::Record(v.bytes)}],None=>Seq::empty()}}
    pub open spec fn right_row(&self,authorized:bool)->Seq<PrivateReply>{if authorized{self.original().authorized}else{self.original().observed}}
    pub open spec fn ready(&self,authorized:bool)->bool{
        self.original().returned.is_some() && (!authorized || self.original().phase!=Some(Phase::ValidatedOnly))
    }
    pub open spec fn certified(&self)->bool{
        let o=self.original();let g=self.recipient();
        &&& !self.activations().0 ==> self.v2().is_none()
        &&& !self.activations().1 ==> o==quiet()
        &&& o.returned.is_some() ==> g.is_some() && o.observed==answer(g.unwrap(),o.returned.unwrap().record@)
        &&& o.returned.is_none() ==> o.observed.len()==0 && o.authorized.len()==0
        &&& (o.returned.is_some() ==> if o.phase==Some(Phase::ValidatedOnly){o.authorized.len()==0}else{o.authorized==o.observed && o.phase==Some(Phase::Completed)})
    }
    pub open spec fn risk(&self,authorized:bool)->bool{
        self.v2().is_some()!=self.ready(authorized) || (self.v2().is_some() && self.ready(authorized) &&
            (self.v2().unwrap().address!=self.recipient().unwrap().address() || self.v2().unwrap().bytes!=self.original().returned.unwrap().record@))
    }
    pub proof fn discrepancy(&self,authorized:bool)
        requires self.certified(),ensures (self.left_row()!=self.right_row(authorized))==self.risk(authorized),
    {
        if self.ready(authorized){
            let r=self.original().returned.unwrap();assert(self.right_row(authorized)==answer(self.recipient().unwrap(),r.record@));
        }else{assert(self.right_row(authorized).len()==0);assert(self.right_row(authorized) =~= Seq::empty());}
        if self.v2().is_some() && self.ready(authorized){
            let l=self.left_row();let r=self.right_row(authorized);
            assert((l==r)==(l[0]==r[0])) by{if l[0]==r[0]{assert(l =~= r);}}
        }
    }
}
pub struct ReturnedCuts{rows:Ghost<Seq<Turn>>}
impl ReturnedCuts{
    pub closed spec fn rows(&self)->Seq<Turn>{self.rows@}
    pub open spec fn valid(&self)->bool{forall|i:int| 0<=i<self.rows().len() ==> (#[trigger] self.rows()[i]).certified()}
    pub fn new()->(s:Self) ensures s.rows().len()==0,s.valid(),{Self{rows:Ghost(Seq::empty())}}
    pub fn activate<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
        G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(&mut self,
        app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,s:usize,origin:&mut Original<'b>,ledger:&mut Ledger<'b,G,P,D,X,A>,
        do_v2:bool,do_old:bool)->(out:(Option<PrivateResponse>,Ghost<Turn>,Ghost<Option<PrivateResult<H>>>)) where G::Reply:SecondReply,
        requires old(self).valid(),old(app).valid(),old(ledger).valid(),
        ensures final(app).valid(),final(ledger).valid(),final(self).valid(),final(self).rows()==old(self).rows().push(out.1@),
            out.1@.certified() && out.1@.activations()==(do_v2,do_old) && out.1@.recipient()==old(origin).grant(),out.0==out.1@.original().returned,
            out.1@.original().authorized==completion_delta(old(ledger).log(),final(ledger).log()),
            !do_old ==> *final(origin)==*old(origin) && *final(ledger)==*old(ledger), !do_v2 ==> *final(app)==*old(app),
            final(app).log()==old(app).log(),out.0.is_none() ==> *final(origin)==*old(origin),
            out.1@.v2().is_some()==(do_v2 && s<old(app).seats().len() && (old(app).seats()[s as int].account() matches owned_application::Account::Active(w)
                && w.receipt_write() matches Some(wr) && wr.part()==Part::Done)),
            out.1@.original().returned.is_some()==(do_old && (old(origin).account() matches Some(a) && a.phase()==Phase::Submitted && a.body().len()<=61440 &&
                old(ledger).base().matches(a.grant()) && old(ledger).base().view().at(a.grant().seat()).released())),
            out.2@.is_some()==out.1@.v2().is_some(),
            out.1@.v2() matches Some(v) ==> ({let b=old(app).seats()[s as int];let p=b.port();let t=final(app).seats()[s as int].port();
                &&& v.socket==s && v.home==p.socket() && p.owners(&t) && v.bytes==t.values().last()
                &&& out.2@.unwrap().valid::<C>() && out.2@.unwrap().receipt().cut().is_prefix_of(final(app).log())
                &&& v.address==(out.2@.unwrap().order().ep().attempt,out.2@.unwrap().order().ep().context) && v.bytes==out.2@.unwrap().response().produced().bytes()}),
    {
        let (response,legacy)=if do_old{origin.poll(ledger)}else{(None,Ghost(quiet()))};
        let value=if do_v2{app.complete(s).1}else{Ghost(None)};
        let ghost actual=match value@{Some(v)=>{let o=v.order();Some(Output{address:(o.ep().attempt,o.ep().context),socket:o.socket(),home:o.home(),bytes:v.response().produced().bytes()})},None=>None};
        let ghost turn=Turn{left:actual,right:legacy@,old_address:origin.grant(),v2_called:do_v2,old_scheduled:do_old};
        proof{
            assert(turn.certified());let prior=self.rows();self.rows=Ghost(prior.push(turn));
            assert forall|i:int| 0<=i<self.rows().len() implies (#[trigger] self.rows()[i]).certified() by {if i<prior.len(){assert(self.rows()[i]==prior[i]);}}
        }
        (response,Ghost(turn),value)
    }
}
}

verus! {
/// Replay a fixed returned schedule. The environment can stop after any observed result.
/// The full states, delays, and public events of the deployed samplers are outside this projection.
pub open spec fn column(rows:Seq<Turn>,v2:bool,authorized:bool)->env::World<nat,(),(),(),()>{
    |i:nat,_:(),_:(),_:()| if i<rows.len(){
        let t=rows[i as int];(i+1,(),if v2{t.left_row()}else{t.right_row(authorized)})
    }else{(i,(),Seq::empty())}
}
pub open spec fn related()->route::Rel<nat,nat,()>{|l:nat,r:nat,_:env::History<()>|l==r}
pub open spec fn coins()->route::Coins<(),()>{|_:(),_:()|true}
pub open spec fn failure(rows:Seq<Turn>,authorized:bool)->route::Risk<nat,nat,(),(),(),(),()>{
    |i:nat,j:nat,_:env::History<()>,_:(),_:(),_:(),_:()|i==j && i<rows.len() && rows[i as int].risk(authorized)
}
impl ReturnedCuts{
    pub proof fn refines(&self,authorized:bool)
        requires self.valid(),ensures route::refines(column(self.rows(),true,authorized),column(self.rows(),false,authorized),related(),coins(),failure(self.rows(),authorized)),
    {
        let rows=self.rows();let l=column(rows,true,authorized);let r=column(rows,false,authorized);let bad=failure(rows,authorized);
        assert forall|i:nat,j:nat,h:env::History<()>,u:(),signal:env::Bytes,a:(),c:(),t:()|
            #[trigger] route::step_ok(l,r,related(),coins(),bad,i,j,h,u,signal,a,c,t) by{
            if i==j && i<rows.len(){assert(rows[i as int].certified());rows[i as int].discrepancy(authorized);}
        }
    }
    pub proof fn first_difference(&self,authorized:bool,e:env::Env<(),()>,host:env::Host<(),()>,h:env::History<()>,
        i:nat,left:Seq<()>,right:Seq<()>)
        requires self.valid(),left.len()==right.len(),i+left.len()<=self.rows().len(),
        ensures ({let l=column(self.rows(),true,authorized);let r=column(self.rows(),false,authorized);let b=failure(self.rows(),authorized);
            &&& env::first(l,r,e,host,i,i,h,left,right).is_none()==(env::run(l,e,host,i,h,left)==env::run(r,e,host,i,h,right))
            &&& (env::first(l,r,e,host,i,i,h,left,right)==Some(env::Difference::Private)) ==> route::encountered(l,r,e,host,b,i,i,h,left,right)
        }),
    {
        let l=column(self.rows(),true,authorized);let r=column(self.rows(),false,authorized);
        self.refines(authorized);
        env::exact_first(l,r,e,host,i,i,h,left,right);
        route::private_requires_local_failure(l,r,e,host,related(),coins(),failure(self.rows(),authorized),i,i,h,left,right);
    }
}
}
