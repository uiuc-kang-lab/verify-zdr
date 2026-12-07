//! An observer can continue only along an explicitly executed and returned source schedule.
use super::{Host,RawWrite,Return};
use vstd::prelude::*;
use application_scheduler::{SecondReply,PrivateResponse,application_lane::Digest,
    flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection},
    private_ports::ideal_port_events::Ledger};
use independent_private::{Original,rounds::{ReturnedCuts,Turn}};
use ideal_port_boundary::{composition::Handler as IdealHandler,noise_nk::Primitives as Noise};
use owned_application::{Sessions,Checkpoint,borrowed_ideal_receipt::late_private_port::Deferred};
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use joint_environment::{self as env,PrivateReply};

verus! {
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct Command{pub wire_v2:bool,pub wire_old:bool,pub private_v2:bool,pub private_old:bool}
pub struct Returned{pub v2:Option<Return>,pub old:Option<Return>,pub record:Option<PrivateResponse>,pub client:bool}
pub enum WriteClass{Count(usize),Interrupted,Failed}
pub enum Visible{Write(usize,usize,WriteClass,Seq<u8>),Flush(usize,bool)}
pub type Public=Option<Visible>;
pub type PublicChoice=(Option<usize>,Option<usize>);
pub type PrivateChoice=(Option<usize>,Option<Option<(usize,usize)>>);
pub open spec fn visible(r:Option<Return>)->Public{
    match r{None=>None,Some(Return::Flush{address,raw})=>Some(Visible::Flush(address,raw.is_ok())),
        Some(Return::Write{address,offered,raw,bytes})=>Some(Visible::Write(address,offered,match raw{
            RawWrite::Bytes(k)=>WriteClass::Count(k),RawWrite::Error(e) if e==4=>WriteClass::Interrupted,_=>WriteClass::Failed},bytes@))}
}
pub struct Row{a:Option<Return>,b:Option<Return>,delivery:Turn,requested:Command,socket:usize}
impl Row{
    pub closed spec fn v2(&self)->Option<Return>{self.a}
    pub closed spec fn original(&self)->Option<Return>{self.b}
    pub closed spec fn delivery(&self)->Turn{self.delivery}
    pub closed spec fn args(&self)->(Command,usize){(self.requested,self.socket)}
    /// Both sides use the supplied public stream label; the original ledger routes internally.
    pub open spec fn public_choice(&self)->PublicChoice{let (c,s)=self.args();(if c.wire_v2{Some(s)}else{None},if c.wire_old{Some(s)}else{None})}
    pub open spec fn private_choice(&self)->PrivateChoice{let (c,s)=self.args();let d=self.delivery();
        (if c.private_v2{Some(s)}else{None},if c.private_old{Some(match d.recipient(){Some(g)=>Some(g.address()),None=>None})}else{None})}
    pub open spec fn certified(&self)->bool{
        let (c,s)=self.args();let d=self.delivery();
        &&& d.certified() && d.activations()==(c.private_v2,c.private_old)
        &&& d.v2() matches Some(v) ==> v.socket==s
        &&& !c.wire_v2 ==> self.v2().is_none()
        &&& !c.wire_old ==> self.original().is_none()
        &&& self.v2() matches Some(r) ==> match r{Return::Write{address,..}|Return::Flush{address,..}=>address==s}
        &&& self.original() matches Some(r) ==> match r{Return::Write{address,..}|Return::Flush{address,..}=>address==s}
    }
    pub open spec fn published(&self,left:bool)->Public{visible(if left{self.v2()}else{self.original()})}
    pub open spec fn private(&self,left:bool,authorized:bool)->Seq<PrivateReply>{if left{self.delivery().left_row()}else{self.delivery().right_row(authorized)}}
}
pub struct Cuts{private:ReturnedCuts,log:Ghost<Seq<Row>>}
impl Cuts{
    pub closed spec fn rows(&self)->Seq<Row>{self.log@}
    pub closed spec fn private(&self)->ReturnedCuts{self.private}
    pub open spec fn valid(&self)->bool{
        &&& self.private().valid() && self.rows().len()==self.private().rows().len()
        &&& forall|i:int| 0<=i<self.rows().len() ==> (#[trigger] self.rows()[i]).certified() && self.rows()[i].delivery()==self.private().rows()[i]
    }
    pub fn new()->(r:Self) ensures r.valid(),r.rows().len()==0,{Self{private:ReturnedCuts::new(),log:Ghost(Seq::empty())}}
    pub fn step<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
        G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler,V:Host,O:Host>(
        &mut self,app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,socket:usize,v2_host:&mut V,
        origin:&mut Original<'b>,ledger:&mut Ledger<'b,G,P,D,X,A>,wire:usize,old_host:&mut O,cmd:Command)->(out:Returned)
        where G::Reply:SecondReply,requires old(self).valid(),old(app).valid(),old(ledger).valid(),
        ensures final(self).valid(),final(app).valid(),final(ledger).valid(),
            ({ let row=final(self).rows().last();let d=row.delivery();
                &&& final(self).rows()==old(self).rows().push(row) && row.args()==(cmd,socket)
                &&& row.v2()==out.v2 && row.original()==out.old && out.record==d.original().returned && out.client==d.v2().is_some()
                &&& d.recipient()==old(origin).grant() && d.activations()==(cmd.private_v2,cmd.private_old)
                &&& d.original().authorized==joint_port_delivery::completion_delta(old(ledger).log(),final(ledger).log()) && final(app).log()==old(app).log()
                &&& out.record.is_none() ==> *final(origin)==*old(origin)
                &&& cmd.wire_v2 ==> super::observed(*old(v2_host),*final(v2_host),socket,old(app).receipt_window(socket),out.v2)
                &&& cmd.wire_old ==> super::observed(*old(old_host),*final(old_host),socket,super::original_window(*old(ledger),wire),out.old)
                &&& (!cmd.wire_v2 ==> *final(v2_host)==*old(v2_host)) && (!cmd.wire_old ==> *final(old_host)==*old(old_host))
                &&& (!cmd.wire_v2 && !cmd.private_v2 ==> *final(app)==*old(app))
                &&& (!cmd.private_old ==> *final(origin)==*old(origin)) && (!cmd.wire_old && !cmd.private_old ==> *final(ledger)==*old(ledger))
            }),
    {
        let a=if cmd.wire_v2{super::v2(app,socket,v2_host)}else{None};
        let b=if cmd.wire_old{super::original(ledger,wire,socket,old_host)}else{None};
        let (record,Ghost(d),_witness,client)=self.private.activate_with_status(app,socket,origin,ledger,cmd.private_v2,cmd.private_old);
        let ghost row=Row{a,b,delivery:d,requested:cmd,socket};
        proof{assert(row.certified());let history=self.rows();self.log=Ghost(history.push(row));
            assert forall|i:int| 0<=i<self.rows().len() implies (#[trigger] self.rows()[i]).certified() && self.rows()[i].delivery()==self.private().rows()[i] by {
                if i<history.len(){assert(self.rows()[i]==history[i]);assert(self.private().rows()[i]==old(self).private().rows()[i]);}
            }
        }
        Returned{v2:a,old:b,record,client}
    }
}
}

verus! {
pub enum PrivateCause {V2Only,OriginalOnly,Address,Record}
pub open spec fn cause(d:Turn,authorized:bool)->Option<PrivateCause>{
    if d.v2().is_some()!=d.ready(authorized){if d.v2().is_some(){Some(PrivateCause::V2Only)}else{Some(PrivateCause::OriginalOnly)}}
    else if d.ready(authorized) && d.v2().unwrap().address!=d.recipient().unwrap().address(){Some(PrivateCause::Address)}
    else if d.ready(authorized) && d.v2().unwrap().bytes!=d.original().returned.unwrap().record@{Some(PrivateCause::Record)}
    else{None}
}
/// The callback's pre-return input carries its kind and offered length. Bytes and feedback enter the trace only on return.
pub enum Offer{Write(usize,usize),Flush(usize)}
pub enum Feedback{Write(RawWrite),Flush(Result<(),i32>)}
pub open spec fn offer(r:Return)->Offer{match r {
    Return::Write{address,offered,..}=>Offer::Write(address,offered),Return::Flush{address,..}=>Offer::Flush(address),
}}
pub open spec fn feedback(r:Return)->Feedback{match r{
    Return::Write{raw,..}=>Feedback::Write(raw),Return::Flush{raw,..}=>Feedback::Flush(raw),
}}
pub type ReturnRule=spec_fn(env::HostHistory<Public>,env::Bytes,Option<usize>,Offer)->Option<Feedback>;
pub open spec fn covered(rule:Option<ReturnRule>,h:env::History<Public>,signal:env::Bytes,a:Option<usize>,r:Option<Return>)->bool{
    match (rule,r){(Some(f),Some(v))=>f(env::host_history(h),signal,a,offer(v))==Some(feedback(v)),_=>true}
}
pub open spec fn feedback_covered(row:Row,h:env::History<Public>,signal:env::Bytes,law:Option<ReturnRule>)->bool{
    covered(law,h,signal,row.public_choice().0,row.v2()) && covered(law,h,signal,row.public_choice().1,row.original())
}
pub proof fn same_callback(row:Row,h:env::History<Public>,signal:env::Bytes,law:ReturnRule)
    requires feedback_covered(row,h,signal,Some(law)),row.v2().is_some(),row.original().is_some(),row.public_choice().0==row.public_choice().1,
        offer(row.v2().unwrap())==offer(row.original().unwrap()),
    ensures feedback(row.v2().unwrap())==feedback(row.original().unwrap()),
        (row.published(true)!=row.published(false))==(row.v2().unwrap().physical()!=row.original().unwrap().physical()),
{}
pub enum End{Budget,ObserverStop,Unrepresented,ReturnOutsideRule,Public,Private(PrivateCause)}
pub struct Found{pub matched:nat,pub history:env::History<Public>,pub end:End}
pub open spec fn note(r:Row,signal:env::Bytes,authorized:bool)->env::Round<Public>{
    env::Round{signal,public:r.published(true),private:r.private(true,authorized)}
}
pub type Env=env::Env<Public,PrivateChoice>;
pub type Policy=env::Host<Public,PublicChoice>;
pub open spec fn selected(row:Row,h:env::History<Public>,private:PrivateChoice,signal:env::Bytes,host:Policy)->bool{
    row.private_choice()==private && row.public_choice()==host(env::host_history(h),signal)
}
/// The replay stops explicitly when the selected source command has no recorded execution.
pub open spec fn locate(rows:Seq<Row>,i:nat,n:nat,h:env::History<Public>,e:Env,host:Policy,law:Option<ReturnRule>,auth:bool)->Found
    decreases n,
{
    if n==0{Found{matched:0,history:h,end:End::Budget}}
    else if let Some((private,signal))=e(h){
        if i>=rows.len() || !selected(rows[i as int],h,private,signal,host){Found{matched:0,history:h,end:End::Unrepresented}}
        else if !feedback_covered(rows[i as int],h,signal,law){Found{matched:0,history:h,end:End::ReturnOutsideRule}}
        else {let r=rows[i as int];
            if r.published(true)!=r.published(false){Found{matched:0,history:h,end:End::Public}}
            else if let Some(k)=cause(r.delivery(),auth){Found{matched:0,history:h,end:End::Private(k)}}
            else{let next=locate(rows,i+1,(n-1) as nat,h.push(note(r,signal,auth)),e,host,law,auth);
                Found{matched:next.matched+1,history:next.history,end:next.end}}
        }
    }else{Found{matched:0,history:h,end:End::ObserverStop}}
}
/// Reconstruct each preceding observer command and its actual equal returned observation.
pub open spec fn matched(rows:Seq<Row>,i:nat,n:nat,h:env::History<Public>,e:Env,host:Policy,law:Option<ReturnRule>,auth:bool)->Option<env::History<Public>>
    decreases n,
{
    if n==0{Some(h)}else if let Some((private,signal))=e(h){
        let r=rows[i as int];
        if i<rows.len() && selected(r,h,private,signal,host) && feedback_covered(r,h,signal,law) && r.published(true)==r.published(false) && r.private(true,auth)==r.private(false,auth){
            matched(rows,i+1,(n-1) as nat,h.push(note(r,signal,auth)),e,host,law,auth)
        }else{None}
    }else{None}
}
pub open spec fn earliest(rows:Seq<Row>,i:nat,n:nat,h:env::History<Public>,e:Env,host:Policy,law:Option<ReturnRule>,auth:bool,f:Found)->bool{
    let j=i+f.matched;let r=rows[j as int];let cmd=e(f.history);
    &&& (f.end==End::ReturnOutsideRule ==> law.is_some())
    &&& f.matched<=n && j<=rows.len() && f.history.len()==h.len()+f.matched && h.is_prefix_of(f.history)
    &&& matched(rows,i,f.matched,h,e,host,law,auth)==Some(f.history)
    &&& if f.end==End::Budget{f.matched==n}else{
        &&& f.matched<n
        &&& if f.end==End::ObserverStop{cmd.is_none()}else{
            &&& cmd.is_some()
            &&& if f.end==End::Unrepresented{j==rows.len() || !selected(r,f.history,cmd.unwrap().0,cmd.unwrap().1,host)}else{
                &&& j<rows.len() && selected(r,f.history,cmd.unwrap().0,cmd.unwrap().1,host)
                &&& if f.end==End::ReturnOutsideRule{!feedback_covered(r,f.history,cmd.unwrap().1,law)}else{
                    &&& feedback_covered(r,f.history,cmd.unwrap().1,law)
                    &&& match f.end{
                    End::Public=>r.published(true)!=r.published(false),
                    End::Private(k)=>r.published(true)==r.published(false) && cause(r.delivery(),auth)==Some(k) && r.private(true,auth)!=r.private(false,auth),
                    _=>false,
                    }
                }
            }
        }
    }
}
impl Cuts{
    pub proof fn witness(&self,i:nat,n:nat,h:env::History<Public>,e:Env,host:Policy,law:Option<ReturnRule>,auth:bool)
        requires self.valid(),i<=self.rows().len(),
        ensures earliest(self.rows(),i,n,h,e,host,law,auth,locate(self.rows(),i,n,h,e,host,law,auth)),
        decreases n,
    {
        let rs=self.rows();
        if n>0 && i<rs.len(){if let Some((p,s))=e(h){let r=rs[i as int];
            if selected(r,h,p,s,host) && feedback_covered(r,h,s,law){assert(r.certified());r.delivery().discrepancy(auth);
                if r.published(true)==r.published(false) && cause(r.delivery(),auth).is_none(){
                    let next=h.push(note(r,s,auth));self.witness(i+1,(n-1) as nat,next,e,host,law,auth);
                    let f=locate(rs,i+1,(n-1) as nat,next,e,host,law,auth);
                    assert(h.is_prefix_of(next)); assert(h.is_prefix_of(f.history)) by {
                        assert forall|a:int| 0<=a<h.len() implies #[trigger] h[a]==f.history[a] by {assert(h[a]==next[a]);}
                    }
                }
            }
        }}
    }
}
pub open spec fn column(rs:Seq<Row>,left:bool,auth:bool)->env::World<nat,(),Public,PrivateChoice,PublicChoice>{
    |i:nat,p:PrivateChoice,a:PublicChoice,_:()|{
        let r=rs[i as int];let u=r.private_choice();let v=r.public_choice();
        if i<rs.len() && (if left{p.0==u.0 && a.0==v.0}else{p.1==u.1 && a.1==v.1}){
            (i+1,r.published(left),r.private(left,auth))
        }else{(i,None,Seq::empty())}
    }
}
pub open spec fn class(end:End)->Option<env::Difference>{match end{End::Public=>Some(env::Difference::Public),End::Private(_)=>Some(env::Difference::Private),_=>None}}
pub open spec fn compared(rs:Seq<Row>,i:nat,h:env::History<Public>,e:Env,host:Policy,law:Option<ReturnRule>,auth:bool,l:Seq<()>,r:Seq<()>)->bool{
    let found=locate(rs,i,l.len(),h,e,host,law,auth);let result=class(found.end);
    let limit=found.matched+if result.is_some(){1nat}else{0nat};let x=l.take(limit as int);let y=r.take(limit as int);
    let left=column(rs,true,auth);let right=column(rs,false,auth);
    &&& earliest(rs,i,l.len(),h,e,host,law,auth,found)
    &&& env::first(left,right,e,host,i,i,h,x,y)==result
    &&& (env::run(left,e,host,i,h,x)==env::run(right,e,host,i,h,y))==result.is_none()
    &&& found.end!=End::Unrepresented && found.end!=End::ReturnOutsideRule ==> env::first(left,right,e,host,i,i,h,l,r)==result
}
impl Cuts{
    /// The first-difference experiment is applied only through supported commands, up to and including the first unequal observation.
    pub proof fn first_with(&self,i:nat,h:env::History<Public>,e:Env,host:Policy,law:Option<ReturnRule>,auth:bool,l:Seq<()>,r:Seq<()>)
        requires self.valid(),i<=self.rows().len(),l.len()==r.len(),
        ensures compared(self.rows(),i,h,e,host,law,auth,l,r),decreases l.len(),
    {
        let rs=self.rows();let left=column(rs,true,auth);let right=column(rs,false,auth);let found=locate(rs,i,l.len(),h,e,host,law,auth);
        let limit=found.matched+if class(found.end).is_some(){1nat}else{0nat};self.witness(i,l.len(),h,e,host,law,auth);
        if l.len()>0 && i<rs.len(){if let Some((p,s))=e(h){let row=rs[i as int];if selected(row,h,p,s,host) && feedback_covered(row,h,s,law){
            row.delivery().discrepancy(auth);
            if row.published(true)==row.published(false) && cause(row.delivery(),auth).is_none(){
                let h1=h.push(note(row,s,auth));
                self.first_with(i+1,h1,e,host,law,auth,l.skip(1),r.skip(1));
                assert(l.take(limit as int).skip(1) =~= l.skip(1).take(limit as int-1));
                assert(r.take(limit as int).skip(1) =~= r.skip(1).take(limit as int-1));
            }
        }}}
        env::exact_first(left,right,e,host,i,i,h,l.take(limit as int),r.take(limit as int));
    }
    /// Physical callback returns can instead be supplied by each endpoint's own execution.
    pub proof fn first(&self,i:nat,h:env::History<Public>,e:Env,host:Policy,auth:bool,l:Seq<()>,r:Seq<()>)
        requires self.valid(),i<=self.rows().len(),l.len()==r.len(),
        ensures compared(self.rows(),i,h,e,host,None,auth,l,r),
    {self.first_with(i,h,e,host,None,auth,l,r);}

}
}
