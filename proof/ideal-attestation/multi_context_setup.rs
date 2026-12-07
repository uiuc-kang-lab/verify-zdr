pub mod multi_context{
use super::*;
use public_context as pc;
use packet_environment::{self as pe,Wire,PacketPort};
use packet_reduction::{Seed,Sealed};
use query_driver::{Action,Call,Command,Driver,Feedback,Input,PublicQueue,Snapshot};
use pc::{Challenges,Issuer,Mode,Published,PublicHistory,Status};
verus!{

pub struct Request{pub challenge:Vec<u8>,pub deployment:[[u8;32];4],pub request:u32,pub response:u32}
pub struct Attempt{pub request:Request,pub status:Status,pub history:PublicHistory}
#[derive(Copy,Clone,PartialEq,Eq,Debug)]
pub enum End{Limit,Policy,Terminal}
pub struct Transcript{pub attempts:Vec<Attempt>,pub end:End}
// This is the canonical value given to the mathematical policy. All buffers
// become byte strings. It contains neither allocation identity nor a port.
pub enum ResultCode{InvalidLimits,ConfigurationMismatch,MalformedChallenge,StartRefused,StartSilent,StartFeedback,EpochRefused,
    ContextRefused,ContextSilent,MalformedKey,ContextFeedback,Denied,IssueFailed,BadEvidence,PrologueRefused,PrologueSilent,
    MalformedReady,PrologueFeedback,Ready}
pub open spec fn code(s:&Status)->ResultCode{
    match s{Status::InvalidLimits=>ResultCode::InvalidLimits,Status::ConfigurationMismatch=>ResultCode::ConfigurationMismatch,
        Status::MalformedChallenge=>ResultCode::MalformedChallenge,Status::StartRefused=>ResultCode::StartRefused,
        Status::StartSilent=>ResultCode::StartSilent,Status::StartFeedback=>ResultCode::StartFeedback,
        Status::EpochRefused=>ResultCode::EpochRefused,Status::ContextRefused=>ResultCode::ContextRefused,
        Status::ContextSilent=>ResultCode::ContextSilent,Status::MalformedKey=>ResultCode::MalformedKey,
        Status::ContextFeedback=>ResultCode::ContextFeedback,Status::Denied=>ResultCode::Denied,Status::IssueFailed=>ResultCode::IssueFailed,
        Status::BadEvidence=>ResultCode::BadEvidence,Status::PrologueRefused(_)=>ResultCode::PrologueRefused,
        Status::PrologueSilent(_)=>ResultCode::PrologueSilent,Status::MalformedReady(_)=>ResultCode::MalformedReady,
        Status::PrologueFeedback(_)=>ResultCode::PrologueFeedback,Status::Ready(_)=>ResultCode::Ready}
}
pub struct PublicAttempt{
    pub challenge:Bytes,pub deployment:[[u8;32];4],pub request:u32,pub response:u32,
    pub result:ResultCode,pub offer:Option<(pc::Claim,Bytes)>,pub orders:pc::Orders,pub packets:Seq<Published>,
}
pub open spec fn projection(a:Attempt)->PublicAttempt{
    PublicAttempt{challenge:a.request.challenge@,deployment:a.request.deployment,request:a.request.request,response:a.request.response,
        result:code(&a.status),offer:match a.status.offered(){Some(o)=>Some((o.claim,o.bytes@)),None=>None},
        orders:a.history.events@,packets:a.history.rows()}
}
pub open spec fn public(h:Seq<Attempt>)->Seq<PublicAttempt>{h.map(|_:int,a:Attempt|projection(a))}
pub open spec fn same_request(a:Request,b:Request)->bool{
    a.challenge@==b.challenge@ && a.deployment==b.deployment && a.request==b.request && a.response==b.response
}
pub open spec fn choice(plan:Option<Request>,actual:Option<Request>)->bool{
    match (plan,actual){(Some(a),Some(b))=>same_request(a,b),(None,None)=>true,_=>false}
}
pub trait Policy{
    spec fn choose(&self,past:Seq<PublicAttempt>)->Option<Request>;
    fn decide(&self,past:&[Attempt])->(out:Option<Request>) ensures choice(self.choose(public(past@)),out);
}
// A concrete reusable policy. After each Ready it may stop based on the
// actual public key byte. Allocation identity is irrelevant to its request.
pub struct KeyPolicy{pub base:Request,pub cap:usize,pub stop:u8}
impl Policy for KeyPolicy{
    open spec fn choose(&self,past:Seq<PublicAttempt>)->Option<Request>{
        if past.len()>=self.cap || (past.len()>0 && (past.last().result!=ResultCode::Ready ||
            past.last().offer.is_none() || past.last().offer.unwrap().0.key[30]==self.stop)){None}else{Some(self.base)}
    }
    fn decide(&self,past:&[Attempt])->(out:Option<Request>){
        if past.len()>=self.cap{return None;}
        if past.len()>0{
            assert(public(past@).last()==projection(past@.last()));
            let last=&past[past.len()-1];assert(*last==past@.last());
            match &last.status{Status::Ready(o)=>{if o.claim.key[30]==self.stop{return None;}},_=>return None}
        }
        let mut challenge=Vec::new();challenge.extend_from_slice(self.base.challenge.as_slice());
        assert(challenge@ =~= self.base.challenge@);
        let actual=Request{challenge,deployment:self.base.deployment,request:self.base.request,response:self.base.response};
        assert(self.choose(public(past@))==Some(self.base));assert(same_request(self.base,actual));
        Some(actual)
    }
}
pub open spec fn reserve(n:nat)->nat{if n==0{0}else{1+2*n}}
pub open spec fn mode(i:int)->Mode{if i==0{Mode::Fresh}else{Mode::Next}}
pub open spec fn open(rows:Seq<Attempt>)->bool{rows.len()>0 && rows.last().status is Ready}
pub open spec fn all_ready(xs:Seq<Attempt>)->bool{forall|i:int|0<=i<xs.len() ==> (#[trigger]xs[i]).status is Ready}
pub open spec fn selected<K:Policy>(k:&K,xs:Seq<Attempt>)->bool{
    forall|i:int|0<=i<xs.len() ==> choice(k.choose(public(xs.take(i))),Some((#[trigger]xs[i]).request))
}
pub open spec fn policy_path<K:Policy>(k:&K,t:&Transcript,n:nat)->bool{
    let xs=t.attempts@;
    &&& xs.len()<=n && selected(k,xs)
    &&& match t.end{End::Limit=>xs.len()==n && all_ready(xs),
        End::Policy=>xs.len()<n && all_ready(xs) && k.choose(public(xs)).is_none(),
        End::Terminal=>xs.len()>0 && all_ready(xs.drop_last()) && !open(xs)}
}
pub open spec fn orders(h:Seq<Attempt>)->pc::Orders decreases h.len(){
    if h.len()==0{Seq::empty()}else{orders(h.drop_last())+h.last().history.events@}
}
pub open spec fn packets(h:Seq<Attempt>)->Seq<Published> decreases h.len(){
    if h.len()==0{Seq::empty()}else{packets(h.drop_last())+h.last().history.rows()}
}
pub open spec fn charge(h:Seq<Attempt>)->nat decreases h.len(){
    if h.len()==0{0}else{charge(h.drop_last())+mode(h.len() as int-1).charges(&h.last().status)}
}
pub open spec fn ready_id(a:Attempt)->usize{match a.status{Status::Ready(o)=>o.claim.context,_=>0}}
pub open spec fn bill(m:Mode,s:&Status,ch:Input)->nat{
    let n=m.charges(s);let first=m.before_context();
    if ch==Input::Start && m==Mode::Fresh && n>=1 || ch==Input::Context && n>first || ch==Input::Prologue && n>first+1{1}else{0}
}
pub open spec fn channel_cost(h:Seq<Attempt>,ch:Input)->nat decreases h.len(){
    if h.len()==0{0}else{channel_cost(h.drop_last(),ch)+bill(mode(h.len() as int-1),&h.last().status,ch)}
}
pub open spec fn per<I:Issuer>(i:int,a:Attempt)->bool{
    let m=mode(i);let rows=a.history.rows();let r=a.request;
    &&& pc::shape_from(m,rows) && rows.len()==m.charges(&a.status)
    &&& forall|ch:Input|query_driver::calls(pc::calls(rows),ch)==#[trigger]bill(m,&a.status,ch)
    &&& match a.status.offered(){Some(o)=>pc::sourced_from::<I>(m,o,rows,r.challenge@,r.deployment,r.request,r.response),None=>true}
    &&& match a.status{Status::Ready(o)=>rows.last().reply==Some(pc::ready_bytes(&o)) &&
        a.history.events@==(if i==0{pc::ready_path(o.claim.context)}else{pc::ready_path(o.claim.context).skip(2)}),_=>true}
}
pub open spec fn sourced<I:Issuer>(h:Seq<Attempt>)->bool{forall|i:int|0<=i<h.len() ==> per::<I>(i,#[trigger]h[i])}
pub open spec fn contexts(h:Seq<Attempt>,s:Snapshot)->bool{
    &&& forall|i:int|0<=i<h.len() && (#[trigger]h[i]).status is Ready ==> ready_id(h[i])<query_driver::multi_count(s)
            && query_driver::multi_eligible(s,ready_id(h[i]))
    &&& forall|i:int,j:int|0<=i<j<h.len() && (#[trigger]h[i]).status is Ready && (#[trigger]h[j]).status is Ready ==>
            ready_id(h[i])<ready_id(h[j])
}
pub open spec fn after_prefix(s0:Snapshot,h:Seq<Attempt>,i:int)->Snapshot{
    pc::schedule(s0,orders(h.take(i))).0
}
pub open spec fn retains(s0:Snapshot,h:Seq<Attempt>,final_s:Snapshot)->bool{
    forall|i:int|0<=i<=h.len() ==> query_driver::multi_slots(#[trigger]after_prefix(s0,h,i),final_s) &&
        (i>0 ==> query_driver::multi_boot(after_prefix(s0,h,i),final_s))
}
pub open spec fn physical<P:PacketPort>(h:Seq<Attempt>,s0:Snapshot,q0:Seq<Call>,w0:Seq<Wire>,g0:Seed<P::State>,
    s:Snapshot,q:Seq<Call>,w:Seq<Wire>,g:Seed<P::State>)->bool{
    let os=orders(h);let ps=packets(h);
    &&& pc::schedule(s0,os)==(s,true) && pc::evolution(P::game(),g0,ps)==(g,true)
    &&& pc::forwarded(os)==pc::calls(ps) && q==q0+pc::calls(ps) && w==w0+pc::wires(ps)
    &&& s.accounts(q) && q==pc::named(w)
    &&& query_driver::multi_slots(s0,s) && contexts(h,s) && retains(s0,h,s)
    &&& charge(h)==ps.len() && charge(h)<=reserve(h.len()) && os.len()<=(if h.len()==0{0}else{2+5*h.len()})
    &&& g.words==g0.words.take((g0.words.len()-charge(h)) as int)
}
pub open spec fn post<P:PacketPort>(t:&Transcript,limit:nat,s0:Snapshot,q0:Seq<Call>,w0:Seq<Wire>,g0:Seed<P::State>,
    s:Snapshot,q:Seq<Call>,w:Seq<Wire>,g:Seed<P::State>)->bool{
    let h=t.attempts@;
    &&& physical::<P>(h,s0,q0,w0,g0,s,q,w,g) && h.len()<=limit
    &&& h.len()>0 ==> all_ready(h.drop_last())
    &&& (t.end==End::Terminal)==(h.len()>0 && !open(h))
    &&& t.end==End::Limit ==> h.len()==limit
    &&& t.end==End::Policy ==> h.len()<limit
}
// Append one whole attempt while retaining the starting bit and word clock.
pub proof fn append_schedule(s:Snapshot,a:pc::Orders,b:pc::Orders)
    requires pc::schedule(s,a).1,pc::schedule(pc::schedule(s,a).0,b).1,
    ensures pc::schedule(s,a+b)==pc::schedule(pc::schedule(s,a).0,b),
        pc::forwarded(a+b)==pc::forwarded(a)+pc::forwarded(b),decreases b.len(),
{
    if b.len()==0{assert(a+b =~= a);assert(pc::forwarded(a)+pc::forwarded(b) =~= pc::forwarded(a));}
    else{
        assert((a+b).drop_last() =~= a+b.drop_last());append_schedule(s,a,b.drop_last());
        match b.last().1{Action::Forward(c)=>{assert(pc::forwarded(a)+pc::forwarded(b) =~= (pc::forwarded(a)+pc::forwarded(b.drop_last())).push(c));},_=>{}}
    }
}
proof fn append_evolution<G>(game:pe::PacketOracle<G,u64>,s:Seed<G>,a:Seq<Published>,b:Seq<Published>)
    requires pc::evolution(game,s,a).1,pc::evolution(game,pc::evolution(game,s,a).0,b).1,
    ensures pc::evolution(game,s,a+b)==pc::evolution(game,pc::evolution(game,s,a).0,b),decreases b.len(),
{
    if b.len()==0{assert(a+b =~= a);}else{assert((a+b).drop_last() =~= a+b.drop_last());append_evolution(game,s,a,b.drop_last());}
}
proof fn opened(s0:Snapshot,s:Snapshot,id:usize,m:Mode)
    requires pc::schedule(s0,if m==Mode::Fresh{pc::ready_path(id)}else{pc::ready_path(id).skip(2)})==(s,true),
    ensures query_driver::multi_eligible(s,id),
{
    let pre=if m==Mode::Fresh{s0.eval(Command::Ask(Input::Start,0)).0.eval(Command::Feedback(Input::Start,0,Feedback::Output)).0}else{s0};
    let trace=if m==Mode::Fresh{pc::ready_path(id)}else{pc::ready_path(id).skip(2)};
    reveal_with_fuel(pc::schedule,8);
    assert(pre.eval(Command::Epoch).1==Action::Enrolled(id));
    assert(pre.eval(Command::Epoch).0.eval(Command::Ask(Input::Context,id)).1 is Forward);
    assert(s==query_driver::retained_context(pre,id));
    query_driver::retained_context_roles(pre,id,0);
    assert forall|i:usize|s.eval(Command::Attempt(id)).1==Action::Enrolled(i) implies
        #[trigger]s.eval(Command::Attempt(id)).0.eval(Command::Ask(Input::InitiatorFirst,i)).1==
            Action::Forward(Call{channel:Input::InitiatorFirst,context:id,session:i}) by{
        query_driver::retained_context_roles(pre,id,i);
    }
}

proof fn sum_calls(a:Seq<Call>,b:Seq<Call>,ch:Input)
    ensures query_driver::calls(a+b,ch)==query_driver::calls(a,ch)+query_driver::calls(b,ch),decreases b.len(),
{
    if b.len()==0{assert(a+b =~= a);}else{assert((a+b).drop_last() =~= a+b.drop_last());sum_calls(a,b.drop_last(),ch);}
}
pub proof fn channel_bound<I:Issuer>(h:Seq<Attempt>,ch:Input)
    requires sourced::<I>(h),
    ensures query_driver::calls(pc::calls(packets(h)),ch)==channel_cost(h,ch),
        channel_cost(h,ch)<=h.len(),ch==Input::Start ==> channel_cost(h,ch)<=1,
        ch!=Input::Start && ch!=Input::Context && ch!=Input::Prologue ==> channel_cost(h,ch)==0,
    decreases h.len(),
{
    if h.len()==0{assert(pc::calls(packets(h)) =~= Seq::empty());}
    else{
        let a=h.drop_last();let row=h.last();let z=row.history.rows();let p=packets(a);let m=mode(h.len() as int-1);
        assert(sourced::<I>(a)) by{assert forall|i:int|0<=i<a.len() implies per::<I>(i,#[trigger]a[i]) by{assert(a[i]==h[i]);}}
        channel_bound::<I>(a,ch);sum_calls(pc::calls(p),pc::calls(z),ch);
        assert(per::<I>(h.len() as int-1,row));assert(query_driver::calls(pc::calls(z),ch)==bill(m,&row.status,ch));
        assert(pc::calls(p+z) =~= pc::calls(p)+pc::calls(z));
    }
}
proof fn extend_public<I:Issuer,K:Policy>(policy:&K,prev:Seq<Attempt>,h:Seq<Attempt>)
    requires h.len()==prev.len()+1,h.drop_last()==prev,selected(policy,prev),sourced::<I>(prev),
        per::<I>(prev.len() as int,h.last()),choice(policy.choose(public(prev)),Some(h.last().request)),all_ready(prev),
    ensures selected(policy,h),sourced::<I>(h),all_ready(h.drop_last()),
        open(h)==(h.last().status is Ready),open(h) ==> all_ready(h),
{
    assert(selected(policy,h)) by{
        assert forall|k:int|0<=k<h.len() implies choice(policy.choose(public(h.take(k))),Some((#[trigger]h[k]).request)) by{
            if k<prev.len(){assert(h[k]==prev[k]);assert(h.take(k) =~= prev.take(k));}
            else{assert(h.take(k) =~= prev);}
        }
    }
    assert(sourced::<I>(h)) by{
        assert forall|k:int|0<=k<h.len() implies per::<I>(k,#[trigger]h[k]) by{if k<prev.len(){assert(h[k]==prev[k]);}}
    }
    if open(h){assert forall|k:int|0<=k<h.len() implies (#[trigger]h[k]).status is Ready by{
        if k<prev.len(){assert(h[k]==prev[k]);}
    }}
}
proof fn extend_slots(s0:Snapshot,ss:Snapshot,after:Snapshot,prev:Seq<Attempt>,h:Seq<Attempt>)
    requires h.len()==prev.len()+1,h.drop_last()==prev,contexts(prev,ss),retains(s0,prev,ss),
        query_driver::multi_slots(ss,after),prev.len()>0 ==> query_driver::multi_boot(ss,after),
        pc::schedule(s0,orders(h))==(after,true),pc::schedule(ss,h.last().history.events@)==(after,true),
        open(h) ==> query_driver::multi_new(ss,ready_id(h.last())) && ready_id(h.last())<query_driver::multi_count(after) &&
            h.last().history.events@==(if prev.len()==0{pc::ready_path(ready_id(h.last()))}else{pc::ready_path(ready_id(h.last())).skip(2)}),
    ensures contexts(h,after),retains(s0,h,after),
{
    if open(h){
        let cid=ready_id(h.last());query_driver::multi_later(ss,cid);
        opened(ss,after,cid,mode(prev.len() as int));
    }
    query_driver::multi_counts(ss,after,Command::Epoch);
    assert(contexts(h,after)) by{
        assert forall|k:int|0<=k<h.len() && (#[trigger]h[k]).status is Ready implies
            ready_id(h[k])<query_driver::multi_count(after) && query_driver::multi_eligible(after,ready_id(h[k])) by{
            if k<prev.len(){assert(h[k]==prev[k]);query_driver::multi_keeps_roles(ss,after,ready_id(h[k]));}
        }
        assert forall|k:int,n:int|0<=k<n<h.len() && (#[trigger]h[k]).status is Ready && (#[trigger]h[n]).status is Ready implies
            ready_id(h[k])<ready_id(h[n]) by{
            assert(h[k]==prev[k]);if n<prev.len(){assert(h[n]==prev[n]);}else{assert(ready_id(h[k])<query_driver::multi_count(ss));}
        }
    }
    assert(retains(s0,h,after)) by{
        assert forall|k:int|0<=k<=h.len() implies query_driver::multi_slots(#[trigger]after_prefix(s0,h,k),after) &&
            (k>0 ==> query_driver::multi_boot(after_prefix(s0,h,k),after)) by{
            if k<h.len(){
                assert(h.take(k) =~= prev.take(k));
                query_driver::multi_transitive(after_prefix(s0,prev,k),ss,after);
            }else{assert(h.take(k) =~= h);query_driver::multi_initial(after);}
        }
    }
}
proof fn extend_physical<P:PacketPort>(s0:Snapshot,q0:Seq<Call>,w0:Seq<Wire>,g0:Seed<P::State>,
    ss:Snapshot,qq:Seq<Call>,ww:Seq<Wire>,gg:Seed<P::State>,
    after:Snapshot,q:Seq<Call>,w:Seq<Wire>,new_g:Seed<P::State>,prev:Seq<Attempt>,h:Seq<Attempt>)
    requires h.len()==prev.len()+1,h.drop_last()==prev,physical::<P>(prev,s0,q0,w0,g0,ss,qq,ww,gg),
        ({
            let a=h.last();let po=a.history.events@;let pp=a.history.rows();let m=mode(prev.len() as int);
            &&& pc::schedule(ss,po)==(after,true) && pc::evolution(P::game(),gg,pp)==(new_g,true)
            &&& pc::forwarded(po)==pc::calls(pp) && q==qq+pc::calls(pp) && w==ww+pc::wires(pp)
            &&& after.accounts(q) && q==pc::named(w)
            &&& query_driver::multi_slots(ss,after) && (prev.len()>0 ==> query_driver::multi_boot(ss,after))
            &&& pp.len()==m.charges(&a.status) && pp.len()<=m.before_context()+2 && po.len()<=2*m.before_context()+5
            &&& pp.len()<=gg.words.len() && g0.words.len()>=charge(prev)+pp.len()
            &&& new_g.words==gg.words.take((gg.words.len()-pp.len()) as int)
            &&& open(h) ==> query_driver::multi_new(ss,ready_id(a)) && ready_id(a)<query_driver::multi_count(after) &&
                po==(if prev.len()==0{pc::ready_path(ready_id(a))}else{pc::ready_path(ready_id(a)).skip(2)})
        }),
    ensures physical::<P>(h,s0,q0,w0,g0,after,q,w,new_g),
{
    let a=h.last();let po=a.history.events@;let pp=a.history.rows();
    assert(orders(h)==orders(prev)+po);assert(packets(h)==packets(prev)+pp);
    append_schedule(s0,orders(prev),po);append_evolution(P::game(),g0,packets(prev),pp);
    query_driver::multi_transitive(s0,ss,after);extend_slots(s0,ss,after,prev,h);
    assert(pc::calls(packets(prev)+pp) =~= pc::calls(packets(prev))+pc::calls(pp));
    assert(pc::wires(packets(prev)+pp) =~= pc::wires(packets(prev))+pc::wires(pp));
    assert(q0+pc::calls(packets(prev)+pp) =~= qq+pc::calls(pp));
    assert(w0+pc::wires(packets(prev)+pp) =~= ww+pc::wires(pp));
    assert(charge(h)==charge(prev)+pp.len());
    assert(gg.words.take((gg.words.len()-pp.len()) as int) =~= g0.words.take((g0.words.len()-charge(h)) as int));
}
pub fn run<I:Issuer,P:PacketPort,K:Policy>(policy:&K,issuer:&mut I,book:&mut Challenges,d:&mut Driver,q:&mut PublicQueue,
    p:&mut Sealed<P>,limit:usize)->(t:Transcript)
    requires old(d).valid(),old(d).snapshot().accounts(old(q).calls@),
        old(q).calls@==pc::named(old(p).invocations()),old(p).state().words.len()>=reserve(limit as nat),
    ensures final(d).valid(),policy_path(policy,&t,limit as nat),sourced::<I>(t.attempts@),
        post::<P>(&t,limit as nat,old(d).snapshot(),old(q).calls@,old(p).invocations(),old(p).state(),
            final(d).snapshot(),final(q).calls@,final(p).invocations(),final(p).state()),
{
    let mut attempts:Vec<Attempt>=Vec::new();
    let ghost s0=d.snapshot();let ghost q0=q.calls@;let ghost w0=p.invocations();let ghost g0=p.state();
    proof{
        query_driver::multi_initial(s0);
        assert(attempts@.take(0) =~= attempts@);
        let ps=packets(attempts@);assert(pc::calls(ps) =~= Seq::empty());assert(pc::wires(ps) =~= Seq::empty());
        assert(q0+pc::calls(ps) =~= q0);assert(w0+pc::wires(ps) =~= w0);assert(g0.words.take(g0.words.len() as int) =~= g0.words);
    }
    for i in 0..limit
        invariant s0==old(d).snapshot(),q0==old(q).calls@,w0==old(p).invocations(),g0==old(p).state(),
            attempts.len()==i,all_ready(attempts@),selected(policy,attempts@),sourced::<I>(attempts@),d.valid(),
            g0.words.len()>=reserve(limit as nat),
            physical::<P>(attempts@,s0,q0,w0,g0,d.snapshot(),q.calls@,p.invocations(),p.state()),
    {
        let ghost prev=attempts@;let ghost ss=d.snapshot();let ghost qq=q.calls@;let ghost ww=p.invocations();let ghost gg=p.state();
        let request=match policy.decide(attempts.as_slice()){None=>{
            proof{if prev.len()>0{assert(all_ready(prev.drop_last())) by{
                assert forall|j:int|0<=j<prev.drop_last().len() implies (#[trigger]prev.drop_last()[j]).status is Ready by{assert(prev[j]==prev.drop_last()[j]);}
            }}}
            return Transcript{attempts,end:End::Policy};
        },Some(r)=>r};
        let m=if i==0{Mode::Fresh}else{Mode::Next};
        let mut j=pc::Journal::begin(d,q,p);
        assert(g0.words.len()>=charge(prev)+m.before_context()+2);
        assert(gg.words.len()>=m.before_context()+2);
        let status=pc::bootstrap_from(issuer,book,d,q,p,&mut j,&request.challenge,request.deployment,request.request,request.response,m);
        let keep=matches!(status,Status::Ready(_));
        proof{pc::handoff_from(&j,d,q,p,&status,m); }
        let ghost po=j.orders@;let ghost pp=j.rows@;let ghost after=d.snapshot();let ghost new_g=p.state();
        let a=Attempt{request,status,history:j.history};
        assert(per::<I>(i as int,a));
        attempts.push(a);
        let ghost h=attempts@;
        proof{
            assert(h.drop_last() =~= prev);assert(h.last().history.events@==po && h.last().history.rows()==pp);
            extend_public::<I,K>(policy,prev,h);
            extend_physical::<P>(s0,q0,w0,g0,ss,qq,ww,gg,after,q.calls@,p.invocations(),new_g,prev,h);
            assert(physical::<P>(h,s0,q0,w0,g0,after,q.calls@,p.invocations(),new_g));
        }
        if !keep{
            assert(h.len()<=limit && h.len()>0 && !open(h));assert(all_ready(h.drop_last()));
            let t=Transcript{attempts,end:End::Terminal};
            assert(post::<P>(&t,limit as nat,s0,q0,w0,g0,d.snapshot(),q.calls@,p.invocations(),p.state()));
            return t;
        }
        assert(all_ready(h)) by{assert forall|k:int|0<=k<h.len() implies (#[trigger]h[k]).status is Ready by{
            if k<i{assert(h[k]==prev[k]);}
        }}
    }
    proof{if attempts@.len()>0{
    assert(all_ready(attempts@.drop_last())) by{
        assert forall|k:int|0<=k<attempts@.drop_last().len() implies (#[trigger]attempts@.drop_last()[k]).status is Ready by{
            assert(attempts@[k]==attempts@.drop_last()[k]);}
    }
    }}
    Transcript{attempts,end:End::Limit}
}
}
}
