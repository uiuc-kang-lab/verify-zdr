//! Designate a candidate once, from the public prefix, before either endpoint starts.
use vstd::prelude::*;
use crate::{hybrid as h,machine as m,normalized,prices};
use roster::{duplex::Frame,noise,selected::Send,stopped::History,support,traffic,two,workers as w};
verus! {
pub enum Role {Honest,Corrupt}
pub enum Event<C,L> {
    Designated(nat,Role), HonestStarted(nat,History,bool),Sent(nat,m::Direction,Frame),
    CorruptStarted(nat,C,L),CorruptStep(nat,L,Seq<u8>),Denied,
}
pub enum Action {Designate(nat,Role),Start(nat),Send(nat,m::Direction),Peer(nat,Seq<u8>)}
pub type Trace<C,L>=Seq<Event<C,L>>;
pub struct State<C,L>{pub public:Trace<C,L>,pub role:Map<nat,Role>,pub locals:Map<nat,L>}
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(L)]
pub struct Policy<C,L>{
    pub choose:spec_fn(Trace<C,L>)->Option<Action>,
    pub operand:spec_fn(Trace<C,L>,nat,m::Direction)->Option<Send>,
    pub start:spec_fn(nat,C,Trace<C,L>)->L,
    pub peer:spec_fn(nat,L,Seq<u8>,Trace<C,L>)->(L,Seq<u8>),
    pub vote:spec_fn(Trace<C,L>)->bool,
}
pub open spec fn initial<C,L>()->State<C,L>{State{public:seq![],role:Map::empty(),locals:Map::empty()}}
pub open spec fn chosen<C,L>(s:State<C,L>,i:nat,r:Role)->bool {s.role.contains_key(i) && s.role[i]==r}
pub open spec fn command<C,L>(p:Policy<C,L>,s:State<C,L>,a:Action)->m::Command{
    match a {
        Action::Start(i) if chosen(s,i,Role::Honest)=>m::Command::Launch(i),
        Action::Send(i,d) if chosen(s,i,Role::Honest)=>m::Command::Submit(i,d,(p.operand)(s.public,i,d)),
        _=>m::Command::Local,
    }
}
pub open spec fn note<C,L>(s:State<C,L>,e:Event<C,L>)->State<C,L>{State{public:s.public.push(e),..s}}
pub open spec fn accept<C,L>(coins:Seq<C>,p:Policy<C,L>,s:State<C,L>,a:Action,e:m::Event)->State<C,L>{
    match (a,e) {
        (Action::Designate(i,r),m::Event::Local) if i<coins.len() && !s.role.contains_key(i)=>
            State{role:s.role.insert(i,r),..note(s,Event::Designated(i,r))},
        (Action::Start(i),m::Event::Local) if i<coins.len() && chosen(s,i,Role::Corrupt) && !s.locals.contains_key(i)=>{
            let v=(p.start)(i,coins[i as int],s.public);
            State{locals:s.locals.insert(i,v),..note(s,Event::CorruptStarted(i,coins[i as int],v))}
        },
        (Action::Peer(i,b),m::Event::Local) if chosen(s,i,Role::Corrupt) && s.locals.contains_key(i)=>{
            let(v,out)=(p.peer)(i,s.locals[i],b,s.public);
            State{locals:s.locals.insert(i,v),..note(s,Event::CorruptStep(i,v,out))}
        },
        (Action::Start(i),m::Event::Launched(j,history,ok)) if i==j && chosen(s,i,Role::Honest)=>note(s,Event::HonestStarted(i,history,ok)),
        (Action::Send(i,d),m::Event::Sent(j,f,frame)) if i==j && d==f && chosen(s,i,Role::Honest)=>note(s,Event::Sent(i,d,frame)),
        _=>note(s,Event::Denied),
    }
}
pub open spec fn driver<C,L>(p:Policy<C,L>,coins:Seq<C>)->m::Driver<State<C,L>>{
    m::Driver{choose:|s:State<C,L>|match (p.choose)(s.public){Some(a)=>Some(command(p,s,a)),None=>None},
        receive:|s:State<C,L>,e:m::Event|match (p.choose)(s.public){Some(a)=>accept(coins,p,s,a,e),None=>s},
        vote:|s:State<C,L>|(p.vote)(s.public)}
}
pub proof fn commitment<C,L>(coins:Seq<C>,p:Policy<C,L>,s:State<C,L>,i:nat,r:Role)
    requires !s.role.contains_key(i),i<coins.len(),
    ensures command(p,s,Action::Designate(i,r))==m::Command::Local,
        ({let n=accept(coins,p,s,Action::Designate(i,r),m::Event::Local);
          n.role==s.role.insert(i,r) && n.locals==s.locals && n.public==s.public.push(Event::Designated(i,r))}),
{}
pub proof fn persistent<C,L>(coins:Seq<C>,p:Policy<C,L>,s:State<C,L>,a:Action,e:m::Event,i:nat)
    requires s.role.contains_key(i),
    ensures accept(coins,p,s,a,e).role.contains_key(i) && accept(coins,p,s,a,e).role[i]==s.role[i],
{}
pub proof fn coins_used<C,L>(coins:Seq<C>,p:Policy<C,L>,s:State<C,L>,i:nat)
    requires i<coins.len(),chosen(s,i,Role::Corrupt),!s.locals.contains_key(i),
    ensures command(p,s,Action::Start(i))==m::Command::Local,
        ({let v=(p.start)(i,coins[i as int],s.public);let n=accept(coins,p,s,Action::Start(i),m::Event::Local);
          n.locals==s.locals.insert(i,v) && n.public==s.public.push(Event::CorruptStarted(i,coins[i as int],v))}),
{}
pub open spec fn other<T>(a:Seq<T>,b:Seq<T>,focus:nat)->bool{
    a.len()==b.len() && forall|j:int|0<=j<a.len() && j!=focus ==> #[trigger] a[j]==b[j]
}
// A free index has supplied neither endpoint. Its two hypothetical coin sets
// may be changed independently without changing the public prefix that selects its role.
pub proof fn neutral<C,L>(cs:Seq<m::Channel>,ds:Seq<m::Channel>,coins:Seq<C>,other_coins:Seq<C>,p:Policy<C,L>,
    st:m::State<State<C,L>>,a:Action,focus:nat)
    requires other(cs,ds,focus),other(coins,other_coins,focus),!st.local.role.contains_key(focus),(p.choose)(st.local.public)==Some(a),
    ensures ({let cmd=command(p,st.local,a);
        m::step(cs,driver(p,coins),st,cmd)==m::step(ds,driver(p,other_coins),st,cmd)}),
{
    let s=st.local;
    match command(p,s,a){m::Command::Launch(i)=>{assert(i!=focus);},m::Command::Submit(i,_,_)=>{assert(i!=focus);},m::Command::Local=>{}}
}
pub open spec fn before<C,L>(cs:Seq<m::Channel>,coins:Seq<C>,p:Policy<C,L>,s:m::State<State<C,L>>,i:nat,n:nat)->m::State<State<C,L>> decreases n{
    if n==0 || s.local.role.contains_key(i){s}else{match (p.choose)(s.local.public){None=>s,Some(a)=>
        before(cs,coins,p,m::step(cs,driver(p,coins),s,command(p,s.local,a)),i,(n-1) as nat)}}
}
pub open spec fn left<C,L>(cs:Seq<m::Channel>,coins:Seq<C>,p:Policy<C,L>,s:m::State<State<C,L>>,i:nat,n:nat)->nat decreases n{
    if n==0 || s.local.role.contains_key(i){n}else{match (p.choose)(s.local.public){None=>n,Some(a)=>
        left(cs,coins,p,m::step(cs,driver(p,coins),s,command(p,s.local,a)),i,(n-1) as nat)}}
}
pub proof fn resume<C,L>(cs:Seq<m::Channel>,coins:Seq<C>,p:Policy<C,L>,st:m::State<State<C,L>>,i:nat,n:nat)
    ensures ({
        let d=driver(p,coins);let cut=before(cs,coins,p,st,i,n);let remaining=left(cs,coins,p,st,i,n);
        m::run(cs,d,st,n)==m::run(cs,d,cut,remaining) && remaining<=n &&
        (remaining>0 && !cut.local.role.contains_key(i) ==> (p.choose)(cut.local.public).is_none())
    }),decreases n,
{
    if n>0 && !st.local.role.contains_key(i){if let Some(a)=(p.choose)(st.local.public){
        resume(cs,coins,p,m::step(cs,driver(p,coins),st,command(p,st.local,a)),i,(n-1) as nat);
    }}
}
pub proof fn unbiased<C,L>(cs:Seq<m::Channel>,ds:Seq<m::Channel>,coins:Seq<C>,other_coins:Seq<C>,p:Policy<C,L>,
    st:m::State<State<C,L>>,i:nat,n:nat)
    requires other(cs,ds,i),other(coins,other_coins,i),
    ensures before(cs,coins,p,st,i,n)==before(ds,other_coins,p,st,i,n),
        left(cs,coins,p,st,i,n)==left(ds,other_coins,p,st,i,n),decreases n,
{
    if n>0 && !st.local.role.contains_key(i){if let Some(a)=(p.choose)(st.local.public){
        neutral(cs,ds,coins,other_coins,p,st,a,i);
        unbiased(cs,ds,coins,other_coins,p,m::step(cs,driver(p,coins),st,command(p,st.local,a)),i,(n-1) as nat);
    }}
}
pub proof fn dormant<C,L>(cs:Seq<m::Channel>,ds:Seq<m::Channel>,coins:Seq<C>,p:Policy<C,L>,st:m::State<State<C,L>>,i:nat,n:nat)
    requires other(cs,ds,i),chosen(st.local,i,Role::Corrupt),
    ensures m::run(cs,driver(p,coins),st,n)==m::run(ds,driver(p,coins),st,n),decreases n,
{
    if n>0 {if let Some(a)=(p.choose)(st.local.public){
        let d=driver(p,coins);let cmd=command(p,st.local,a);
        assert forall|e:m::Event|chosen(#[trigger] accept(coins,p,st.local,a,e),i,Role::Corrupt) by{persistent(coins,p,st.local,a,e,i);}
        match cmd {m::Command::Launch(j)=>{assert(j!=i);},m::Command::Submit(j,_,_)=>{assert(j!=i);},m::Command::Local=>{}}
        let next=m::step(cs,d,st,cmd);assert(next==m::step(ds,d,st,cmd));
        dormant(cs,ds,coins,p,next,i,(n-1) as nat);
    }}
}
// Once honest, the hypothetical corrupt-client coins cannot affect even the final vote.
pub proof fn private_coins<C,L>(cs:Seq<m::Channel>,x:Seq<C>,y:Seq<C>,p:Policy<C,L>,st:m::State<State<C,L>>,i:nat,n:nat)
    requires other(x,y,i),chosen(st.local,i,Role::Honest),
    ensures m::run(cs,driver(p,x),st,n)==m::run(cs,driver(p,y),st,n),decreases n,
{
    if n>0 {if let Some(a)=(p.choose)(st.local.public){
        let cmd=command(p,st.local,a);
        assert forall|e:m::Event|{let v=#[trigger] accept(x,p,st.local,a,e);
            v==accept(y,p,st.local,a,e) && chosen(v,i,Role::Honest)} by{persistent(x,p,st.local,a,e,i);}
        let next=m::step(cs,driver(p,x),st,cmd);
        match cmd{m::Command::Launch(_)=>{},m::Command::Submit(_,_,_)=>{},m::Command::Local=>{}}
        assert(next==m::step(cs,driver(p,y),st,cmd));private_coins(cs,x,y,p,next,i,(n-1) as nat);
    }}
}
pub proof fn corrupt_callback<C,L>(coins:Seq<C>,p:Policy<C,L>,s:State<C,L>,i:nat,b:Seq<u8>)
    requires chosen(s,i,Role::Corrupt),s.locals.contains_key(i),
    ensures ({let(v,out)=(p.peer)(i,s.locals[i],b,s.public);
        let n=accept(coins,p,s,Action::Peer(i,b),m::Event::Local);
        n.locals==s.locals.insert(i,v) && n.public==s.public.push(Event::CorruptStep(i,v,out)) && n.role==s.role}),
{}
pub open spec fn score<N:noise::Primitives,C,L>(s:h::Roster,p:Policy<C,L>,coins:Seq<C>,fuel:nat,bit:bool)->nat {
    h::score::<N,_>(s,seq![],driver(p,coins),initial(),fuel,bit)
}
pub open spec fn priced<N:noise::Primitives,C,L>(s:h::Roster,p:Policy<C,L>,coins:Seq<C>,fuel:nat,d:nat,caps:Seq<nat>)->bool {
    let drv=driver(p,coins);let init=initial();
    coins.len()==s.len() && h::valid::<N,_>(s,seq![],drv,init,fuel) && normalized::priced::<N,_>(s,seq![],drv,init,fuel,d,caps)
}
pub proof fn fixed_coins<N:noise::Primitives,C,L>(s:h::Roster,p:Policy<C,L>,coins:Seq<C>,fuel:nat,d:nat,caps:Seq<nat>)
    requires priced::<N,_,_>(s,p,coins,fuel,d,caps),d>0,two::scale()>0,
    ensures d*traffic::dist(score::<N,_,_>(s,p,coins,fuel,true),score::<N,_,_>(s,p,coins,fuel,false))
        <=support::mass(h::laws(s))*prices::total(caps),
{normalized::comparison::<N,_>(s,driver(p,coins),initial(),fuel,d,caps);}

// Each candidate's ordinary-participant coins have their own finite weighted law.
// This product is outside the independent row integration in score.
pub type Law<C>=Seq<(C,nat)>;
pub open spec fn sum<C>(row:Law<C>,f:spec_fn(C)->nat)->nat decreases row.len(){
    if row.len()==0{0}else{sum(row.drop_last(),f)+row.last().1*f(row.last().0)}
}
pub open spec fn units<C>()->spec_fn(C)->nat{|_:C|1nat}
pub open spec fn mass<C>(rows:Seq<Law<C>>)->nat decreases rows.len(){
    if rows.len()==0{1}else{sum(rows[0],units())*mass(rows.skip(1))}
}
pub open spec fn integrate<C>(rows:Seq<Law<C>>,prefix:Seq<C>,f:spec_fn(Seq<C>)->nat)->nat
    decreases rows.len(),if rows.len()==0{0nat}else{rows[0].len()} {
    if rows.len()==0{f(prefix)}else if rows[0].len()==0{0}else{
        let row=rows[0];let(x,w)=row.last();
        integrate(rows.update(0,row.drop_last()),prefix,f)+w*integrate(rows.skip(1),prefix.push(x),f)
    }
}
pub open spec fn supported<C>(rows:Seq<Law<C>>,prefix:Seq<C>,ok:spec_fn(Seq<C>)->bool)->bool decreases rows.len(){
    if rows.len()==0{ok(prefix)}else{
        forall|j:int|0<=j<rows[0].len() && #[trigger] rows[0][j].1>0 ==> supported(rows.skip(1),prefix.push(rows[0][j].0),ok)
    }
}
proof fn combine(a:nat,b:nat,x:nat,y:nat,w:nat,n:nat,d:nat,cap:nat)
    requires d*traffic::dist(a,b)<=n*cap,d*traffic::dist(x,y)<=cap || w==0,
    ensures d*traffic::dist(a+w*x,b+w*y)<=(n+w)*cap,
{
    let v=traffic::dist(a,b);let u=traffic::dist(x,y);let t=traffic::dist(a+w*x,b+w*y);
    assert(t<=v+w*u) by(nonlinear_arith) requires a<=b+v,b<=a+v,x<=y+u,y<=x+u,t==if a+w*x>b+w*y{(a+w*x-b-w*y) as nat}else{(b+w*y-a-w*x) as nat};
    assert(d*t<=(n+w)*cap) by(nonlinear_arith) requires t<=v+w*u,d*v<=n*cap,d*u<=cap || w==0;
}
proof fn product<C>(rows:Seq<Law<C>>,prefix:Seq<C>,a:spec_fn(Seq<C>)->nat,b:spec_fn(Seq<C>)->nat,d:nat,cap:nat)
    requires supported(rows,prefix,|coins:Seq<C>|d*traffic::dist(a(coins),b(coins))<=cap),
    ensures d*traffic::dist(integrate(rows,prefix,a),integrate(rows,prefix,b))<=mass(rows)*cap,
    decreases rows.len(),if rows.len()==0{0nat}else{rows[0].len()},
{
    if rows.len()>0 && rows[0].len()>0{
        let row=rows[0];let(x,w)=row.last();let pre=rows.update(0,row.drop_last());let rest=rows.skip(1);
        let ok=|coins:Seq<C>|d*traffic::dist(a(coins),b(coins))<=cap;
        assert(pre.skip(1) =~= rest);
        assert forall|j:int|0<=j<pre[0].len() && #[trigger] pre[0][j].1>0 implies supported(rest,prefix.push(pre[0][j].0),ok) by{
            assert(pre[0][j]==row[j]);
        }
        product(pre,prefix,a,b,d,cap);
        if w>0{product(rest,prefix.push(x),a,b,d,cap);}
        let n=sum(pre[0],units());let rm=mass(rest);
        assert(mass(pre)==n*rm);assert(mass(rows)==(n+w)*rm);
        assert(mass(pre)*cap==n*(rm*cap) && mass(rows)*cap==(n+w)*(rm*cap)) by(nonlinear_arith)
            requires mass(pre)==n*rm,mass(rows)==(n+w)*rm;
        combine(integrate(pre,prefix,a),integrate(pre,prefix,b),integrate(rest,prefix.push(x),a),
            integrate(rest,prefix.push(x),b),w,n,d,rm*cap);
        assert(integrate(rows,prefix,a)==integrate(pre,prefix,a)+w*integrate(rest,prefix.push(x),a));
        assert(integrate(rows,prefix,b)==integrate(pre,prefix,b)+w*integrate(rest,prefix.push(x),b));
        assert(d*traffic::dist(integrate(rows,prefix,a),integrate(rows,prefix,b))<=mass(rows)*cap);
    }else if rows.len()>0{
        assert(sum(rows[0],units())==0);assert(mass(rows)==0);
        assert(integrate(rows,prefix,a)==0 && integrate(rows,prefix,b)==0 && traffic::dist(0,0)==0);
        assert(d*traffic::dist(integrate(rows,prefix,a),integrate(rows,prefix,b))<=mass(rows)*cap) by(nonlinear_arith)
            requires traffic::dist(integrate(rows,prefix,a),integrate(rows,prefix,b))==0,mass(rows)==0;
    }else{assert(mass(rows)==1);assert(d*traffic::dist(a(prefix),b(prefix))<=cap);
        assert(integrate(rows,prefix,a)==a(prefix) && integrate(rows,prefix,b)==b(prefix));
        assert(mass(rows)*cap==cap) by(nonlinear_arith) requires mass(rows)==1;
        assert(d*traffic::dist(integrate(rows,prefix,a),integrate(rows,prefix,b))<=mass(rows)*cap);
    }
}
proof fn widen<C>(rows:Seq<Law<C>>,prefix:Seq<C>,p:spec_fn(Seq<C>)->bool,q:spec_fn(Seq<C>)->bool)
    requires supported(rows,prefix,p),forall|s:Seq<C>|#[trigger] p(s) ==> q(s),
    ensures supported(rows,prefix,q),decreases rows.len(),
{
    if rows.len()>0{assert forall|j:int|0<=j<rows[0].len() && #[trigger] rows[0][j].1>0 implies supported(rows.skip(1),prefix.push(rows[0][j].0),q) by{
        widen(rows.skip(1),prefix.push(rows[0][j].0),p,q);
    }}
}
pub proof fn application<N:noise::Primitives,C,L>(s:h::Roster,p:Policy<C,L>,rows:Seq<Law<C>>,fuel:nat,d:nat,caps:Seq<nat>)
    requires rows.len()==s.len(),d>0,two::scale()>0,supported(rows,seq![],|cs:Seq<C>|priced::<N,C,L>(s,p,cs,fuel,d,caps)),
    ensures ({
        let left=|cs:Seq<C>|score::<N,C,L>(s,p,cs,fuel,true);let right=|cs:Seq<C>|score::<N,C,L>(s,p,cs,fuel,false);
        d*traffic::dist(integrate(rows,seq![],left),integrate(rows,seq![],right))
            <=mass(rows)*(support::mass(h::laws(s))*prices::total(caps))
    }),
{
    let left=|cs:Seq<C>|score::<N,C,L>(s,p,cs,fuel,true);let right=|cs:Seq<C>|score::<N,C,L>(s,p,cs,fuel,false);
    let ok=|cs:Seq<C>|priced::<N,C,L>(s,p,cs,fuel,d,caps);
    let cap=support::mass(h::laws(s))*prices::total(caps);
    let goal=|cs:Seq<C>|d*traffic::dist(left(cs),right(cs))<=cap;
    assert forall|cs:Seq<C>|#[trigger] ok(cs) implies goal(cs) by{fixed_coins::<N,_,_>(s,p,cs,fuel,d,caps);}
    widen(rows,seq![],ok,goal);product(rows,seq![],left,right,d,cap);
}
}
