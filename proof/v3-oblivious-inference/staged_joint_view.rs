//! Addressed staged FIFO in the adaptive joint experiment.
use crate::{joint as j, mailbox_pipe as fifo, staged_receipt_gate as gate};
use vstd::prelude::*;

verus! {

// U retains every other environment operation. Only the optional addressed
// probe is interpreted here. Other actual deliveries (including to other
// recipients) remain private, in their original order around the FIFO reply.
pub type Request<U> = (U,Option<(j::Address,fifo::Probe)>);
pub struct Delivery<P> {
    pub cuts:Seq<gate::WriterCut>, pub result:fifo::Return, pub public:P,
    pub before:Seq<j::PrivateReply>, pub after:Seq<j::PrivateReply>,
}
pub type Driver<M,U,A,C,P> = spec_fn(M,Request<U>,A,C)->(M,Delivery<P>);
pub struct State<M> {
    pub machine:M, pub cuts:Seq<gate::WriterCut>, pub times:gate::Times,
    pub body:Seq<u8>, pub pos:nat,
}
// The joint game's reply alphabet is application-specific. Quantifying over
// every rendering also permits a lossless private encoding of syscall replies.
// The accepted body, cursor, internal cuts and reply are never arguments to
// the host strategy. The backend supplies the original host-visible residual.
pub type Render = spec_fn(fifo::Reply)->j::Reply;
pub open spec fn selected<U>(owner:j::Address,u:Request<U>)->Option<fifo::Probe> {
    match u.1 {Some((address,q)) if address==owner=>Some(q),_=>None}
}
pub open spec fn snapshot<M,P>(s:State<M>,d:Delivery<P>)->gate::Writers {
    gate::writers(s.cuts+d.cuts,s.times,s.body)
}
pub open spec fn sample<M,P>(s:State<M>,d:Delivery<P>,q:Option<fifo::Probe>)->Option<fifo::Reply> {
    match q {None=>None,Some(op)=>fifo::row(fifo::Step{metadata:(),result:d.result,
        pipe:gate::sampled_pipe(snapshot(s,d))},s.pos,s.body,op).1}
}
pub open spec fn replies(owner:j::Address,render:Render,r:Option<fifo::Reply>)->Seq<j::PrivateReply> {
    match r {None=>seq![],Some(x)=>seq![j::PrivateReply{address:owner,reply:render(x)}]}
}
pub open spec fn world<M,U,A,C,P>(owner:j::Address,drive:Driver<M,U,A,C,P>,render:Render)
    ->j::World<State<M>,C,P,Request<U>,A> {
    |s:State<M>,u:Request<U>,a:A,c:C| {
        let (m,d)=drive(s.machine,u,a,c);
        let r=sample(s,d,selected(owner,u));
        (State{machine:m,cuts:s.cuts+d.cuts,times:s.times,body:s.body,pos:s.pos+fifo::consumed(r)},
            d.public,d.before+replies(owner,render,r)+d.after)
    }
}

// Internal writer actions between externally visible operations use no joint
// rounds. Moving the same internal prefix into the continuation leaves the
// world transition identical, including the output and the retained state.
pub proof fn hidden_prefix<M,P>(s:State<M>,d:Delivery<P>,hidden:Seq<gate::WriterCut>,
    q:Option<fifo::Probe>)
    ensures ({
        let moved=State{cuts:s.cuts+hidden,..s};
        let batched=Delivery{cuts:hidden+d.cuts,..d};
        &&& snapshot(moved,d)==snapshot(s,batched)
        &&& sample(moved,d,q)==sample(s,batched,q)
        &&& moved.cuts+d.cuts==s.cuts+batched.cuts
    })
{
    assert((s.cuts+hidden)+d.cuts =~= s.cuts+(hidden+d.cuts));
}

pub open spec fn sampled_match<M,P>(s:State<M>,t:State<M>,d:Delivery<P>,e:Delivery<P>,
    q:Option<fifo::Probe>)->bool {
    match q {None=>true,Some(op)=>{
        let x=gate::probe_shape(snapshot(s,d),s.pos,s.body.len(),op,d.result);
        let y=gate::probe_shape(snapshot(t,e),t.pos,t.body.len(),op,e.result);
        &&& x==y
        &&& s.body.subrange(s.pos as int,(s.pos+gate::width(x)) as int)
              ==t.body.subrange(t.pos as int,(t.pos+gate::width(y)) as int)
    }}
}
pub proof fn sample_agrees<M,P>(s:State<M>,t:State<M>,d:Delivery<P>,e:Delivery<P>,
    q:Option<fifo::Probe>)
    requires s.pos<=s.body.len(),t.pos<=t.body.len(),sampled_match(s,t,d,e,q),
    ensures sample(s,d,q)==sample(t,e,q),
        s.pos+fifo::consumed(sample(s,d,q))<=s.body.len(),
        t.pos+fifo::consumed(sample(t,e,q))<=t.body.len(),
{
    if let Some(op)=q {
        gate::sampled_width(snapshot(s,d),s.pos,s.body,op,d.result,());
        gate::sampled_width(snapshot(t,e),t.pos,t.body,op,e.result,());
        if let Some(crate::checked_slot_reconstruction::ReadShape::Bytes(n))=
            gate::probe_shape(snapshot(s,d),s.pos,s.body.len(),op,d.result) {
            assert(s.body.subrange(s.pos as int,(s.pos+n) as int)
                ==t.body.subrange(t.pos as int,(t.pos+n) as int));
        }
    }
}

// A wrong-address probe or host-only round cannot consume this owner's bytes.
// The backend still emits the actual public observation and other deliveries.
pub proof fn addressed_round<M,U,A,C,P>(owner:j::Address,drive:Driver<M,U,A,C,P>,render:Render,
    host:j::Host<P,A>,s:State<M>,h:j::History<P>,cmd:(Request<U>,j::Bytes),coin:C)
    ensures ({
        let a=host(j::host_history(h),cmd.1);
        let d=drive(s.machine,cmd.0,a,coin).1;
        let x=j::advance(world(owner,drive,render),host,s,h,cmd,coin);
        &&& x.1.public==d.public && x.1.signal==cmd.1
        &&& match cmd.0.1 {
            Some((addr,q)) if addr==owner=>{
                let r=sample(s,d,Some(q));
                &&& x.1.private==d.before+replies(addr,render,r)+d.after
                &&& x.0.pos==s.pos+fifo::consumed(r)
            },
            _=>x.1.private==d.before+d.after && x.0.pos==s.pos,
        }
    })
{
    let d=drive(s.machine,cmd.0,host(j::host_history(h),cmd.1),coin).1;
    assert(d.before+Seq::<j::PrivateReply>::empty() =~= d.before);
}

// Stop at the first unmet sufficient comparison. A horizon difference costs
// nothing when the private environment already stopped. On a host-only or
// other-address operation, neither hidden pipe state nor body is compared.
pub open spec fn credit<M,U,A,C,P>(owner:j::Address,dl:Driver<M,U,A,C,P>,dr:Driver<M,U,A,C,P>,
    render:Render,env:j::Env<P,Request<U>>,host:j::Host<P,A>,s:State<M>,t:State<M>,
    h:j::History<P>,lc:Seq<C>,rc:Seq<C>)->bool decreases lc.len() {
    if lc.len()==0 && rc.len()==0 {true}
    else {match env(h) {None=>true,Some(cmd)=>{
        if lc.len()==0 || rc.len()==0 {false} else {
            let a=host(j::host_history(h),cmd.1);
            let d=dl(s.machine,cmd.0,a,lc[0]).1;
            let e=dr(t.machine,cmd.0,a,rc[0]).1;
            let x=j::advance(world(owner,dl,render),host,s,h,cmd,lc[0]);
            let y=j::advance(world(owner,dr,render),host,t,h,cmd,rc[0]);
            &&& d.public==e.public && d.before==e.before && d.after==e.after
            &&& sampled_match(s,t,d,e,selected(owner,cmd.0))
            &&& credit(owner,dl,dr,render,env,host,x.0,y.0,h.push(x.1),lc.skip(1),rc.skip(1))
        }
    }}}
}

pub proof fn stopped_joint<M,U,A,C,P>(owner:j::Address,dl:Driver<M,U,A,C,P>,dr:Driver<M,U,A,C,P>,
    render:Render,env:j::Env<P,Request<U>>,host:j::Host<P,A>,s:State<M>,t:State<M>,
    h:j::History<P>,lc:Seq<C>,rc:Seq<C>)
    requires s.pos<=s.body.len(),t.pos<=t.body.len(),credit(owner,dl,dr,render,env,host,s,t,h,lc,rc),
    ensures j::run(world(owner,dl,render),env,host,s,h,lc)==j::run(world(owner,dr,render),env,host,t,h,rc),
    decreases lc.len(),
{
    if lc.len()>0 || rc.len()>0 {
        if let Some(cmd)=env(h) {
            let a=host(j::host_history(h),cmd.1);
            let d=dl(s.machine,cmd.0,a,lc[0]).1;
            let e=dr(t.machine,cmd.0,a,rc[0]).1;
            sample_agrees(s,t,d,e,selected(owner,cmd.0));
            let x=j::advance(world(owner,dl,render),host,s,h,cmd,lc[0]);
            let y=j::advance(world(owner,dr,render),host,t,h,cmd,rc[0]);
            assert(x.1==y.1);
            stopped_joint(owner,dl,dr,render,env,host,x.0,y.0,h.push(x.1),lc.skip(1),rc.skip(1));
        }
    }
}

pub proof fn private_case_test<K,M,U,A,C,P>(k:K,l:K,owner:j::Address,
    dl:Driver<M,U,A,C,P>,dr:Driver<M,U,A,C,P>,render:Render,
    env:spec_fn(K)->j::Env<P,Request<U>>,host:j::Host<P,A>,test:spec_fn(K,j::History<P>)->bool,
    s:State<M>,t:State<M>,h:j::History<P>,lc:Seq<C>,rc:Seq<C>)
    requires s.pos<=s.body.len(),t.pos<=t.body.len(),
    ensures test(k,j::run(world(owner,dl,render),env(k),host,s,h,lc))
        !=test(l,j::run(world(owner,dr,render),env(l),host,t,h,rc))
        ==> k!=l || !credit(owner,dl,dr,render,env(k),host,s,t,h,lc,rc),
{
    if k==l && credit(owner,dl,dr,render,env(k),host,s,t,h,lc,rc) {
        stopped_joint(owner,dl,dr,render,env(k),host,s,t,h,lc,rc);
    }
}

pub struct Draw<K,M,C> {pub case:K,pub start:State<M>,pub coins:Seq<C>}
pub open spec fn bit<K,M,U,A,C,P>(owner:j::Address,d:Driver<M,U,A,C,P>,render:Render,
    env:spec_fn(K)->j::Env<P,Request<U>>,host:j::Host<P,A>,test:spec_fn(K,j::History<P>)->bool,
    x:Draw<K,M,C>)->real {
    if test(x.case,j::run(world(owner,d,render),env(x.case),host,x.start,seq![],x.coins)) {1real} else {0real}
}
pub open spec fn charge<K,M,U,A,C,P>(owner:j::Address,dl:Driver<M,U,A,C,P>,dr:Driver<M,U,A,C,P>,
    render:Render,env:spec_fn(K)->j::Env<P,Request<U>>,host:j::Host<P,A>,x:Draw<K,M,C>,y:Draw<K,M,C>)->real {
    if x.case==y.case && x.start.pos<=x.start.body.len() && y.start.pos<=y.start.body.len() &&
        credit(owner,dl,dr,render,env(x.case),host,x.start,y.start,seq![],x.coins,y.coins) {0real} else {1real}
}

// Each marginal retains its joint law of private state, body, schedule, clock
// and coins. Unmatched mass and pairs without local credit pay unit cost.
pub proof fn joint_advantage<K,M,U,A,C,P>(owner:j::Address,dl:Driver<M,U,A,C,P>,dr:Driver<M,U,A,C,P>,
    render:Render,env:spec_fn(K)->j::Env<P,Request<U>>,host:j::Host<P,A>,test:spec_fn(K,j::History<P>)->bool,
    left:spec_fn(nat)->Draw<K,M,C>,right:spec_fn(nat)->Draw<K,M,C>,
    na:nat,nb:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,w:spec_fn(nat)->real,
    li:spec_fn(nat)->nat,ri:spec_fn(nat)->nat)
    requires crate::read_risk::sum(na,p)==1real,crate::read_risk::sum(nb,q)==1real,
        forall|i:nat|i<na ==> crate::read_risk::projected_mass(m,w,li,i)<=#[trigger] p(i),
        forall|i:nat|i<nb ==> crate::read_risk::projected_mass(m,w,ri,i)<=#[trigger] q(i),
        forall|i:nat|i<m ==> #[trigger] w(i)>=0real && li(i)<na && ri(i)<nb,
    ensures ({
        let x=|i:nat|bit(owner,dl,render,env,host,test,left(i));
        let y=|i:nat|bit(owner,dr,render,env,host,test,right(i));
        let cost=|k:nat|charge(owner,dl,dr,render,env,host,left(li(k)),right(ri(k)));
        let gap=crate::read_risk::avg(na,p,x)-crate::read_risk::avg(nb,q,y);
        let limit=1real-crate::read_risk::avg(m,w,|i:nat|1real-cost(i));
        -limit<=gap<=limit
    })
{
    let x=|i:nat|bit(owner,dl,render,env,host,test,left(i));
    let y=|i:nat|bit(owner,dr,render,env,host,test,right(i));
    let cost=|k:nat|charge(owner,dl,dr,render,env,host,left(li(k)),right(ri(k)));
    assert forall|k:nat|k<m implies #[trigger] w(k)>=0real && li(k)<na && ri(k)<nb
        && -cost(k)<=x(li(k))-y(ri(k))<=cost(k) by {
        assert(w(k)>=0real);
        if cost(k)==0real {
            let a=left(li(k));let b=right(ri(k));
            private_case_test(a.case,b.case,owner,dl,dr,render,env,host,test,a.start,b.start,seq![],a.coins,b.coins);
        }
    }
    crate::read_risk::transport_bound(na,nb,m,p,q,w,li,ri,x,y,cost);
}

} // verus!

verus! {
// Integer cuts relative to one clock origin in each arm. Endpoints include the
// actual kernel effect. A missing publication denotes a completed empty write.
pub struct Window {pub lo:int,pub hi:int}
pub struct PipeWindows {pub publish:Option<Window>,pub close:Window}
pub open spec fn ordered_windows(w:PipeWindows)->bool {
    w.close.lo<=w.close.hi && (w.publish matches Some(p) ==> p.lo<=p.hi &&
        p.lo<=w.close.lo && p.hi<=w.close.hi)
}
pub open spec fn kernel_cuts(w:PipeWindows,p:Option<int>,c:int)->bool {
    w.close.lo<=c<=w.close.hi && match (w.publish,p) {
        (Some(b),Some(t))=>b.lo<=t<=b.hi && t<=c,
        (None,None)=>true,
        _=>false,
    }
}
// Earliest shared schedule for two completed pipe histories. The upper
// endpoint includes the extra tick allowed by the raw sampling convention.
pub open spec fn later_cut(a:int,b:int)->int {if a>b {a} else {b}}
pub open spec fn earliest_joint(l:PipeWindows,r:PipeWindows)->Option<(Option<int>,int)> {
    let c=later_cut(l.close.lo,r.close.lo);
    match (l.publish,r.publish) {
        (None,None)=>if c<=l.close.hi && c<=r.close.hi {Some((None,c))} else {None},
        (Some(a),Some(b))=>{
            let p=later_cut(a.lo,b.lo);
            let end=later_cut(p,c);
            if p<=a.hi && p<=b.hi && end<=l.close.hi && end<=r.close.hi {Some((Some(p),end))} else {None}
        },
        _=>None,
    }
}
pub proof fn exact_joint_effects(l:PipeWindows,r:PipeWindows)
    ensures ({
        let w=earliest_joint(l,r);
        &&& w.is_some() == (exists|p:Option<int>,c:int| #[trigger] kernel_cuts(l,p,c) && kernel_cuts(r,p,c))
        &&& w matches Some((p,c)) ==> kernel_cuts(l,p,c) && kernel_cuts(r,p,c)
    })
{
    if let Some((p,c))=earliest_joint(l,r) {
        assert(kernel_cuts(l,p,c) && kernel_cuts(r,p,c));
    }
}

// Difference in a cutoff-relative effect minus d is its receipt-relative
// difference, where d is genuine receipt offset minus cover receipt offset.
pub open spec fn origin_low(d:int)->int { if d<0 {d} else {0} }
pub open spec fn origin_high(d:int)->int { later_cut(d,0) }
pub open spec fn origin_error(l:Window,r:Window,d:int)->int {
    later_cut((origin_high(d)-origin_low(d)+1)/2,
        later_cut(l.lo-r.hi-origin_low(d), origin_high(d)-(l.hi-r.lo)))
}
pub open spec fn origin_fit(x:int,y:int,d:int,e:int)->bool {
    -e<=x-y<=e && -e<=x-y-d<=e
}
pub open spec fn origin_witness(l:Window,r:Window,d:int,e:int)->(int,int) {
    (later_cut(l.lo,r.lo+origin_high(d)-e),later_cut(r.lo,l.lo-origin_low(d)-e))
}
pub proof fn origin_lower_bound(l:Window,r:Window,d:int,x:int,y:int,e:int)
    requires l.lo<=x<=l.hi, r.lo<=y<=r.hi, origin_fit(x,y,d,e),
    ensures origin_error(l,r,d)<=e,
{}
pub open spec fn pipe_origin_error(l:PipeWindows,r:PipeWindows,d:int)->int {
    let close=origin_error(l.close,r.close,d);
    match (l.publish,r.publish) {
        (Some(a),Some(b))=>later_cut(close,origin_error(a,b,d)),
        _=>close,
    }
}
pub proof fn pipe_origin_lower_bound(l:PipeWindows,r:PipeWindows,d:int,e:int,
    lp:Option<int>,rp:Option<int>,lc:int,rc:int)
    requires kernel_cuts(l,lp,lc), kernel_cuts(r,rp,rc),
        lp.is_some()==rp.is_some(), origin_fit(lc,rc,d,e),
        lp.is_some() ==> origin_fit(lp.unwrap(),rp.unwrap(),d,e),
    ensures pipe_origin_error(l,r,d)<=e,
{
    origin_lower_bound(l.close,r.close,d,lc,rc,e);
    if let (Some(a),Some(b))=(l.publish,r.publish) {
        origin_lower_bound(a,b,d,lp.unwrap(),rp.unwrap(),e);
    }
}
// Any feasible tolerance bounds each effect's optimum from below. At the
// maximum of those optima the constructed witnesses coexist in each epoch.
pub proof fn ordered_origin_witness(l:PipeWindows,r:PipeWindows,d:int)
    requires ordered_windows(l), ordered_windows(r), l.publish.is_some()==r.publish.is_some(),
    ensures ({
        let e=pipe_origin_error(l,r,d);
        let (x,y)=origin_witness(l.close,r.close,d,e);
        let p=match (l.publish,r.publish) {
            (Some(a),Some(b))=>Some(origin_witness(a,b,d,e)),
            _=>None,
        };
        &&& origin_fit(x,y,d,e)
        &&& p matches Some((g,c)) ==> origin_fit(g,c,d,e)
        &&& kernel_cuts(l,match p {Some(v)=>Some(v.0),None=>None},x)
        &&& kernel_cuts(r,match p {Some(v)=>Some(v.1),None=>None},y)
    })
{}

// Every epoch contributes two upper constraints on role-independent timer
// constants. Even if a different epoch attains each minimum, taking them
// together gives the latest prediction compatible with every upper endpoint.
pub open spec fn timer_prediction(floor:int,delay:int,receipt:int)->int {
    later_cut(floor,receipt+delay)
}
pub open spec fn timer_within(n:nat,offset:spec_fn(nat)->int,bracket:spec_fn(nat)->Window,
    f:int,b:int)->bool {
    f>=0 && b>=0 && forall|i:nat| i<n ==>
        #[trigger] bracket(i).lo<=timer_prediction(f,b,offset(i))<=bracket(i).hi
}
pub proof fn exact_timer_fit(n:nat,offset:spec_fn(nat)->int,bracket:spec_fn(nat)->Window,
    floor:int,delay:int,i_floor:nat,i_delay:nat)
    requires i_floor<n, i_delay<n, floor==bracket(i_floor).hi,
        delay==bracket(i_delay).hi-offset(i_delay),
        forall|i:nat| i<n ==> floor<=#[trigger] bracket(i).hi && delay<=bracket(i).hi-offset(i),
    ensures
        forall|i:nat| i<n ==> timer_prediction(floor,delay,offset(i))<=#[trigger] bracket(i).hi,
        (exists|f:int,b:int| #[trigger] timer_within(n,offset,bracket,f,b))
            == timer_within(n,offset,bracket,floor,delay),
{
    if exists|f:int,b:int| #[trigger] timer_within(n,offset,bracket,f,b) {
        let (f,b)=choose|f:int,b:int| #[trigger] timer_within(n,offset,bracket,f,b);
        assert(bracket(i_floor).lo<=timer_prediction(f,b,offset(i_floor))<=bracket(i_floor).hi);
        assert(bracket(i_delay).lo<=timer_prediction(f,b,offset(i_delay))<=bracket(i_delay).hi);
        assert(f<=floor && b<=delay);
        assert forall|i:nat| i<n implies
            #[trigger] bracket(i).lo<=timer_prediction(floor,delay,offset(i))<=bracket(i).hi by {
            assert(bracket(i).lo<=timer_prediction(f,b,offset(i)));
        }
    }
}

// A covering timer must account for both extremes of every measured bracket.
pub open spec fn covers_cut(w:Window,t:int,e:int)->bool {
    e>=0 && w.hi-e<=t<=w.lo+e
}
pub proof fn covers_every_cut(w:Window,t:int,e:int,x:int)
    requires w.lo<=x<=w.hi, covers_cut(w,t,e),
    ensures t-e<=x<=t+e,
{}
pub open spec fn covering_radius(f:int,b:int,gap:int)->int {
    later_cut(later_cut(-f,-b),(gap+1)/2)
}
// f and b attain the two lower-endpoint minima. The worst high endpoint
// supplies the third witness. Together they characterize the optimum.
pub proof fn optimal_covering_timer(n:nat,offset:spec_fn(nat)->int,w:spec_fn(nat)->Window,
    f:int,b:int,gap:int,i_f:nat,i_b:nat,i_gap:nat,other_f:int,other_b:int,other_e:int)
    requires i_f<n, i_b<n, i_gap<n, f==w(i_f).lo, b==w(i_b).lo-offset(i_b),
        gap==w(i_gap).hi-timer_prediction(f,b,offset(i_gap)),
        forall|i:nat| i<n ==> {
            let v=#[trigger] w(i);
            &&& v.lo<=v.hi && f<=v.lo && b<=v.lo-offset(i)
            &&& v.hi-timer_prediction(f,b,offset(i))<=gap
        },
    ensures ({
        let e=covering_radius(f,b,gap);
        &&& e>=0 && f+e>=0 && b+e>=0
        &&& forall|i:nat| i<n ==> covers_cut(#[trigger] w(i),timer_prediction(f+e,b+e,offset(i)),e)
        &&& other_f>=0 && other_b>=0 && (forall|i:nat| i<n ==>
            covers_cut(#[trigger] w(i),timer_prediction(other_f,other_b,offset(i)),other_e)) ==> other_e>=e
    }),
{
    if other_f>=0 && other_b>=0 && forall|i:nat| i<n ==>
        covers_cut(#[trigger] w(i),timer_prediction(other_f,other_b,offset(i)),other_e) {
        assert(other_f<=f+other_e);
        assert(other_b<=b+other_e);
        assert(w(i_gap).hi-other_e<=timer_prediction(other_f,other_b,offset(i_gap)));
    }
}

pub open spec fn at_effects(s:fifo::Snapshot,at:int,p:Option<int>,c:int)->bool {
    s.appended==(p matches Some(v) && v<=at) && s.closed==(c<=at)
}

// The clock, syscall result and metadata may depend on every prior reply.
// Applying this to actual drivers requires evidence they realize these cuts.
pub proof fn joint_effect_transcript<H>(a:fifo::Driver<H>,b:fifo::Driver<H>,at:spec_fn(fifo::History<H>)->int,
    p:Option<int>,c:int,h:fifo::History<H>,pos:nat,body:Seq<u8>,fuel:nat,reader:fifo::Reader<H>)
    requires forall|k:fifo::History<H>| {
        let x=#[trigger] a(k);let y=#[trigger] b(k);
        &&& x.metadata==y.metadata && x.result==y.result
        &&& at_effects(x.pipe,at(k),p,c) && at_effects(y.pipe,at(k),p,c)
    },
    ensures fifo::transcript(h,pos,body,fuel,reader,a)==fifo::transcript(h,pos,body,fuel,reader,b),
    decreases fuel,
{
    if fuel>0 && reader(h).is_some() {
        let op=reader(h).unwrap();
        let row=fifo::row(a(h),pos,body,op);
        assert(row==fifo::row(b(h),pos,body,op));
        joint_effect_transcript(a,b,at,p,c,h.push(row),pos+fifo::consumed(row.1),body,(fuel-1) as nat,reader);
    }
}

// An effect at either endpoint is visible starting at that integer cut.
// Only the half-open interval [prediction-radius, prediction+radius) is
// ambiguous. A zero-radius effect therefore has no ambiguous cuts.
pub open spec fn timer_band(at:int,t:int,r:int)->bool {t-r<=at<t+r}
pub open spec fn timer_reply_risk<H>(step:fifo::Step<H>,op:fifo::Probe,pos:nat,body:Seq<u8>,
    t:int,p:Option<int>,c:int,pr:int,cr:int)->bool {
    exists|a:bool,b:bool| {
        &&& (a!=step.pipe.appended ==> (p matches Some(pt) && timer_band(t,pt,pr)))
        &&& (b!=step.pipe.closed ==> timer_band(t,c,cr))
        &&& (b && p.is_some() ==> a)
        &&& #[trigger] bracket_reply(pos,body,op,step.result,a,b)!=fifo::row(step,pos,body,op).1
    }
}
pub struct ReceiptTimers {
    pub publish_floor:int, pub publish_delay:int, pub publish_radius:int,
    pub close_floor:int, pub close_delay:int, pub close_radius:int,
}
pub open spec fn valid_timers(r:ReceiptTimers)->bool {
    0<=r.publish_floor<=r.close_floor && 0<=r.publish_delay<=r.close_delay
        && r.publish_radius>=0 && r.close_radius>=0
}
pub open spec fn predicted_publish(r:ReceiptTimers,receipt:int,nonempty:bool)->Option<int> {
    if nonempty {Some(timer_prediction(r.publish_floor,r.publish_delay,receipt))} else {None}
}
pub open spec fn predicted_close(r:ReceiptTimers,receipt:int)->int {
    timer_prediction(r.close_floor,r.close_delay,receipt)
}
// Before disclosure neither nominal effect can be visible, even without
// knowing the future receipt time or whether the addressed body is empty.
pub proof fn timer_before_receipt(r:ReceiptTimers,receipt:int,t:int,nonempty:bool)
    requires valid_timers(r), t<receipt,
    ensures t<predicted_close(r,receipt), predicted_publish(r,receipt,nonempty) matches Some(p) ==>
        t<p<=predicted_close(r,receipt),
{}

// Times in gate::State are absolute within each arm. Convert only the
// qualified receipt already present at this prefix to the cutoff clock.
pub open spec fn enrolled_timer_clock(times:gate::Times)->bool {
    times.target>=500_000_000 && times.retirement==times.target+500_000_000 && times.delay==2_000_000
}
pub open spec fn receipt_from_cutoff(w:gate::Writers,times:gate::Times)->Option<(int,bool)> {
    let cutoff=times.target as int-500_000_000;
    match w.stage.receipt {Some((at,bit))=>Some((at as int-cutoff,bit)),None=>None}
}
pub open spec fn timer_round_ok<M,P>(s:State<M>,t:State<M>,d:Delivery<P>,e:Delivery<P>,
    op:fifo::Probe,at:int,r:ReceiptTimers,ap:Option<int>,ac:int)->bool {
    let aw=snapshot(s,d);let bw=snapshot(t,e);
    let a=gate::sampled_pipe(aw);let b=gate::sampled_pipe(bw);
    let notice=receipt_from_cutoff(bw,t.times);
    &&& enrolled_timer_clock(s.times) && enrolled_timer_clock(t.times)
    &&& valid_timers(r) && s.body==t.body && s.pos==t.pos && d.result==e.result
    &&& receipt_from_cutoff(aw,s.times)==notice
    &&& match notice {
        None=>!a.appended && !b.appended && a.closed==b.closed,
        Some((receipt,bit))=>{
            let p=predicted_publish(r,receipt,t.body.len()>0);let c=predicted_close(r,receipt);
            &&& receipt<=at && (!bit ==> t.body.len()==0)
            &&& p.is_some()==ap.is_some() && c-r.close_radius<=ac<=c+r.close_radius
            &&& (p.is_some() ==> p.unwrap()-r.publish_radius<=ap.unwrap()<=p.unwrap()+r.publish_radius
                && ap.unwrap()<=ac)
            &&& at_effects(a,at,ap,ac) && at_effects(b,at,p,c)
            &&& !timer_reply_risk(fifo::Step{metadata:(),result:e.result,pipe:b},op,t.pos,t.body,at,p,c,
                                 r.publish_radius,r.close_radius)
        },
    }
}
pub proof fn timer_joint_probe<M,P>(s:State<M>,t:State<M>,d:Delivery<P>,e:Delivery<P>,
    op:fifo::Probe,at:int,r:ReceiptTimers,ap:Option<int>,ac:int)
    requires s.pos<=s.body.len(),timer_round_ok(s,t,d,e,op,at,r,ap,ac),
    ensures sampled_match(s,t,d,e,Some(op)),
{
    let a=gate::sampled_pipe(snapshot(s,d));let b=gate::sampled_pipe(snapshot(t,e));
    let step=fifo::Step{metadata:(),result:e.result,pipe:b};
    if let Some((receipt,_))=receipt_from_cutoff(snapshot(t,e),t.times) {
        let p=predicted_publish(r,receipt,t.body.len()>0);let c=predicted_close(r,receipt);
        if sample(s,d,Some(op))!=sample(t,e,Some(op)) {
            assert(bracket_reply(t.pos,t.body,op,e.result,a.appended,a.closed)!=fifo::row(step,t.pos,t.body,op).1);
            assert(timer_reply_risk(step,op,t.pos,t.body,at,p,c,r.publish_radius,r.close_radius));
        }
    }
    gate::sampled_width(snapshot(s,d),s.pos,s.body,op,d.result,());
    gate::sampled_width(snapshot(t,e),t.pos,t.body,op,e.result,());
}

// Reached host-only and other-address operations need matching public and
// other deliveries, but impose no evidence requirement on this owner's pipe.
pub open spec fn timer_credit<M,U,A,C,P>(owner:j::Address,dl:Driver<M,U,A,C,P>,dr:Driver<M,U,A,C,P>,
    render:Render,env:j::Env<P,Request<U>>,host:j::Host<P,A>,s:State<M>,t:State<M>,
    h:j::History<P>,lc:Seq<C>,rc:Seq<C>,at:spec_fn(j::History<P>)->int,r:ReceiptTimers,
    ap:Option<int>,ac:int)->bool decreases lc.len() {
    if lc.len()==0 && rc.len()==0 {true} else {match env(h) {None=>true,Some(cmd)=>{
        if lc.len()==0 || rc.len()==0 {false} else {
            let a=host(j::host_history(h),cmd.1);
            let d=dl(s.machine,cmd.0,a,lc[0]).1;
            let e=dr(t.machine,cmd.0,a,rc[0]).1;
            let x=j::advance(world(owner,dl,render),host,s,h,cmd,lc[0]);
            let y=j::advance(world(owner,dr,render),host,t,h,cmd,rc[0]);
            &&& d.public==e.public && d.before==e.before && d.after==e.after
            &&& selected(owner,cmd.0) matches Some(op) ==> timer_round_ok(s,t,d,e,op,at(h),r,ap,ac)
            &&& timer_credit(owner,dl,dr,render,env,host,x.0,y.0,h.push(y.1),lc.skip(1),rc.skip(1),
                at,r,ap,ac)
        }
    }}}
}
pub proof fn stopped_timer_joint<M,U,A,C,P>(owner:j::Address,dl:Driver<M,U,A,C,P>,dr:Driver<M,U,A,C,P>,
    render:Render,env:j::Env<P,Request<U>>,host:j::Host<P,A>,s:State<M>,t:State<M>,
    h:j::History<P>,lc:Seq<C>,rc:Seq<C>,at:spec_fn(j::History<P>)->int,r:ReceiptTimers,
    ap:Option<int>,ac:int)
    requires s.pos<=s.body.len(),t.pos<=t.body.len(),
        timer_credit(owner,dl,dr,render,env,host,s,t,h,lc,rc,at,r,ap,ac),
    ensures credit(owner,dl,dr,render,env,host,s,t,h,lc,rc),
        j::run(world(owner,dl,render),env,host,s,h,lc)==j::run(world(owner,dr,render),env,host,t,h,rc),
    decreases lc.len(),
{
    if (lc.len()>0 || rc.len()>0) && env(h).is_some() {
        let cmd=env(h).unwrap();
        let a=host(j::host_history(h),cmd.1);
        let d=dl(s.machine,cmd.0,a,lc[0]).1;
        let e=dr(t.machine,cmd.0,a,rc[0]).1;
        if let Some(op)=selected(owner,cmd.0) {
            timer_joint_probe(s,t,d,e,op,at(h),r,ap,ac);
        }
        sample_agrees(s,t,d,e,selected(owner,cmd.0));
        let x=j::advance(world(owner,dl,render),host,s,h,cmd,lc[0]);
        let y=j::advance(world(owner,dr,render),host,t,h,cmd,rc[0]);
        assert(x.1==y.1);
        stopped_timer_joint(owner,dl,dr,render,env,host,x.0,y.0,h.push(y.1),lc.skip(1),rc.skip(1),
            at,r,ap,ac);
    }
    stopped_joint(owner,dl,dr,render,env,host,s,t,h,lc,rc);
}

pub open spec fn phase(w:PipeWindows,at:int,appended:bool,closed:bool)->bool {
    (if closed {w.close.lo<=at} else {at<w.close.hi}) && match w.publish {
        None=>!appended,
        Some(p)=> (if appended {p.lo<=at} else {at<p.hi}) && (closed ==> appended)
    }
}
pub proof fn exact_pipe_phase(w:PipeWindows,at:int,a:bool,c:bool)
    requires ordered_windows(w),
    ensures phase(w,at,a,c)==(exists|p:Option<int>,t:int| #[trigger] kernel_cuts(w,p,t)
        && a==(p matches Some(v) && v<=at) && c==(t<=at)),
{
    if phase(w,at,a,c) {
        let p=match w.publish {Some(b)=>Some(if a {b.lo} else {b.hi}),None=>None};
        let t=if c {w.close.lo} else {w.close.hi};
        assert(kernel_cuts(w,p,t));
    }
}
pub open spec fn bracket_reply(pos:nat,body:Seq<u8>,op:fifo::Probe,r:fifo::Return,
    appended:bool,closed:bool)->Option<fifo::Reply> {
    fifo::row(fifo::Step{metadata:(),result:r,
        pipe:fifo::Snapshot{owner:Seq::empty(),appended,closed}},pos,body,op).1
}

// At this reached operation, clock intervals may differ and either kernel
// cut may be ambiguous. Compare every feasible pair of FIFO replies.
pub proof fn windowed_joint_probe<M,P>(s:State<M>,t:State<M>,d:Delivery<P>,e:Delivery<P>,
    l:PipeWindows,r:PipeWindows,lt:int,rt:int,op:fifo::Probe,
    lp:Option<int>,lc:int,rp:Option<int>,rc:int)
    requires ordered_windows(l), ordered_windows(r),kernel_cuts(l,lp,lc),kernel_cuts(r,rp,rc),
        s.pos<=s.body.len(), t.pos<=t.body.len(),
        ({
            let x=gate::sampled_pipe(snapshot(s,d));let y=gate::sampled_pipe(snapshot(t,e));
            &&& x.appended==(lp matches Some(v) && v<=lt) && x.closed==(lc<=lt)
            &&& y.appended==(rp matches Some(v) && v<=rt) && y.closed==(rc<=rt)
            &&& (s.pos>0 ==> x.appended) && (t.pos>0 ==> y.appended)
        }),
        forall|a:bool,b:bool,c:bool,f:bool| #[trigger] phase(l,lt,a,b) && #[trigger] phase(r,rt,c,f)
            && (s.pos==0 || a) && (t.pos==0 || c) ==>
            bracket_reply(s.pos,s.body,op,d.result,a,b)==bracket_reply(t.pos,t.body,op,e.result,c,f),
    ensures sampled_match(s,t,d,e,Some(op)),sample(s,d,Some(op))==sample(t,e,Some(op)),
{
    let x=gate::sampled_pipe(snapshot(s,d));let y=gate::sampled_pipe(snapshot(t,e));
    exact_pipe_phase(l,lt,x.appended,x.closed);
    exact_pipe_phase(r,rt,y.appended,y.closed);
    assert(phase(l,lt,x.appended,x.closed) && phase(r,rt,y.appended,y.closed));
    gate::sampled_width(snapshot(s,d),s.pos,s.body,op,d.result,());
    gate::sampled_width(snapshot(t,e),t.pos,t.body,op,e.result,());
}
}

verus! {
pub struct KernelObservation {pub windows:PipeWindows,pub at:int,pub p:Option<int>,pub c:int}
pub open spec fn brackets_snapshot(k:KernelObservation,s:fifo::Snapshot,pos:nat)->bool {
    &&& ordered_windows(k.windows) && kernel_cuts(k.windows,k.p,k.c)
    &&& s.appended==(k.p matches Some(v) && v<=k.at) && s.closed==(k.c<=k.at)
    &&& pos>0 ==> s.appended
}
pub type Observations<H> = spec_fn(fifo::History<H>)->KernelObservation;

// Only the reader's reached operations require evidence. The actual driver
// computes HUP from all live descriptor references, including in-flight ones.
pub open spec fn window_prefix<H>(a:gate::Arm<H>,b:gate::Arm<H>,pa:gate::PipeHistory<H>,
    pb:gate::PipeHistory<H>,l:Observations<H>,r:Observations<H>,h:fifo::History<H>,pos:nat,
    fuel:nat,reader:fifo::Reader<H>)->bool decreases fuel {
    if fuel==0 || reader(h).is_none() {true} else {
        let op=reader(h).unwrap();let x=gate::descriptor_driver(a,pa)(h);let y=gate::descriptor_driver(b,pb)(h);
        let u=l(h);let v=r(h);let row=fifo::row(x,pos,a.body,op);
        &&& pos<=a.body.len() && x.metadata==y.metadata
        &&& brackets_snapshot(u,x.pipe,pos) && brackets_snapshot(v,y.pipe,pos)
        &&& forall|aa:bool,ac:bool,ba:bool,bc:bool| #[trigger] phase(u.windows,u.at,aa,ac) &&
            #[trigger] phase(v.windows,v.at,ba,bc) && (pos==0 || aa) && (pos==0 || ba) ==>
            bracket_reply(pos,a.body,op,x.result,aa,ac)==bracket_reply(pos,b.body,op,y.result,ba,bc)
        &&& window_prefix(a,b,pa,pb,l,r,h.push(row),pos+fifo::consumed(row.1),(fuel-1) as nat,reader)
    }
}
pub proof fn adaptive_window_credit<H>(a:gate::Arm<H>,b:gate::Arm<H>,pa:gate::PipeHistory<H>,
    pb:gate::PipeHistory<H>,l:Observations<H>,r:Observations<H>,h:fifo::History<H>,pos:nat,
    fuel:nat,reader:fifo::Reader<H>)
    requires a.body==b.body,window_prefix(a,b,pa,pb,l,r,h,pos,fuel,reader),
    ensures !fifo::sampled(h,pos,a.body,fuel,reader,gate::descriptor_driver(a,pa),gate::descriptor_driver(b,pb)),
        h.len()==0 && pos==0 ==> gate::shared_body_match(a,b,pa,pb,fuel,fuel,reader),
    decreases fuel,
{
    if fuel>0 && reader(h).is_some() {
        let op=reader(h).unwrap();let x=gate::descriptor_driver(a,pa)(h);let y=gate::descriptor_driver(b,pb)(h);
        let u=l(h);let v=r(h);
        exact_pipe_phase(u.windows,u.at,x.pipe.appended,x.pipe.closed);
        exact_pipe_phase(v.windows,v.at,y.pipe.appended,y.pipe.closed);
        assert(phase(u.windows,u.at,x.pipe.appended,x.pipe.closed));
        assert(phase(v.windows,v.at,y.pipe.appended,y.pipe.closed));
        let row=fifo::row(x,pos,a.body,op);
        fifo::observed_at_cursor(x,y,pos,a.body,op);
        adaptive_window_credit(a,b,pa,pb,l,r,h.push(row),pos+fifo::consumed(row.1),(fuel-1) as nat,reader);
    }
    if h.len()==0 {assert(h =~= Seq::empty());}
}
}

verus! {
// Every credited edge carries its own evidence for the
// history-dependent probes. Unpaired or uncertified mass keeps its full cost.
pub proof fn window_advantage<H,C>(na:nat,nb:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    weights:spec_fn(nat)->real,li:spec_fn(nat)->nat,ri:spec_fn(nat)->nat,credit:spec_fn(nat)->bool,
    a:spec_fn(nat)->gate::Arm<H>,b:spec_fn(nat)->gate::Arm<H>,
    pa:spec_fn(nat)->gate::PipeHistory<H>,pb:spec_fn(nat)->gate::PipeHistory<H>,
    l:spec_fn(nat)->Observations<H>,r:spec_fn(nat)->Observations<H>,
    lc:spec_fn(nat)->C,rc:spec_fn(nat)->C,reader:spec_fn(C)->fifo::Reader<H>,
    lf:spec_fn(nat)->nat,rf:spec_fn(nat)->nat,test:spec_fn(C,fifo::History<H>)->bool)
    requires crate::read_risk::sum(na,p)==1real,crate::read_risk::sum(nb,q)==1real,
        forall|i:nat| i<na ==> crate::read_risk::projected_mass(m,weights,li,i)<=#[trigger] p(i),
        forall|j:nat| j<nb ==> crate::read_risk::projected_mass(m,weights,ri,j)<=#[trigger] q(j),
        forall|k:nat| k<m ==> #[trigger] weights(k)>=0real && li(k)<na && ri(k)<nb,
        forall|k:nat| k<m && #[trigger] credit(k) ==> {
            let i=li(k);let j=ri(k);
            &&& lc(i)==rc(j) && lf(i)==rf(j) && a(i).body==b(j).body
            &&& window_prefix(a(i),b(j),pa(i),pb(j),l(k),r(k),Seq::empty(),0,lf(i),reader(lc(i)))
        },
    ensures ({
        let h=Seq::empty();
        let x=|i:nat| if test(lc(i),fifo::transcript(h,0,a(i).body,lf(i),reader(lc(i)),gate::descriptor_driver(a(i),pa(i)))) {1real} else {0real};
        let y=|j:nat| if test(rc(j),fifo::transcript(h,0,b(j).body,rf(j),reader(rc(j)),gate::descriptor_driver(b(j),pb(j)))) {1real} else {0real};
        let gap=crate::read_risk::avg(na,p,x)-crate::read_risk::avg(nb,q,y);
        let bound=1real-crate::read_risk::avg(m,weights,|k:nat|if credit(k) {1real} else {0real});
        &&& -bound<=gap<=bound
    })
{
    let h=Seq::empty();
    let x=|i:nat| if test(lc(i),fifo::transcript(h,0,a(i).body,lf(i),reader(lc(i)),gate::descriptor_driver(a(i),pa(i)))) {1real} else {0real};
    let y=|j:nat| if test(rc(j),fifo::transcript(h,0,b(j).body,rf(j),reader(rc(j)),gate::descriptor_driver(b(j),pb(j)))) {1real} else {0real};
    let cost=|k:nat| if credit(k) {0real} else {1real};
    assert forall|k:nat| k<m implies #[trigger] weights(k)>=0real && li(k)<na && ri(k)<nb &&
        -cost(k)<=x(li(k))-y(ri(k))<=cost(k) by {
        assert(weights(k)>=0real && li(k)<na && ri(k)<nb);
        if credit(k) {
            let i=li(k);let j=ri(k);
            assert(lc(i)==rc(j) && lf(i)==rf(j) && a(i).body==b(j).body);
            adaptive_window_credit(a(i),b(j),pa(i),pb(j),l(k),r(k),h,0,lf(i),reader(lc(i)));
            fifo::stopped_at_cursor(h,0,a(i).body,lf(i),reader(lc(i)),gate::descriptor_driver(a(i),pa(i)),gate::descriptor_driver(b(j),pb(j)));
            assert(x(i)==y(j));
        } else {
            assert(0real<=x(li(k))<=1real && 0real<=y(ri(k))<=1real);
        }
    }
    crate::read_risk::transport_bound(na,nb,m,p,q,weights,li,ri,x,y,cost);
    assert((|k:nat|1real-cost(k)) =~= (|k:nat|if credit(k) {1real} else {0real}));
}
}
