// Grant identity remains stable across polls. An availability plan can also
// depend on the commands and observations since enrollment, including other
// handles' activity. A missing time can represent a permanent stall.
pub struct Plan { pub ready:Option<nat>, pub result:Device }
pub struct Returns {
    pub plan: spec_fn(nat,nat,Claim,bool,TimedHistory)->Plan,
    pub observe: spec_fn(nat,Command,TimedHistory)->Bytes,
}
pub type TimedHistory = Seq<(nat,Command,Published,Bytes)>;
pub type TimedController = spec_fn(TimedHistory)->(nat,Command);
pub struct TimedState { pub rows:Seq<Slot>, pub grants:Seq<nat>, pub history:TimedHistory }

pub open spec fn wake(plan:Plan, at:nat)->bool {
    plan.ready matches Some(t) && t<=at
}
pub open spec fn plan_at(s:TimedState,i:nat,f:Returns)->Plan {
    let row=s.rows[i as int];
    (f.plan)(s.grants[i as int],i,row.claim.unwrap(),row.poisoned,s.history)
}
pub open spec fn timed_action(s:TimedState,at:nat,cmd:Command,f:Returns)->Action {
    match cmd {
        Command::Poll(i)=>{
            if i>=s.rows.len() || s.rows[i as int].claim.is_none() { Action::Wait }
            else {
                let row=s.rows[i as int];
                let p=plan_at(s,i,f);
                if !wake(p,at) { Action::Wait }
                else if row.poisoned { Action::Complete(i,Device::LinuxError(1)) }
                else { Action::Complete(i,p.result) }
            }
        },
        Command::Enroll=>Action::Enroll,Command::Grant(i,c)=>Action::Grant(i,c),
        Command::Wait=>Action::Wait,Command::Stop=>Action::Stop,
    }
}
pub open spec fn timed_step<A>(setup:A,ideal:bool,s:TimedState,at:nat,cmd:Command,act:Action,sample:Bytes)->Option<TimedState> {
    if act is Stop || !enabled(s.rows,act) || (s.history.len()>0 && at<s.history.last().0) {None}
    else { Some(TimedState{
        rows:advance(s.rows,act),
        grants:match act { Action::Enroll=>s.grants.push(0),
            Action::Grant(i,_)=>s.grants.update(i as int,s.history.len()), _=>s.grants },
        history:s.history.push((at,cmd,event(setup,ideal,s.rows,act),sample)),
    }) }
}
pub open spec fn timed_run<A>(setup:A,ideal:bool,s:TimedState,n:nat,k:TimedController,f:Returns)->TimedState
    decreases n,
{
    if n==0 { s } else {
        let (t,c)=k(s.history);
        match timed_step(setup,ideal,s,t,c,timed_action(s,t,c,f),(f.observe)(t,c,s.history)) {
            None=>s,Some(next)=>timed_run(setup,ideal,next,(n-1) as nat,k,f),
        }
    }
}

// For an honest unpoisoned grant both arms must provide a supported result
// when they report completion. Different Linux errno values can still agree.
pub open spec fn supported(f:Returns)->bool {
    forall|g:nat,i:nat,c:Claim,h:TimedHistory| {
        let p=#[trigger] (f.plan)(g,i,c,false,h);
        p.ready.is_some() ==> match p.result {
            Device::Pending=>false, Device::LinuxError(e)=>1<=e<=4095,
            Device::Canonical(b)=>b.len()==4493,
        }
    }
}
pub open spec fn poll_disagrees(s:TimedState,t:nat,c:Command,l:Returns,r:Returns)->bool {
    match c {
        Command::Poll(i) if i<s.rows.len() && s.rows[i as int].claim.is_some() => {
            let row=s.rows[i as int];
            let x=plan_at(s,i,l); let y=plan_at(s,i,r);
            wake(x,t)!=wake(y,t) || (wake(x,t) && wake(y,t) && !row.poisoned &&
                answer(false,x.result)!=answer(false,y.result))
        },
        _=>false,
    }
}
pub proof fn timed_agree<A>(a:A,s:TimedState,t:nat,c:Command,l:Returns,r:Returns)
    requires s.rows.len()==s.grants.len(), supported(l),supported(r),!poll_disagrees(s,t,c,l,r),
        (l.observe)(t,c,s.history)==(r.observe)(t,c,s.history),
    ensures timed_step(a,false,s,t,c,timed_action(s,t,c,l),(l.observe)(t,c,s.history))==timed_step(a,true,s,t,c,timed_action(s,t,c,r),(r.observe)(t,c,s.history)),
{
    let x=timed_action(s,t,c,l); let y=timed_action(s,t,c,r);
    if enabled(s.rows,x) { equal_step(a,s.rows,x); }
    if c matches Command::Poll(i) && i<s.rows.len() && s.rows[i as int].claim.is_some() {
        let i=match c { Command::Poll(i)=>i,_=>0 };
        let row=s.rows[i as int]; let g=s.grants[i as int]; let claim=row.claim.unwrap();
        let lp=(l.plan)(g,i,claim,row.poisoned,s.history); let rp=(r.plan)(g,i,claim,row.poisoned,s.history);
        if wake(lp,t) && !row.poisoned {
            match (lp.result,rp.result) {
                (Device::LinuxError(_),Device::LinuxError(_))=>{},
                (Device::Canonical(_),Device::Canonical(_))=>{},
                _=>{},
            }
        }
    }
}

// Search only the common prefix. A differing future outcome on an unpolled
// handle and a result arriving after the controller has stopped incur no loss.
pub open spec fn first_difference<A>(a:A,s:TimedState,n:nat,k:TimedController,l:Returns,r:Returns)->Option<nat>
    decreases n,
{
    if n==0 {None} else {
        let (t,c)=k(s.history);
        match timed_step(a,false,s,t,c,timed_action(s,t,c,l),(l.observe)(t,c,s.history)) {
            None=>None,
            Some(next)=>if poll_disagrees(s,t,c,l,r) || (l.observe)(t,c,s.history)!=(r.observe)(t,c,s.history) {Some(s.history.len())}
                else {first_difference(a,next,(n-1) as nat,k,l,r)},
        }
    }
}
pub proof fn stopped_timing<A>(a:A,s:TimedState,n:nat,k:TimedController,l:Returns,r:Returns)
    requires s.rows.len()==s.grants.len(),supported(l),supported(r),
    ensures first_difference(a,s,n,k,l,r).is_none() ==> timed_run(a,false,s,n,k,l)==timed_run(a,true,s,n,k,r),
    decreases n,
{
    if n>0 {
        let (t,c)=k(s.history);
        let x=timed_action(s,t,c,l);
        if !poll_disagrees(s,t,c,l,r) && (l.observe)(t,c,s.history)==(r.observe)(t,c,s.history) {timed_agree(a,s,t,c,l,r);}
        if timed_step(a,false,s,t,c,x,(l.observe)(t,c,s.history)) matches Some(next) && !poll_disagrees(s,t,c,l,r) && (l.observe)(t,c,s.history)==(r.observe)(t,c,s.history) {
            let next=timed_step(a,false,s,t,c,x,(l.observe)(t,c,s.history)).unwrap();
            stopped_timing(a,next,(n-1) as nat,k,l,r);
        }
        if poll_disagrees(s,t,c,l,r) && timed_step(a,false,s,t,c,x,(l.observe)(t,c,s.history)).is_none() {
            // Only an inadmissible backwards deadline can suppress an otherwise
            // reached differing poll. Both controllers stop at this deadline.
            let i=match c {Command::Poll(i)=>i,_=>0};
            let row=s.rows[i as int];
            let p=(l.plan)(s.grants[i as int],i,row.claim.unwrap(),row.poisoned,s.history);
            assert(enabled(s.rows,x));
        }
    }
}

pub proof fn history_grows<A>(a:A,ideal:bool,s:TimedState,n:nat,k:TimedController,f:Returns)
    ensures ({
        let h=timed_run(a,ideal,s,n,k,f).history;
        &&& h.len()>=s.history.len()
        &&& forall|j:int| 0<=j<s.history.len() ==> #[trigger] h[j]==s.history[j]
    }),
    decreases n,
{
    if n>0 {
        let (t,c)=k(s.history);
        if timed_step(a,ideal,s,t,c,timed_action(s,t,c,f),(f.observe)(t,c,s.history)) matches Some(next) {
            let next=timed_step(a,ideal,s,t,c,timed_action(s,t,c,f),(f.observe)(t,c,s.history)).unwrap();
            history_grows(a,ideal,next,(n-1) as nat,k,f);
        }
    }
}

pub proof fn first_visible_difference<A>(a:A,s:TimedState,n:nat,k:TimedController,l:Returns,r:Returns)
    requires s.rows.len()==s.grants.len(),supported(l),supported(r),
    ensures first_difference(a,s,n,k,l,r) matches Some(j) ==> ({
        let left=timed_run(a,false,s,n,k,l).history;
        let right=timed_run(a,true,s,n,k,r).history;
        &&& j<left.len() && j<right.len() && left[j as int]!=right[j as int]
        &&& forall|i:int| 0<=i<j ==> #[trigger] left[i]==right[i]
    }),
    decreases n,
{
    if n>0 {
        let (t,c)=k(s.history);
        let x=timed_action(s,t,c,l); let y=timed_action(s,t,c,r);
        if timed_step(a,false,s,t,c,x,(l.observe)(t,c,s.history)) matches Some(next) {
            let next=timed_step(a,false,s,t,c,x,(l.observe)(t,c,s.history)).unwrap();
            if poll_disagrees(s,t,c,l,r) {
                let i=match c {Command::Poll(i)=>i,_=>0};
                let row=s.rows[i as int];
                let cl=row.claim.unwrap();
                let lp=(l.plan)(s.grants[i as int],i,cl,row.poisoned,s.history);
                let rp=(r.plan)(s.grants[i as int],i,cl,row.poisoned,s.history);
                if wake(lp,t) && !row.poisoned {
                    match lp.result {Device::Canonical(_)=>{}, Device::LinuxError(_)=>{},_=>{}}
                }
                if wake(rp,t) && !row.poisoned {
                    match rp.result {Device::Canonical(_)=>{}, Device::LinuxError(_)=>{},_=>{}}
                }
                assert(enabled(s.rows,y));
                equal_step(a,s.rows,x);
                let other=timed_step(a,true,s,t,c,y,(r.observe)(t,c,s.history)).unwrap();
                let ex=event(a,true,s.rows,x); let ey=event(a,true,s.rows,y);
                if wake(lp,t) && wake(rp,t) {
                    assert(!row.poisoned);
                    match (lp.result,rp.result) {
                        (Device::Canonical(b),Device::Canonical(d))=>{
                            assert(b!=d);
                            assert(ex[0].1.op==VisibleOperation::Evidence(b));
                            assert(ey[0].1.op==VisibleOperation::Evidence(d));
                        },
                        (Device::Canonical(_),Device::LinuxError(_))=>{
                            assert(ex[0].1.op is Evidence && ey[0].1.op is Unavailable);
                        },
                        (Device::LinuxError(_),Device::Canonical(_))=>{
                            assert(ex[0].1.op is Unavailable && ey[0].1.op is Evidence);
                        },
                        _=>{},
                    }
                    assert(ex[0]!=ey[0]);
                } else {assert(ex.len()!=ey.len());}
                assert(ex!=ey);
                history_grows(a,false,next,(n-1) as nat,k,l);
                history_grows(a,true,other,(n-1) as nat,k,r);
            } else if (l.observe)(t,c,s.history)!=(r.observe)(t,c,s.history) {
                let other=timed_step(a,true,s,t,c,y,(r.observe)(t,c,s.history)).unwrap();
                history_grows(a,false,next,(n-1) as nat,k,l);
                history_grows(a,true,other,(n-1) as nat,k,r);
            } else {
                timed_agree(a,s,t,c,l,r);
                first_visible_difference(a,next,(n-1) as nat,k,l,r);
            }
        }
    }
}

pub struct TimedPair { pub left:Returns, pub right:Returns, pub weight:nat }
pub open spec fn weight(rows:Seq<TimedPair>,vote:spec_fn(TimedPair)->bool)->nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {weight(rows.drop_last(),vote)
        + if vote(rows.last()){rows.last().weight}else{0}}
}
pub proof fn issuer_vote_gap<A>(a:A,s:TimedState,n:nat,k:TimedController,rows:Seq<TimedPair>,
                                vote:spec_fn(TimedHistory)->bool)
    requires s.rows.len()==s.grants.len(),forall|i:int| 0<=i<rows.len() ==>
        supported(#[trigger] rows[i].left) && supported(rows[i].right),
    ensures ({
        let left=weight(rows,|p:TimedPair|vote(timed_run(a,false,s,n,k,p.left).history));
        let right=weight(rows,|p:TimedPair|vote(timed_run(a,true,s,n,k,p.right).history));
        let fee=weight(rows,|p:TimedPair|first_difference(a,s,n,k,p.left,p.right).is_some());
        let diff=weight(rows,|p:TimedPair|timed_run(a,false,s,n,k,p.left).history!=
                                         timed_run(a,true,s,n,k,p.right).history);
        &&& fee==diff
        &&& left<=right+fee && right<=left+fee
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.last();
        assert(supported(p.left) && supported(p.right));
        stopped_timing(a,s,n,k,p.left,p.right);
        first_visible_difference(a,s,n,k,p.left,p.right);
        assert forall|i:int| 0<=i<rows.drop_last().len() implies
            supported(#[trigger] rows.drop_last()[i].left) && supported(rows.drop_last()[i].right) by {
            assert(rows.drop_last()[i]==rows[i]);
        }
        issuer_vote_gap(a,s,n,k,rows.drop_last(),vote);
    }
}

// Two timestamp brackets can force, permit, or exclude a readiness difference
// at a poll. These statements concern the poll that the controller actually reaches.
pub open spec fn bounded_return(p:Plan,lo:nat,hi:nat)->bool {
    p.ready matches Some(t) && lo<=t<=hi
}
pub open spec fn possible_split(la:nat,lb:nat,ra:nat,rb:nat,t:nat)->bool {
    (la<=t<rb) || (ra<=t<lb)
}
pub open spec fn forced_split(la:nat,lb:nat,ra:nat,rb:nat,t:nat)->bool {
    (lb<=t<ra) || (rb<=t<la)
}
pub open spec fn separated(x:nat,y:nat,t:nat)->bool { (x<=t)!=(y<=t) }
pub proof fn bracket_at_poll(la:nat,lb:nat,ra:nat,rb:nat,t:nat)
    requires la<=lb,ra<=rb,
    ensures possible_split(la,lb,ra,rb,t) <==>
        exists|x:nat,y:nat| la<=x<=lb && ra<=y<=rb && #[trigger] separated(x,y,t),
        forced_split(la,lb,ra,rb,t) <==>
        forall|x:nat,y:nat| la<=x<=lb && ra<=y<=rb ==> #[trigger] separated(x,y,t),
{
    if la<=t<rb {
        assert(exists|x:nat,y:nat| la<=x<=lb && ra<=y<=rb && #[trigger] separated(x,y,t)) by {
            assert(la<=la<=lb && ra<=rb<=rb && separated(la,rb,t));
        }
    } else if ra<=t<lb {
        assert(exists|x:nat,y:nat| la<=x<=lb && ra<=y<=rb && #[trigger] separated(x,y,t)) by {
            assert(la<=lb<=lb && ra<=ra<=rb && separated(lb,ra,t));
        }
    }
    if !forced_split(la,lb,ra,rb,t) {
        if lb>t && rb>t {assert(!separated(lb,rb,t));}
        else {assert(!separated(la,ra,t));}
    }
}

pub fn possible_readiness(lo:u64,hi:u64,deadline:u64)->(options:(bool,bool))
    requires lo<=hi,
    ensures
        options.0 == (exists|when:nat| lo<=when<=hi && !#[trigger] reached(when,deadline as nat)),
        options.1 == (exists|when:nat| lo<=when<=hi && #[trigger] reached(when,deadline as nat)),
{
    proof {
        if deadline<hi {assert(!reached(hi as nat,deadline as nat));}
        if deadline>=lo {assert(reached(lo as nat,deadline as nat));}
    }
    (deadline<hi,deadline>=lo)
}
pub open spec fn reached(when:nat,deadline:nat)->bool {when<=deadline}


pub proof fn bracketed_plans(x:Plan,y:Plan,la:nat,lb:nat,ra:nat,rb:nat,t:nat)
    requires bounded_return(x,la,lb),bounded_return(y,ra,rb),
    ensures forced_split(la,lb,ra,rb,t) ==> wake(x,t)!=wake(y,t),
            wake(x,t)!=wake(y,t) ==> possible_split(la,lb,ra,rb,t),
{
    bracket_at_poll(la,lb,ra,rb,t);
}

// A lower endpoint bounds the earliest possible return. Without a finite
// upper endpoint, the operation can still be pending at any finite deadline.
pub struct Bounds { pub earliest:nat, pub latest:Option<nat>, pub result:Device }
pub type Brackets = spec_fn(nat,nat,Claim,bool,TimedHistory)->Bounds;
pub open spec fn may_wait(b:Bounds,t:nat)->bool { b.latest.is_none() || t<b.latest.unwrap() }
pub open spec fn bounds_plan(b:Bounds,p:Plan)->bool {
    &&& p.ready matches Some(v) ==> b.earliest<=v && b.result==p.result
    &&& b.latest matches Some(u) ==> p.ready.is_some() && p.ready.unwrap()<=u
}
pub open spec fn describes(f:Returns,brackets:Brackets)->bool {
    forall|g:nat,i:nat,c:Claim,poison:bool,h:TimedHistory|
        bounds_plan(#[trigger] brackets(g,i,c,poison,h), (f.plan)(g,i,c,poison,h))
}
pub open spec fn possible_poll(s:TimedState,t:nat,c:Command,l:Brackets,r:Brackets)->bool {
    match c {
        Command::Poll(i) if i<s.rows.len() && s.rows[i as int].claim.is_some()=>{
            let row=s.rows[i as int]; let g=s.grants[i as int]; let cl=row.claim.unwrap();
            let x=l(g,i,cl,row.poisoned,s.history); let y=r(g,i,cl,row.poisoned,s.history);
            (x.earliest<=t && may_wait(y,t)) || (y.earliest<=t && may_wait(x,t)) ||
            (!row.poisoned && x.earliest<=t && y.earliest<=t && answer(false,x.result)!=answer(false,y.result))
        },
        _=>false,
    }
}
pub proof fn possible_covers_actual(s:TimedState,t:nat,c:Command,l:Returns,r:Returns,lb:Brackets,rb:Brackets)
    requires describes(l,lb), describes(r,rb),poll_disagrees(s,t,c,l,r),
    ensures possible_poll(s,t,c,lb,rb),
{
    let i=match c { Command::Poll(i)=>i,_=>0 };
    let row=s.rows[i as int]; let g=s.grants[i as int]; let cl=row.claim.unwrap();
    assert(bounds_plan(lb(g,i,cl,row.poisoned,s.history),plan_at(s,i,l)));
    assert(bounds_plan(rb(g,i,cl,row.poisoned,s.history),plan_at(s,i,r)));
}
pub open spec fn reached_risk<A>(a:A,s:TimedState,n:nat,k:TimedController,l:Returns,r:Returns,lb:Brackets,rb:Brackets)->bool
    decreases n,
{
    if n==0 {false} else {
        let (t,c)=k(s.history); let sample=(l.observe)(t,c,s.history);
        match timed_step(a,false,s,t,c,timed_action(s,t,c,l),sample) {
            None=>false,
            Some(next)=>possible_poll(s,t,c,lb,rb) || sample!=(r.observe)(t,c,s.history) ||
                        reached_risk(a,next,(n-1) as nat,k,l,r,lb,rb),
        }
    }
}
pub proof fn cover_first<A>(a:A,s:TimedState,n:nat,k:TimedController,l:Returns,r:Returns,lb:Brackets,rb:Brackets)
    requires describes(l,lb),describes(r,rb),
    ensures first_difference(a,s,n,k,l,r).is_some() ==> reached_risk(a,s,n,k,l,r,lb,rb),
    decreases n,
{
    if n>0 {
        let (t,c)=k(s.history);
        if timed_step(a,false,s,t,c,timed_action(s,t,c,l),(l.observe)(t,c,s.history)) matches Some(next) {
            let next=timed_step(a,false,s,t,c,timed_action(s,t,c,l),(l.observe)(t,c,s.history)).unwrap();
            if poll_disagrees(s,t,c,l,r) { possible_covers_actual(s,t,c,l,r,lb,rb); }
            else { cover_first(a,next,(n-1) as nat,k,l,r,lb,rb); }
        }
    }
}
pub proof fn bracketed_vote_gap<A>(a:A,s:TimedState,n:nat,k:TimedController,rows:Seq<TimedPair>,
                      vote:spec_fn(TimedHistory)->bool, bound:spec_fn(TimedPair)->(Brackets,Brackets))
    requires s.rows.len()==s.grants.len(),forall|i:int| 0<=i<rows.len() ==> {
        let p=#[trigger] rows[i];
        supported(p.left) && supported(p.right) && describes(p.left,bound(p).0) && describes(p.right,bound(p).1)
    },
    ensures ({
        let left=weight(rows,|p:TimedPair|vote(timed_run(a,false,s,n,k,p.left).history));
        let right=weight(rows,|p:TimedPair|vote(timed_run(a,true,s,n,k,p.right).history));
        let possible=weight(rows,|p:TimedPair|reached_risk(a,s,n,k,p.left,p.right,bound(p).0,bound(p).1));
        left<=right+possible && right<=left+possible
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.last(); assert(p==rows[rows.len()-1]);
        stopped_timing(a,s,n,k,p.left,p.right);
        cover_first(a,s,n,k,p.left,p.right,bound(p).0,bound(p).1);
        assert forall|i:int| 0<=i<rows.drop_last().len() implies ({
            let q=#[trigger] rows.drop_last()[i];
            supported(q.left) && supported(q.right) && describes(q.left,bound(q).0) && describes(q.right,bound(q).1)
        }) by {assert(rows.drop_last()[i]==rows[i]);}
        bracketed_vote_gap(a,s,n,k,rows.drop_last(),vote,bound);
    }
}
