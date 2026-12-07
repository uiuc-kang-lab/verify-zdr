//! Reduce arbitrary byte demands to the remaining answer capacity.
//! Account separately for any visible effects of the original syscall size.
use crate::{adaptive_law as law,mailbox_pipe as p,mailbox_policy as game,mailbox_policy_law as tapes};
use vstd::prelude::*;

verus! {
pub type Path<H>=game::Path<p::Probe,p::Row<H>>;
pub type Tape<H>=tapes::Tape<p::Probe,p::Row<H>>;
pub type Runs<H>=tapes::Runs<p::Probe,p::Row<H>>;
pub type Test<H>=spec_fn(p::History<H>)->bool;

pub open spec fn rows<H>(h:Path<H>)->p::History<H> {h.map(|_,x:(p::Probe,p::Row<H>)|x.1)}
pub open spec fn remaining(pos:nat)->nat {if pos<1024 {(1024-pos) as nat} else {1}}
pub open spec fn index(q:p::Probe,pos:nat)->nat {
    match q {
        p::Probe::Count=>0,p::Probe::Poll=>1,
        p::Probe::Read(k)=>2+if k<remaining(pos) {k} else {remaining(pos)},
    }
}
pub open spec fn menu<H>()->game::Menu<p::Probe,p::Row<H>> {
    |h:Path<H>|Seq::new(3+remaining(tapes::cursor(h)),|i:int|
        if i==0 {p::Probe::Count} else if i==1 {p::Probe::Poll} else {p::Probe::Read((i-2) as nat)})
}

pub proof fn bounded_row<H>(body:Seq<u8>,h:Path<H>,s:p::Step<H>,q:p::Probe)
    requires tapes::cursor(h)<=body.len()<=1024,
    ensures ({
        let i=index(q,tapes::cursor(h));
        &&& i<menu()(h).len()
        &&& p::row(s,tapes::cursor(h),body,q)==p::row(s,tapes::cursor(h),body,menu()(h)[i as int])
    }),
{}

pub open spec fn policy<H>(reader:p::Reader<H>,test:Test<H>)->game::Policy<p::Probe,p::Row<H>> {
    |h:Path<H>,fuel:nat| {
        let v=rows(h);
        if fuel==0 || reader(v).is_none() {if test(v) {0int} else {1int}}
        else {2+index(reader(v).unwrap(),tapes::cursor(h)) as int}
    }
}

pub open spec fn original<H>(t:Tape<H>,h:Path<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)->bool decreases fuel {
    let v=rows(h);
    if fuel==0 || reader(v).is_none() {test(v)} else {
        let q=reader(v).unwrap();
        original(t,h.push((q,t(h,q))),(fuel-1) as nat,reader,test)
    }
}

// Compare the actual action histories in both calls. A changed request can
// affect later metadata even if the immediate replies have agreed.
pub open spec fn deviation<H>(t:Tape<H>,raw:Path<H>,limited:Path<H>,fuel:nat,reader:p::Reader<H>)->bool decreases fuel {
    if fuel==0 || reader(rows(raw)).is_none() {false} else {
        let q=reader(rows(raw)).unwrap();let capped=menu()(limited)[index(q,tapes::cursor(limited)) as int];
        let a=t(raw,q);let b=t(limited,capped);
        a!=b || deviation(t,raw.push((q,a)),limited.push((capped,b)),(fuel-1) as nat,reader)
    }
}

pub proof fn reduce<H>(t:Tape<H>,raw:Path<H>,limited:Path<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)
    requires rows(raw)==rows(limited),
    ensures !deviation(t,raw,limited,fuel,reader) ==>
        original(t,raw,fuel,reader,test)==tapes::accepts(t,limited,fuel,menu(),policy(reader,test)),
    decreases fuel
{
    if fuel>0 && reader(rows(raw)).is_some() {
        let q=reader(rows(raw)).unwrap();let i=index(q,tapes::cursor(limited));assert(i<menu()(limited).len());
        let capped=menu()(limited)[i as int];let a=t(raw,q);let b=t(limited,capped);
        if a==b {
            let x=raw.push((q,a));let y=limited.push((capped,b));
            assert(rows(x) =~= rows(raw).push(a));assert(rows(y) =~= rows(limited).push(b));
            reduce(t,x,y,(fuel-1) as nat,reader,test);
        }
    }
}

pub open spec fn yes<H>(xs:Runs<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)->nat {
    law::sum(xs,|x:(Tape<H>,nat)|if original(x.0,seq![],fuel,reader,test) {x.1} else {0nat})
}
pub open spec fn risk<H>(xs:Runs<H>,fuel:nat,reader:p::Reader<H>)->nat {
    law::sum(xs,|x:(Tape<H>,nat)|if deviation(x.0,seq![],seq![],fuel,reader) {x.1} else {0nat})
}

proof fn count_errors<H>(xs:Runs<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)
    ensures ({
        let a=yes(xs,fuel,reader,test);let b=tapes::votes(xs,seq![],fuel,menu(),policy(reader,test));
        let e=risk(xs,fuel,reader);a<=b+e && b<=a+e
    }),decreases xs.len()
{
    if xs.len()>0 {
        count_errors(xs.drop_last(),fuel,reader,test);
        reduce(xs.last().0,seq![],seq![],fuel,reader,test);
    }
}

pub proof fn reader_bound<H>(a:Runs<H>,b:Runs<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)
    requires tapes::mass(a,seq![])==tapes::mass(b,seq![]),
    ensures ({
        let m=tapes::joint_mass(a,b);let replies=tapes::joint_replies(a,b);
        let value=game::levels(fuel,m,menu(),replies)(seq![]) as int-m(seq![]).1 as int;
        let gap=yes(a,fuel,reader,test) as int-yes(b,fuel,reader,test) as int;
        let e=risk(a,fuel,reader)+risk(b,fuel,reader);
        let best=game::best(m,menu(),replies);
        &&& -value-e<=gap<=value+e
        &&& tapes::votes(a,seq![],fuel,menu(),best) as int-tapes::votes(b,seq![],fuel,menu(),best) as int==value
    }),
{
    let f=policy(reader,test);
    assert forall|h:Path<H>,k:nat| k<=fuel implies 0<=#[trigger] f(h,k)<2+(if k>0 {menu()(h).len()} else {0nat}) by {};
    tapes::optimal_reader(a,b,menu(),fuel,f);
    count_errors(a,fuel,reader,test);count_errors(b,fuel,reader,test);
}
}

verus! {
pub open spec fn pipe_tape<H>(body:Seq<u8>,arm:p::Driver<H>)->Tape<H> {
    |h:Path<H>,q:p::Probe|p::row(arm(rows(h)),tapes::cursor(h),body,q)
}

// For the application's row-history driver, agreement on other effects is
// structural. Both calls consult the same step at the same visible history.
pub proof fn pipe_deviation<H>(body:Seq<u8>,arm:p::Driver<H>,raw:Path<H>,limited:Path<H>,fuel:nat,reader:p::Reader<H>)
    requires rows(raw)==rows(limited),tapes::cursor(raw)==tapes::cursor(limited),
        tapes::cursor(raw)<=body.len()<=1024,
    ensures !deviation(pipe_tape(body,arm),raw,limited,fuel,reader),
    decreases fuel
{
    if fuel>0 && reader(rows(raw)).is_some() {
        let t=pipe_tape(body,arm);let q=reader(rows(raw)).unwrap();let pos=tapes::cursor(raw);
        let capped=menu()(limited)[index(q,pos) as int];let s=arm(rows(raw));
        bounded_row(body,limited,s,q);
        let a=t(raw,q);let b=t(limited,capped);assert(a==b);
        let x=raw.push((q,a));let y=limited.push((capped,b));
        assert(rows(x) =~= rows(raw).push(a));assert(rows(y) =~= rows(limited).push(b));
        assert(x.drop_last() =~= raw);assert(y.drop_last() =~= limited);
        assert(x.last()==(q,a) && y.last()==(capped,b));
        assert(pos+p::consumed(a.1)<=body.len());
        pipe_deviation(body,arm,x,y,(fuel-1) as nat,reader);
    }
}

pub proof fn pipe_original<H>(body:Seq<u8>,arm:p::Driver<H>,h:Path<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)
    ensures original(pipe_tape(body,arm),h,fuel,reader,test)==
        test(rows(h)+p::transcript(rows(h),tapes::cursor(h),body,fuel,reader,arm)),
    decreases fuel
{
    let v=rows(h);
    if fuel>0 && reader(v).is_some() {
        let q=reader(v).unwrap();let r=pipe_tape(body,arm)(h,q);let x=h.push((q,r));
        assert(rows(x) =~= v.push(r));assert(x.drop_last() =~= h);assert(x.last()==(q,r));
        pipe_original(body,arm,x,(fuel-1) as nat,reader,test);
        assert(rows(x)+p::transcript(rows(x),tapes::cursor(x),body,(fuel-1) as nat,reader,arm)
            =~= v+p::transcript(v,tapes::cursor(h),body,fuel,reader,arm));
    } else {assert(v+p::transcript(v,tapes::cursor(h),body,fuel,reader,arm) =~= v);}
}
}

verus! {
pub proof fn pipe_risk<H>(xs:Runs<H>,fuel:nat,reader:p::Reader<H>)
    requires forall|i:int| 0<=i<xs.len() && (#[trigger] xs[i]).1>0 ==>
        exists|body:Seq<u8>,arm:p::Driver<H>| body.len()<=1024 && xs[i].0==#[trigger] pipe_tape(body,arm),
    ensures risk(xs,fuel,reader)==0,
    decreases xs.len()
{
    if xs.len()>0 {
        let pre=xs.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==xs[i] by {};
        pipe_risk(pre,fuel,reader);
        let i=xs.len()-1;assert(xs.last()==xs[i]);
        if xs[i].1>0 {
            let (body,arm)=choose|body:Seq<u8>,arm:p::Driver<H>| body.len()<=1024 && xs[i].0==#[trigger] pipe_tape(body,arm);
            pipe_deviation(body,arm,seq![],seq![],fuel,reader);
        }
    }
}
}

verus! {
// Cross-multiply weights without changing the tape, its action history,
// or the number of entries. The opposite arm supplies the multiplier.
pub open spec fn scaled<H>(xs:Runs<H>,k:nat)->Runs<H> {
    xs.map(|_,x:(Tape<H>,nat)|(x.0,x.1*k))
}

proof fn scale_step(total:nat,w:nat,k:nat,take:bool)
    ensures (total+(if take {w} else {0nat}))*k==total*k+(if take {w*k} else {0nat}),
{if take {assert((total+w)*k==total*k+w*k) by(nonlinear_arith);}}

proof fn last_counts<H>(xs:Runs<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>,f:game::Policy<p::Probe,p::Row<H>>)
    requires xs.len()>0,
    ensures ({
        let pre=xs.drop_last();let x=xs.last();let h=Seq::empty();
        &&& tapes::mass(xs,h)==tapes::mass(pre,h)+x.1
        &&& yes(xs,fuel,reader,test)==yes(pre,fuel,reader,test)+if original(x.0,h,fuel,reader,test) {x.1} else {0nat}
        &&& risk(xs,fuel,reader)==risk(pre,fuel,reader)+if deviation(x.0,h,h,fuel,reader) {x.1} else {0nat}
        &&& tapes::votes(xs,h,fuel,menu(),f)==tapes::votes(pre,h,fuel,menu(),f)+if tapes::accepts(x.0,h,fuel,menu(),f) {x.1} else {0nat}
    }),
{}

proof fn scaled_events<H>(xs:Runs<H>,k:nat,fuel:nat,reader:p::Reader<H>,test:Test<H>,
    f:game::Policy<p::Probe,p::Row<H>>)
    ensures ({
        let ys=scaled(xs,k);let h=Seq::empty();
        &&& tapes::mass(ys,h)==tapes::mass(xs,h)*k
        &&& yes(ys,fuel,reader,test)==yes(xs,fuel,reader,test)*k
        &&& risk(ys,fuel,reader)==risk(xs,fuel,reader)*k
        &&& tapes::votes(ys,h,fuel,menu(),f)==tapes::votes(xs,h,fuel,menu(),f)*k
    }),
    decreases xs.len()
{
    if xs.len()>0 {
        let h=Seq::empty();let pre=xs.drop_last();let ys=scaled(xs,k);let x=xs.last();
        assert(ys.drop_last() =~= scaled(pre,k));assert(x==xs[xs.len()-1]);
        assert(ys.last()==(x.0,x.1*k)) by {assert(ys.last()==ys[xs.len()-1]);}
        scaled_events(pre,k,fuel,reader,test,f);
        last_counts(xs,fuel,reader,test,f);last_counts(ys,fuel,reader,test,f);
        scale_step(tapes::mass(pre,h),x.1,k,true);
        scale_step(yes(pre,fuel,reader,test),x.1,k,original(x.0,h,fuel,reader,test));
        scale_step(risk(pre,fuel,reader),x.1,k,deviation(x.0,h,h,fuel,reader));
        scale_step(tapes::votes(pre,h,fuel,menu(),f),x.1,k,tapes::accepts(x.0,h,fuel,menu(),f));
        assert(tapes::mass(ys,h)==tapes::mass(xs,h)*k);
        assert(yes(ys,fuel,reader,test)==yes(xs,fuel,reader,test)*k);
        assert(risk(ys,fuel,reader)==risk(xs,fuel,reader)*k);
        assert(tapes::votes(ys,h,fuel,menu(),f)==tapes::votes(xs,h,fuel,menu(),f)*k);
    } else {
        let ys=scaled(xs,k);let h=Seq::empty();assert(ys.len()==0);
        assert(xs =~= ys);
        assert(tapes::mass(xs,h)==0 && yes(xs,fuel,reader,test)==0 && risk(xs,fuel,reader)==0);
        assert(tapes::votes(xs,h,fuel,menu(),f)==0);
        assert(0nat*k==0) by(nonlinear_arith);
    }
}

// Direction of a final decision change, from capped to original. Pending
// probes and timestamps remain visible to the policy and to its final test.
pub open spec fn switched<H>(xs:Runs<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>,to:bool)->nat {
    law::sum(xs,|x:(Tape<H>,nat)| if original(x.0,seq![],fuel,reader,test)==to &&
        tapes::accepts(x.0,seq![],fuel,menu(),policy(reader,test))!=to {x.1} else {0nat})
}

pub open spec fn change<H>(xs:Runs<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)->int {
    switched(xs,fuel,reader,test,true) as int-switched(xs,fuel,reader,test,false) as int
}

pub proof fn decision_change<H>(xs:Runs<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)
    ensures ({
        let h=Seq::empty();let f=policy(reader,test);
        &&& change(xs,fuel,reader,test)==yes(xs,fuel,reader,test) as int-tapes::votes(xs,h,fuel,menu(),f) as int
        &&& switched(xs,fuel,reader,test,true)+switched(xs,fuel,reader,test,false)<=risk(xs,fuel,reader)
    }),decreases xs.len()
{
    if xs.len()>0 {
        decision_change(xs.drop_last(),fuel,reader,test);
        reduce(xs.last().0,seq![],seq![],fuel,reader,test);
    }
}

// Any shared tape mass cancels in the signed correction for every reader
// and test, even when every tape exposes the raw size or its timing.
pub proof fn common_change<H>(shared:Runs<H>,a:Runs<H>,b:Runs<H>,fuel:nat,reader:p::Reader<H>,test:Test<H>)
    ensures change(shared+a,fuel,reader,test)-change(shared+b,fuel,reader,test)==
        change(a,fuel,reader,test)-change(b,fuel,reader,test),
    decreases a.len()+b.len()
{
    if a.len()>0 {
        let pre=a.drop_last();assert((shared+a).drop_last() =~= shared+pre);
        assert((shared+a).last()==a.last());common_change(shared,pre,b,fuel,reader,test);
    } else if b.len()>0 {
        let pre=b.drop_last();assert((shared+b).drop_last() =~= shared+pre);
        assert((shared+b).last()==b.last());common_change(shared,a,pre,fuel,reader,test);
    } else {assert(shared+a =~= shared+b);}
}

// Counts outside the certified parts may be arbitrary. Only the included
// tapes incur a correction for effects of uncapped reads.
pub proof fn partial_reader_bound<H>(a:Runs<H>,b:Runs<H>,l:nat,r:nat,la:nat,rb:nat,fuel:nat,
    reader:p::Reader<H>,test:Test<H>)
    requires l>0,r>0,tapes::mass(a,seq![])<=l,tapes::mass(b,seq![])<=r,
        yes(a,fuel,reader,test)<=la,la+tapes::mass(a,seq![])<=yes(a,fuel,reader,test)+l,
        yes(b,fuel,reader,test)<=rb,rb+tapes::mass(b,seq![])<=yes(b,fuel,reader,test)+r,
    ensures ({
        let x=scaled(a,r);let y=scaled(b,l);let common=tapes::unavoidable(x,y,menu(),fuel);
        let e=risk(a,fuel,reader)*r+risk(b,fuel,reader)*l;
        let gap=(la*r) as int-(rb*l) as int;
        let shift=change(x,fuel,reader,test)-change(y,fuel,reader,test);
        &&& 0<=common<=(l*r) as int
        &&& -((l*r) as int)+common-e<=gap<=(l*r) as int-common+e
        &&& -(e as int)<=shift<=e as int
        &&& -((l*r) as int)+common+shift<=gap<=(l*r) as int-common+shift
        &&& if tapes::mass(a,seq![])==l && tapes::mass(b,seq![])==r {
            let best=game::best(tapes::joint_mass(x,y),menu(),tapes::joint_replies(x,y));
            (tapes::votes(a,seq![],fuel,menu(),best)*r) as int-
                (tapes::votes(b,seq![],fuel,menu(),best)*l) as int==(l*r) as int-common
        } else {true}
    }),
{
    let h=Seq::empty();let f=policy(reader,test);let x=scaled(a,r);let y=scaled(b,l);
    let m=tapes::joint_mass(x,y);let rs=tapes::joint_replies(x,y);let best=game::best(m,menu(),rs);
    assert forall|path:Path<H>,k:nat| k<=fuel implies 0<=#[trigger] f(path,k)<2+(if k>0 {menu()(path).len()} else {0nat}) by {};
    assert(game::legal(fuel,menu(),tapes::flip(f)));
    game::winner_legal(fuel,m,menu(),rs);
    tapes::class_score(x,y,menu(),fuel,f);tapes::class_score(x,y,menu(),fuel,tapes::flip(f));
    tapes::opposite_mass(x,h,fuel,menu(),f);tapes::opposite_mass(y,h,fuel,menu(),f);
    tapes::class_score(x,y,menu(),fuel,best);tapes::opposite_mass(x,h,fuel,menu(),best);
    tapes::opposite_mass(y,h,fuel,menu(),best);game::maximum_stop_bound(h,fuel,m,menu(),rs);
    scaled_events(a,r,fuel,reader,test,best);scaled_events(b,l,fuel,reader,test,best);
    decision_change(x,fuel,reader,test);decision_change(y,fuel,reader,test);
    let am=tapes::mass(a,h);let bm=tapes::mass(b,h);let u=yes(a,fuel,reader,test);let v=yes(b,fuel,reader,test);
    assert(am*r<=l*r && bm*l<=l*r && u*r<=la*r && v*l<=rb*l &&
        la*r+am*r<=u*r+l*r && rb*l+bm*l<=v*l+l*r) by(nonlinear_arith)
        requires am<=l,bm<=r,u<=la,v<=rb,la+am<=u+l,rb+bm<=v+r;
    assert(l*r==r*l) by(nonlinear_arith);
}
}

verus! {
// Work in the cross-multiplied units of the partial certificate. Identical
// interactive tapes in these units have identical behavior under each raw
// policy; no comparison of an oversized call with a capped call is needed
// for that shared part.
pub proof fn shared_partial_bound<H>(a:Runs<H>,b:Runs<H>,l:nat,r:nat,la:nat,rb:nat,fuel:nat,
    shared:Runs<H>,left_rest:Runs<H>,right_rest:Runs<H>,reader:p::Reader<H>,test:Test<H>)
    requires l>0,r>0,tapes::mass(a,seq![])<=l,tapes::mass(b,seq![])<=r,
        yes(a,fuel,reader,test)<=la,la+tapes::mass(a,seq![])<=yes(a,fuel,reader,test)+l,
        yes(b,fuel,reader,test)<=rb,rb+tapes::mass(b,seq![])<=yes(b,fuel,reader,test)+r,
        scaled(a,r)==shared+left_rest,scaled(b,l)==shared+right_rest,
    ensures ({
        let common=tapes::unavoidable(scaled(a,r),scaled(b,l),menu(),fuel);
        let e=risk(left_rest,fuel,reader)+risk(right_rest,fuel,reader);
        let gap=(la*r) as int-(rb*l) as int;
        -((l*r) as int)+common-e<=gap<=(l*r) as int-common+e
    }),
{
    partial_reader_bound(a,b,l,r,la,rb,fuel,reader,test);
    common_change(shared,left_rest,right_rest,fuel,reader,test);
    decision_change(left_rest,fuel,reader,test);decision_change(right_rest,fuel,reader,test);
}
}

verus! {
pub type Credit<H>=spec_fn(Path<H>,nat)->nat;

// At each credited path retain mass under every possible next action.
// A zero-credit branch needs no descendants. Masses are unconditional.
pub open spec fn branch_credit<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat,c:Credit<H>)->bool decreases n {
    let value=c(h,n);
    value==0 || (value<=tapes::mass(a,h) && value<=tapes::mass(b,h) &&
        (n==0 || forall|q:p::Probe| {
            let rs=#[trigger] tapes::joint_replies(a,b)(h,q);
            let k=(n-1) as nat;
            &&& value<=law::sum(rs,|r:p::Row<H>|c(h.push((q,r)),k))
            &&& forall|r:p::Row<H>| #[trigger] rs.contains(r) ==> branch_credit(a,b,h.push((q,r)),k,c)
        }))
}

pub open spec fn chosen_menu<H>(reader:p::Reader<H>)->game::Menu<p::Probe,p::Row<H>> {
    |h:Path<H>|match reader(rows(h)) {Some(q)=>seq![q],None=>seq![]}
}
pub open spec fn raw_policy<H>(reader:p::Reader<H>,test:Test<H>)->game::Policy<p::Probe,p::Row<H>> {
    |h:Path<H>,n:nat|if n>0 && reader(rows(h)).is_some() {2int}
        else if test(rows(h)) {0int} else {1int}
}
proof fn raw_accept<H>(t:Tape<H>,h:Path<H>,n:nat,reader:p::Reader<H>,test:Test<H>)
    ensures original(t,h,n,reader,test)==tapes::accepts(t,h,n,chosen_menu(reader),raw_policy(reader,test)),
    decreases n
{
    if n>0 && reader(rows(h)).is_some() {
        let q=reader(rows(h)).unwrap();
        raw_accept(t,h.push((q,t(h,q))),(n-1) as nat,reader,test);
    }
}

proof fn add_children<R>(rs:Seq<R>,x:spec_fn(R)->nat,y:spec_fn(R)->nat,c:spec_fn(R)->nat)
    requires forall|r:R| #[trigger] rs.contains(r) ==> c(r)<=x(r)+y(r),
    ensures law::sum(rs,c)<=law::sum(rs,x)+law::sum(rs,y),
    decreases rs.len()
{
    if rs.len()>0 {
        let pre=rs.drop_last();
        assert forall|r:R| #[trigger] pre.contains(r) implies rs.contains(r) by {
            let i=choose|i:int| 0<=i<pre.len() && pre[i]==r;assert(rs[i]==r);
        }
        assert(rs.contains(rs.last())) by {assert(rs.last()==rs[rs.len()-1]);}
        add_children(pre,x,y,c);
    }
}

proof fn stop_votes<H>(xs:Runs<H>,h:Path<H>,n:nat,m:game::Menu<p::Probe,p::Row<H>>,
    f:game::Policy<p::Probe,p::Row<H>>)
    requires f(h,n)==0,
    ensures tapes::votes(xs,h,n,m,f)==tapes::mass(xs,h),
    decreases xs.len()
{if xs.len()>0 {stop_votes(xs.drop_last(),h,n,m,f);}}

pub proof fn reached_loss<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat,c:Credit<H>,reader:p::Reader<H>,test:Test<H>)
    requires branch_credit(a,b,h,n,c),
    ensures ({
        let m=chosen_menu(reader);let f=raw_policy(reader,test);
        c(h,n)<=tapes::votes(a,h,n,m,tapes::flip(f))+tapes::votes(b,h,n,m,f)
    }),
    decreases n
{
    let m=chosen_menu(reader);let f=raw_policy(reader,test);let g=tapes::flip(f);
    if c(h,n)>0 {
        if f(h,n)==0 {stop_votes(b,h,n,m,f);}
        else if f(h,n)==1 {stop_votes(a,h,n,m,g);}
        else {
            let q=reader(rows(h)).unwrap();let rs=tapes::joint_replies(a,b)(h,q);let k=(n-1) as nat;
            tapes::independent_branches(a,b,m);assert(m(h).contains(q)) by {assert(m(h)[0]==q);}
            tapes::count_probe(a,h,n,m,g,q,rs);tapes::count_probe(b,h,n,m,f,q,rs);
            let x=|r:p::Row<H>|tapes::votes(a,h.push((q,r)),k,m,g);
            let y=|r:p::Row<H>|tapes::votes(b,h.push((q,r)),k,m,f);
            let child=|r:p::Row<H>|c(h.push((q,r)),k);
            assert forall|r:p::Row<H>| #[trigger] rs.contains(r) implies child(r)<=x(r)+y(r) by {
                reached_loss(a,b,h.push((q,r)),k,c,reader,test);
            }
            add_children(rs,x,y,child);
        }
    }
}

pub proof fn raw_vote_count<H>(xs:Runs<H>,n:nat,reader:p::Reader<H>,test:Test<H>)
    ensures yes(xs,n,reader,test)==tapes::votes(xs,seq![],n,chosen_menu(reader),raw_policy(reader,test)),
    decreases xs.len()
{
    if xs.len()>0 {raw_accept(xs.last().0,seq![],n,reader,test);raw_vote_count(xs.drop_last(),n,reader,test);}
}

pub proof fn partial_branch_bound<H>(a:Runs<H>,b:Runs<H>,l:nat,r:nat,la:nat,rb:nat,n:nat,c:Credit<H>,
    reader:p::Reader<H>,test:Test<H>)
    requires l>0,r>0,tapes::mass(a,seq![])<=l,tapes::mass(b,seq![])<=r,
        yes(a,n,reader,test)<=la,la+tapes::mass(a,seq![])<=yes(a,n,reader,test)+l,
        yes(b,n,reader,test)<=rb,rb+tapes::mass(b,seq![])<=yes(b,n,reader,test)+r,
        branch_credit(scaled(a,r),scaled(b,l),seq![],n,c),
    ensures ({
        let common=c(seq![],n);let gap=(la*r) as int-(rb*l) as int;
        -((l*r) as int)+common<=gap<=(l*r) as int-common
    }),
{
    let h=Seq::empty();let x=scaled(a,r);let y=scaled(b,l);let m=chosen_menu(reader);
    let f=raw_policy(reader,test);let no=|v:p::History<H>|!test(v);
    assert(raw_policy(reader,no) =~= tapes::flip(f));
    assert(tapes::flip(tapes::flip(f)) =~= f);
    assert forall|path:Path<H>,k:nat| k<=n implies 0<=#[trigger] f(path,k)<2+(if k>0 {m(path).len()} else {0nat}) by {};
    reached_loss(x,y,h,n,c,reader,test);reached_loss(x,y,h,n,c,reader,no);
    tapes::opposite_mass(x,h,n,m,f);tapes::opposite_mass(y,h,n,m,f);
    raw_vote_count(x,n,reader,test);raw_vote_count(y,n,reader,test);
    scaled_events(a,r,n,reader,test,f);scaled_events(b,l,n,reader,test,f);
    let am=tapes::mass(a,h);let bm=tapes::mass(b,h);let u=yes(a,n,reader,test);let v=yes(b,n,reader,test);
    assert(u*r<=la*r && v*l<=rb*l && la*r+am*r<=u*r+l*r && rb*l+bm*l<=v*l+l*r)
        by(nonlinear_arith) requires u<=la,v<=rb,la+am<=u+l,rb+bm<=v+r;
}
}

verus! {
// Finite witness: each individual probe has the same two equally likely
// visible markers, while a second probe can expose their correlation.
pub open spec fn marker(flip_on_poll:bool,bit:bool)->Tape<bool> {
    |_:Path<bool>,q:p::Probe| (bit!=(flip_on_poll && q==p::Probe::Poll),None)
}
pub proof fn branch_example(reader:p::Reader<bool>,test:Test<bool>)
    ensures ({
        let a=seq![(marker(false,false),1nat),(marker(false,true),1nat)];
        let b=seq![(marker(true,false),1nat),(marker(true,true),1nat)];
        let twice=|v:p::History<bool>|Some(if v.len()==0 {p::Probe::Count} else {p::Probe::Poll});
        let same=|v:p::History<bool>| v.len()==2 && v[0].0==v[1].0;
        &&& yes(a,1,reader,test)==yes(b,1,reader,test)
        &&& yes(a,2,twice,same)==2 && yes(b,2,twice,same)==0
    }),
{
    let h:Path<bool>=seq![];
    let a=seq![(marker(false,false),1nat),(marker(false,true),1nat)];
    let b=seq![(marker(true,false),1nat),(marker(true,true),1nat)];
    assert(a.drop_last() =~= seq![(marker(false,false),1nat)]);
    assert(b.drop_last() =~= seq![(marker(true,false),1nat)]);
    reveal_with_fuel(law::sum,3);
    reveal_with_fuel(original,3);
    if reader(rows(h)).is_some() {
        let q=reader(rows(h)).unwrap();
        if q==p::Probe::Poll {
            assert(marker(false,false)(h,q)==marker(true,true)(h,q));
            assert(marker(false,true)(h,q)==marker(true,false)(h,q));
        } else {
            assert(marker(false,false)(h,q)==marker(true,false)(h,q));
            assert(marker(false,true)(h,q)==marker(true,true)(h,q));
        }
    }
}
}

verus! {
// Largest admissible integer at most cap. Zero is always admissible below.
pub open spec fn greatest(cap:nat,ok:spec_fn(nat)->bool)->nat decreases cap {
    if ok(cap) || cap==0 {cap} else {greatest((cap-1) as nat,ok)}
}
proof fn greatest_spec(cap:nat,ok:spec_fn(nat)->bool)
    requires ok(0),
    ensures greatest(cap,ok)<=cap,ok(greatest(cap,ok)),
        forall|i:nat| i<=cap && #[trigger] ok(i) ==> i<=greatest(cap,ok),
    decreases cap
{
    if !ok(cap) && cap>0 {greatest_spec((cap-1) as nat,ok);}
}

pub open spec fn admissible<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,prev:spec_fn(Path<H>)->nat)
    ->spec_fn(nat)->bool
{
    |i:nat|forall|q:p::Probe| i<=law::sum(#[trigger] tapes::joint_replies(a,b)(h,q),
        |r:p::Row<H>|prev(h.push((q,r))))
}

pub open spec fn overlap<H>(a:Runs<H>,b:Runs<H>,n:nat)->spec_fn(Path<H>)->nat decreases n {
    |h:Path<H>|{
        let left=tapes::mass(a,h);let right=tapes::mass(b,h);
        let cap=if left<=right {left} else {right};
        if n==0 {cap} else {greatest(cap,admissible(a,b,h,overlap(a,b,(n-1) as nat)))}
    }
}

pub proof fn overlap_valid<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat)
    ensures branch_credit(a,b,h,n,|s:Path<H>,k:nat|overlap(a,b,k)(s)),
    decreases n
{
    if n>0 {
        let cap=if tapes::mass(a,h)<=tapes::mass(b,h) {tapes::mass(a,h)} else {tapes::mass(b,h)};
        let k=(n-1) as nat;
        let ok=admissible(a,b,h,overlap(a,b,k));
        assert(overlap(a,b,n)(h)==greatest(cap,ok));
        greatest_spec(cap,ok);
        assert(ok(overlap(a,b,n)(h)));
        let c:Credit<H>=|s:Path<H>,j:nat|overlap(a,b,j)(s);
        assert forall|q:p::Probe| {
            let rs=#[trigger] tapes::joint_replies(a,b)(h,q);
            &&& overlap(a,b,n)(h)<=law::sum(rs,|r:p::Row<H>|c(h.push((q,r)),k))
            &&& forall|r:p::Row<H>| #[trigger] rs.contains(r) ==> branch_credit(a,b,h.push((q,r)),k,c)
        } by {
            let rs=tapes::joint_replies(a,b)(h,q);
            let prev=overlap(a,b,k);
            assert(overlap(a,b,n)(h)<=law::sum(rs,|r:p::Row<H>|prev(h.push((q,r)))));
            assert((|r:p::Row<H>|prev(h.push((q,r)))) =~= (|r:p::Row<H>|c(h.push((q,r)),k)));
            assert forall|r:p::Row<H>| #[trigger] rs.contains(r)
            implies branch_credit(a,b,h.push((q,r)),k,c) by {
                overlap_valid(a,b,h.push((q,r)),k);
            }
        }
    }
}

pub proof fn overlap_dominates<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat,c:Credit<H>)
    requires branch_credit(a,b,h,n,c),
    ensures c(h,n)<=overlap(a,b,n)(h),
    decreases n
{
    if n>0 && c(h,n)>0 {
        let cap=if tapes::mass(a,h)<=tapes::mass(b,h) {tapes::mass(a,h)} else {tapes::mass(b,h)};
        let k=(n-1) as nat;
        let ok=admissible(a,b,h,overlap(a,b,k));
        assert forall|q:p::Probe| c(h,n)<=law::sum(#[trigger] tapes::joint_replies(a,b)(h,q),
            |r:p::Row<H>|overlap(a,b,k)(h.push((q,r)))) by {
            let rs=tapes::joint_replies(a,b)(h,q);
            let child=|r:p::Row<H>|c(h.push((q,r)),k);
            let value=|r:p::Row<H>|overlap(a,b,k)(h.push((q,r)));
            assert forall|r:p::Row<H>| #[trigger] rs.contains(r) implies child(r)<=value(r) by {
                overlap_dominates(a,b,h.push((q,r)),k,c);
            }
            tapes::zero(rs);
            add_children(rs,value,|_:p::Row<H>|0nat,child);
        }
        assert(ok(c(h,n)));
        assert(overlap(a,b,n)(h)==greatest(cap,ok));
        greatest_spec(cap,ok);
        assert(c(h,n)<=greatest(cap,ok));
    }
}
}

verus! {
pub proof fn derived_overlap_bound<H>(a:Runs<H>,b:Runs<H>,l:nat,r:nat,la:nat,rb:nat,n:nat,
    reader:p::Reader<H>,test:Test<H>)
    requires l>0,r>0,tapes::mass(a,seq![])<=l,tapes::mass(b,seq![])<=r,
        yes(a,n,reader,test)<=la,la+tapes::mass(a,seq![])<=yes(a,n,reader,test)+l,
        yes(b,n,reader,test)<=rb,rb+tapes::mass(b,seq![])<=yes(b,n,reader,test)+r,
    ensures ({
        let common=overlap(scaled(a,r),scaled(b,l),n)(seq![]);
        let gap=(la*r) as int-(rb*l) as int;
        -((l*r) as int)+common<=gap<=(l*r) as int-common
    }),
{
    let x=scaled(a,r);let y=scaled(b,l);
    overlap_valid(x,y,seq![],n);
    partial_branch_bound(a,b,l,r,la,rb,n,|s:Path<H>,k:nat|overlap(x,y,k)(s),reader,test);
}
}

verus! {
pub open spec fn demand(q:p::Probe)->nat {
    match q {p::Probe::Read(k)=>k,_=>0}
}

// A finite search drops larger actions from the certificate checks.
pub open spec fn limited_credit<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat,c:Credit<H>,limit:nat)
    ->bool decreases n
{
    let v=c(h,n);
    v==0 || (v<=tapes::mass(a,h) && v<=tapes::mass(b,h) &&
        (n==0 || forall|q:p::Probe| demand(q)<=limit ==> {
            let rs=#[trigger] tapes::joint_replies(a,b)(h,q);
            let k=(n-1) as nat;
            &&& v<=law::sum(rs,|r:p::Row<H>|c(h.push((q,r)),k))
            &&& forall|r:p::Row<H>| #[trigger] rs.contains(r) ==> limited_credit(a,b,h.push((q,r)),k,c,limit)
        }))
}

pub proof fn restrict_credit<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat,c:Credit<H>,limit:nat)
    requires branch_credit(a,b,h,n,c),
    ensures limited_credit(a,b,h,n,c,limit),
    decreases n
{
    if n>0 && c(h,n)>0 {
        assert forall|q:p::Probe| demand(q)<=limit implies {
            let rs=#[trigger] tapes::joint_replies(a,b)(h,q);
            let k=(n-1) as nat;
            &&& c(h,n)<=law::sum(rs,|r:p::Row<H>|c(h.push((q,r)),k))
            &&& forall|r:p::Row<H>| #[trigger] rs.contains(r) ==> limited_credit(a,b,h.push((q,r)),k,c,limit)
        } by {
            let rs=tapes::joint_replies(a,b)(h,q);let k=(n-1) as nat;
            assert forall|r:p::Row<H>| #[trigger] rs.contains(r) implies limited_credit(a,b,h.push((q,r)),k,c,limit) by {
                restrict_credit(a,b,h.push((q,r)),k,c,limit);
            }
        }
    }
}

pub open spec fn sufficient<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat,start:nat)->bool {
    forall|limit:nat,c:Credit<H>| limit>=start && #[trigger] limited_credit(a,b,h,n,c,limit)
        ==> c(h,n)<=overlap(a,b,n)(h)
}

spec fn largest<R>(rs:Seq<R>,f:spec_fn(R)->nat)->nat decreases rs.len() {
    if rs.len()==0 {0} else {
        let earlier=largest(rs.drop_last(),f);let last=f(rs.last());
        if earlier>last {earlier} else {last}
    }
}
proof fn largest_bounds<R>(rs:Seq<R>,f:spec_fn(R)->nat)
    ensures forall|r:R| #[trigger] rs.contains(r) ==> f(r)<=largest(rs,f),
    decreases rs.len()
{
    if rs.len()>0 {
        let pre=rs.drop_last();largest_bounds(pre,f);
        assert(rs =~= pre.push(rs.last()));
        assert forall|r:R| #[trigger] rs.contains(r) implies f(r)<=largest(rs,f) by {
            let i=choose|i:int|0<=i<rs.len() && rs[i]==r;
            if i<pre.len() {assert(pre[i]==r);assert(pre.contains(r));}
        }
    }
}

// For fixed laws and horizon a finite search eventually attains the raw
// optimum. The sufficient limit may depend on the full timing laws.
pub proof fn finite_suffices<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat)
    ensures exists|limit:nat| #[trigger] sufficient(a,b,h,n,limit),
    decreases n
{
    let left=tapes::mass(a,h);let right=tapes::mass(b,h);
    let cap=if left<=right {left} else {right};let value=overlap(a,b,n)(h);
    if n==0 || value==cap {
        assert(sufficient(a,b,h,n,0));
    } else {
        let k=(n-1) as nat;let prev=overlap(a,b,k);
        let ok=admissible(a,b,h,prev);
        greatest_spec(cap,ok);
        assert(value==greatest(cap,ok));
        assert(!ok(value+1));
        let q=choose|q:p::Probe| law::sum(#[trigger] tapes::joint_replies(a,b)(h,q),
            |r:p::Row<H>|prev(h.push((q,r))))<value+1;
        let rs=tapes::joint_replies(a,b)(h,q);
        let bound=|r:p::Row<H>|choose|m:nat|sufficient(a,b,h.push((q,r)),k,m);
        assert forall|r:p::Row<H>| #[trigger] rs.contains(r) implies sufficient(a,b,h.push((q,r)),k,bound(r)) by {
            finite_suffices(a,b,h.push((q,r)),k);
        }
        largest_bounds(rs,bound);
        let subtree=largest(rs,bound);
        let start=if demand(q)>subtree {demand(q)} else {subtree};
        assert forall|limit:nat,c:Credit<H>| limit>=start && #[trigger] limited_credit(a,b,h,n,c,limit)
            implies c(h,n)<=value by {
            if c(h,n)>0 {
                let child=|r:p::Row<H>|c(h.push((q,r)),k);
                let raw=|r:p::Row<H>|prev(h.push((q,r)));
                assert forall|r:p::Row<H>| #[trigger] rs.contains(r) implies child(r)<=raw(r) by {
                    assert(demand(q)<=limit && bound(r)<=limit);
                    assert(limited_credit(a,b,h.push((q,r)),k,c,limit));
                    assert(sufficient(a,b,h.push((q,r)),k,bound(r)));
                }
                tapes::zero(rs);
                add_children(rs,raw,|_:p::Row<H>|0nat,child);
            }
        }
        assert(sufficient(a,b,h,n,start));
    }
}
}

verus! {
// One elapsed tick can depend on the requested length even for empty data.
pub proof fn no_universal_limit(limit:nat,reader:p::Reader<nat>,test:Test<nat>)
    requires reader(seq![]).is_some() ==> demand(reader(seq![]).unwrap())<=limit,
    ensures ({
        let a:Tape<nat>=|_,_|(1nat,None);
        let b:Tape<nat>=|_,q:p::Probe|(if demand(q)>limit {2nat} else {1nat},None);
        let read=|_:p::History<nat>|Some(p::Probe::Read(limit+1));
        let one=|v:p::History<nat>|v.len()==1 && v[0].0==1;
        &&& original(a,seq![],1,reader,test)==original(b,seq![],1,reader,test)
        &&& original(a,seq![],1,read,one) && !original(b,seq![],1,read,one)
    }),
{
    let empty:Path<nat>=seq![];
    assert(rows(empty) =~= seq![]);
    reveal_with_fuel(original,2);
}
}

verus! {
pub open spec fn plateau<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat,start:nat)->bool {
    let raw=|s:Path<H>,k:nat|overlap(a,b,k)(s);
    forall|limit:nat| limit>=start ==> (
        #[trigger] limited_credit(a,b,h,n,raw,limit) && sufficient(a,b,h,n,limit))
}
pub proof fn finite_plateau<H>(a:Runs<H>,b:Runs<H>,h:Path<H>,n:nat)
    ensures exists|start:nat| #[trigger] plateau(a,b,h,n,start),
{
    finite_suffices(a,b,h,n);
    let start=choose|m:nat| sufficient(a,b,h,n,m);
    let raw=|s:Path<H>,k:nat|overlap(a,b,k)(s);
    overlap_valid(a,b,h,n);
    assert forall|limit:nat| limit>=start implies
        #[trigger] limited_credit(a,b,h,n,raw,limit) && sufficient(a,b,h,n,limit) by {
        restrict_credit(a,b,h,n,raw,limit);
    }
    assert(plateau(a,b,h,n,start));
}
}

verus! {
// Completed row transcript of the audited reader on a single execution tape.
pub open spec fn recorded<H>(t:Tape<H>,h:Path<H>,n:nat,reader:p::Reader<H>)->p::History<H>
    decreases n
{
    if n==0 || reader(rows(h)).is_none() {rows(h)} else {
        let q=reader(rows(h)).unwrap();
        recorded(t,h.push((q,t(h,q))),(n-1) as nat,reader)
    }
}

proof fn recording<H>(t:Tape<H>,h:Path<H>,n:nat,reader:p::Reader<H>,test:Test<H>)
    ensures rows(h).is_prefix_of(recorded(t,h,n,reader)),
        original(t,h,n,reader,test)==test(recorded(t,h,n,reader)),
    decreases n
{
    if n>0 && reader(rows(h)).is_some() {
        let q=reader(rows(h)).unwrap();let r=t(h,q);let next=h.push((q,r));
        assert(rows(next) =~= rows(h).push(r));
        recording(t,next,(n-1) as nat,reader,test);
        let end=recorded(t,next,(n-1) as nat,reader);
        assert forall|i:int| 0<=i<rows(h).len() implies #[trigger] rows(h)[i]==end[i] by {
            assert(rows(next)[i]==end[i]);
        }
    }
}

// Stop before consulting any later recorded row. Once the next probe
// differs, that probe's reply and all subsequent observations are unknown.
pub open spec fn replay_reader<H>(log:p::History<H>,v:p::History<H>,n:nat,
    source:p::Reader<H>,target:p::Reader<H>)->Option<p::History<H>> decreases n
{
    if n==0 || target(v).is_none() {Some(v)}
    else if source(v)!=target(v) || v.len()>=log.len() {None}
    else {replay_reader(log,v.push(log[v.len() as int]),(n-1) as nat,source,target)}
}

pub proof fn replay_sound<H>(t:Tape<H>,h:Path<H>,n:nat,source:p::Reader<H>,target:p::Reader<H>,test:Test<H>)
    ensures ({
        let d=replay_reader(recorded(t,h,n,source),rows(h),n,source,target);
        d.is_some() ==> test(d.unwrap())==original(t,h,n,target,test)
    }),
    decreases n
{
    if n>0 && target(rows(h)).is_some() && source(rows(h))==target(rows(h)) {
        let q=target(rows(h)).unwrap();let r=t(h,q);let next=h.push((q,r));
        let k=(n-1) as nat;let log=recorded(t,next,k,source);
        assert(rows(next) =~= rows(h).push(r));
        recording(t,next,k,source,test);
        let i=rows(h).len() as int;
        assert(rows(next)[i]==r);
        assert(0<=i<rows(next).len());
        assert(rows(next)[i]==log[i]);
        replay_sound(t,next,k,source,target,test);
    }
}

pub enum ReplayCase { CertainYes, PossibleYes, Unresolved }

pub open spec fn replay_tests<H>(source:p::Reader<H>,target:p::Reader<H>,n:nat,test:Test<H>,mode:ReplayCase)->Test<H> {
    |log:p::History<H>|{
        let d=replay_reader(log,seq![],n,source,target);
        match mode {
            ReplayCase::Unresolved=>d.is_none(),
            ReplayCase::CertainYes=>d.is_some() && test(d.unwrap()),
            ReplayCase::PossibleYes=>d.is_none() || test(d.unwrap()),
        }
    }
}

pub proof fn replay_counts<H>(xs:Runs<H>,n:nat,source:p::Reader<H>,target:p::Reader<H>,test:Test<H>)
    ensures ({
        let count=|i:ReplayCase|yes(xs,n,source,replay_tests(source,target,n,test,i));
        &&& count(ReplayCase::CertainYes)<=yes(xs,n,target,test)<=count(ReplayCase::PossibleYes)
        &&& count(ReplayCase::PossibleYes)==count(ReplayCase::CertainYes)+count(ReplayCase::Unresolved)
    }),
    decreases xs.len()
{
    if xs.len()>0 {
        let t=xs.last().0;let h:Path<H>=seq![];
        assert(rows(h) =~= seq![]);
        replay_counts(xs.drop_last(),n,source,target,test);
        replay_sound(t,h,n,source,target,test);
        recording(t,h,n,source,replay_tests(source,target,n,test,ReplayCase::CertainYes));
        recording(t,h,n,source,replay_tests(source,target,n,test,ReplayCase::PossibleYes));
        recording(t,h,n,source,replay_tests(source,target,n,test,ReplayCase::Unresolved));
    }
}

proof fn scale_interval(low:nat,value:nat,high:nat,unknown:nat,k:nat)
    requires low<=value<=high,high==low+unknown,
    ensures low*k<=value*k<=high*k,high*k==low*k+unknown*k,
{assert(low*k<=value*k<=high*k && high*k==low*k+unknown*k) by(nonlinear_arith)
    requires low<=value<=high,high==low+unknown;}
// All probabilities are cross-multiplied by the two full arm totals l,r.
// Only the smaller normalized mass of unresolved logs is added to the
// source advantage, even if the other arm has a much larger unknown share.
pub proof fn transfer_reader_bound<H>(a:Runs<H>,b:Runs<H>,l:nat,r:nat,n:nat,
    source:p::Reader<H>,target:p::Reader<H>,test:Test<H>,bound:nat)
    requires l>0,r>0,l==tapes::mass(a,seq![]),r==tapes::mass(b,seq![]),
        forall|f:Test<H>| {
            let gap=(#[trigger] yes(a,n,source,f)*r) as int-(yes(b,n,source,f)*l) as int;
            -(bound as int)<=gap<=bound
        },
    ensures ({
        let missing=replay_tests(source,target,n,test,ReplayCase::Unresolved);
        let x=yes(a,n,source,missing)*r;let y=yes(b,n,source,missing)*l;
        let cost=bound+if x<y {x} else {y};
        let gap=(yes(a,n,target,test)*r) as int-(yes(b,n,target,test)*l) as int;
        -(cost as int)<=gap<=cost
    }),
{
    replay_counts(a,n,source,target,test);replay_counts(b,n,source,target,test);
    let f=|i:ReplayCase|replay_tests(source,target,n,test,i);
    let x=|i:ReplayCase|yes(a,n,source,f(i))*r;let y=|i:ReplayCase|yes(b,n,source,f(i))*l;
    scale_interval(yes(a,n,source,f(ReplayCase::CertainYes)),yes(a,n,target,test),yes(a,n,source,f(ReplayCase::PossibleYes)),yes(a,n,source,f(ReplayCase::Unresolved)),r);
    scale_interval(yes(b,n,source,f(ReplayCase::CertainYes)),yes(b,n,target,test),yes(b,n,source,f(ReplayCase::PossibleYes)),yes(b,n,source,f(ReplayCase::Unresolved)),l);
    assert(-(bound as int)<=x(ReplayCase::CertainYes) as int-y(ReplayCase::CertainYes) as int<=bound);
    assert(-(bound as int)<=x(ReplayCase::PossibleYes) as int-y(ReplayCase::PossibleYes) as int<=bound);
}
}
