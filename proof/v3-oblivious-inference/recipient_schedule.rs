//! Adaptive read histories under a public sampled write and close schedule.
use crate::recipient_probes as p;
use crate::release_jitter as j;
use vstd::prelude::*;

verus! {
pub type Policy=spec_fn(Seq<p::Reply>)->Option<(nat,nat,p::Cmd)>;
pub type Clock=spec_fn(Seq<p::Reply>,nat,nat)->nat;

pub open spec fn point(r:p::Call,t:nat)->p::Call {p::Call{start:t,end:t,..r}}
pub open spec fn every(b:p::Bounds,d:Seq<u8>,u:nat,rows:Seq<p::Call>)->p::Bounds
    decreases rows.len(),
{
    if rows.len()==0 {b} else {
        let r=rows[0];let (l,h)=p::band(d,u,r);
        let first=p::restrict(b,point(r,r.start),l,h);
        let last=p::restrict(first,point(r,r.end),l,h);
        every(last,d,u+p::consumed(r.got),rows.drop_first())
    }
}
pub open spec fn follows(policy:Policy,prefix:Seq<p::Reply>,rows:Seq<p::Call>)->bool
    decreases rows.len(),
{
    rows.len()==0 || ({
        let r=rows[0];
        &&& r.start<=r.end && policy(prefix)==Some((r.start,r.end,r.cmd))
        &&& follows(policy,prefix.push(r.got),rows.drop_first())
    })
}

// Matching the measured prefix, with early stopping on the first
// discrepancy. Clock is an arbitrary linearization rule on each reached
// syscall window. It can be correlated with both sampled event times.
pub open spec fn same(policy:Policy,clock:Clock,w:nat,c:nat,d:Seq<u8>,u:nat,
    prefix:Seq<p::Reply>,rows:Seq<p::Call>)->bool decreases rows.len(),
{
    rows.len()==0 || ({
        let r=rows[0];let t=clock(prefix,w,c);
        &&& policy(prefix)==Some((r.start,r.end,r.cmd))
        &&& r.start<=t<=r.end
        &&& p::allowed(d,u,r,p::phase(w,c,t))
        &&& same(policy,clock,w,c,d,u+p::consumed(r.got),prefix.push(r.got),rows.drop_first())
    })
}
pub open spec fn valid(clock:Clock,w:nat,c:nat,prefix:Seq<p::Reply>,rows:Seq<p::Call>)->bool
    decreases rows.len(),
{
    rows.len()==0 || (rows[0].start<=clock(prefix,w,c)<=rows[0].end &&
        valid(clock,w,c,prefix.push(rows[0].got),rows.drop_first()))
}
pub proof fn refined(b:p::Bounds,policy:Policy,clock:Clock,w:nat,c:nat,d:Seq<u8>,u:nat,
    prefix:Seq<p::Reply>,rows:Seq<p::Call>)
    requires w<c,u<=d.len(),follows(policy,prefix,rows),valid(clock,w,c,prefix,rows),
    ensures p::admits(every(b,d,u,rows),w,c) ==> same(policy,clock,w,c,d,u,prefix,rows) && p::admits(b,w,c),
        same(policy,clock,w,c,d,u,prefix,rows) && p::admits(b,w,c) ==> p::admits(p::read_fit(b,d,u,rows),w,c),
    decreases rows.len(),
{
    if rows.len()>0 {
        let r=rows[0];let (l,h)=p::band(d,u,r);let t=clock(prefix,w,c);
        let a=point(r,r.start);let z=point(r,r.end);
        let first=p::restrict(b,a,l,h);let last=p::restrict(first,z,l,h);
        let tail=rows.drop_first();let used=u+p::consumed(r.got);let ph=p::phase(w,c,t);
        p::phases(d,u,r,ph);
        if p::admits(every(b,d,u,rows),w,c) {
            shrinking(last,d,used,tail,w,c);
            p::phases(d,u,r,p::phase(w,c,r.start));
            p::phases(d,u,r,p::phase(w,c,r.end));
            assert(l<=p::phase(w,c,r.start)<=ph<=p::phase(w,c,r.end)<=h);
            refined(last,policy,clock,w,c,d,used,prefix.push(r.got),tail);
        }
        if same(policy,clock,w,c,d,u,prefix,rows) && p::admits(b,w,c) {
            let next=p::restrict(b,r,l,h);
            assert(p::explains(w,c,d,u,r));
            p::syscall(b,w,c,d,u,r);
            refined(next,policy,clock,w,c,d,used,prefix.push(r.got),tail);
        }
    }
}
proof fn shrinking(b:p::Bounds,d:Seq<u8>,u:nat,rows:Seq<p::Call>,w:nat,c:nat)
    ensures p::admits(every(b,d,u,rows),w,c) ==> p::admits(b,w,c),
    decreases rows.len(),
{
    if rows.len()>0 {
        let r=rows[0];let (l,h)=p::band(d,u,r);
        let next=p::restrict(p::restrict(b,point(r,r.start),l,h),point(r,r.end),l,h);
        shrinking(next,d,u+p::consumed(r.got),rows.drop_first(),w,c);
    }
}
}

verus! {
pub open spec fn execute(policy:Policy,clock:Clock,w:nat,c:nat,d:Seq<u8>,u:nat,h:Seq<p::Reply>,n:nat)
    ->Seq<p::Reply> decreases n,
{
    if n==0 {h} else {
        match policy(h) {
            None=>h,
            Some((_,_,cmd))=>{
                let got=p::result(d,u,p::phase(w,c,clock(h,w,c)),cmd);
                execute(policy,clock,w,c,d,u+p::consumed(got),h.push(got),(n-1) as nat)
            }
        }
    }
}

proof fn retains(policy:Policy,clock:Clock,w:nat,c:nat,d:Seq<u8>,u:nat,h:Seq<p::Reply>,n:nat,i:int)
    requires 0<=i<h.len(),
    ensures i<execute(policy,clock,w,c,d,u,h,n).len(),execute(policy,clock,w,c,d,u,h,n)[i]==h[i],
    decreases n,
{
    if n>0 {
        if let Some((_,_,cmd))=policy(h) {
            let got=p::result(d,u,p::phase(w,c,clock(h,w,c)),cmd);
            assert(h.push(got)[i]==h[i]);
            retains(policy,clock,w,c,d,u+p::consumed(got),h.push(got),(n-1) as nat,i);
        }
    }
}

pub open spec fn observed(rows:Seq<p::Call>)->Seq<p::Reply> {rows.map(|_:int,r:p::Call| r.got)}
pub proof fn execution(policy:Policy,clock:Clock,w:nat,c:nat,d:Seq<u8>,u:nat,h:Seq<p::Reply>,rows:Seq<p::Call>)
    requires follows(policy,h,rows),valid(clock,w,c,h,rows),
    ensures same(policy,clock,w,c,d,u,h,rows)==
        (execute(policy,clock,w,c,d,u,h,rows.len())==h+observed(rows)),
    decreases rows.len(),
{
    if rows.len()>0 {
        let r=rows[0];let tail=rows.drop_first();
        let got=p::result(d,u,p::phase(w,c,clock(h,w,c)),r.cmd);
        assert(h.push(r.got)+observed(tail) =~= h+observed(rows));
        if got==r.got {
            execution(policy,clock,w,c,d,u+p::consumed(got),h.push(got),tail);
        } else {
            let i=h.len() as int;
            retains(policy,clock,w,c,d,u+p::consumed(got),h.push(got),tail.len(),i);
            assert((h+observed(rows))[i]!=h.push(got)[i]);
        }
    } else { assert(h+observed(rows) =~= h); }
}

pub open spec fn rect(b:p::Bounds)->j::Targets {
    j::Targets{
        write:j::Span{start:b.ws,width:if b.ws<=b.we {(b.we-b.ws+1) as nat} else {0}},
        close:j::Span{start:b.cs,width:if b.cs<=b.ce {(b.ce-b.cs+1) as nat} else {0}},
    }
}
pub open spec fn within(t:j::Targets,w:nat,c:nat)->bool {j::inside(t.write,w) && j::inside(t.close,c)}
pub open spec fn portion(base:j::Targets,r:j::Targets)->nat {
    j::overlap(base.write,r.write).width*j::overlap(base.close,r.close).width
}

proof fn line_order(s:nat,n:nat,f:spec_fn(nat)->bool,g:spec_fn(nat)->bool)
    requires forall|k:nat| s<=k<s+n && #[trigger] f(k) ==> g(k),
    ensures j::line(s,n,f)<=j::line(s,n,g),
    decreases n,
{
    if n>0 {line_order(s,(n-1) as nat,f,g);}
}
pub proof fn grid_order(x:nat,n:nat,y:j::Span,f:j::Test,g:j::Test)
    requires forall|w:nat,c:nat| x<=w<x+n && j::inside(y,c) && #[trigger] f(w,c) ==> g(w,c),
    ensures j::grid(x,n,y,f)<=j::grid(x,n,y,g),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;grid_order(x,k,y,f,g);
        line_order(y.start,y.width,|c:nat| f(x+k,c),|c:nat| g(x+k,c));
    }
}

proof fn rectangle_count(t:j::Targets,b:p::Bounds)
    ensures j::count(t,|w:nat,c:nat| p::admits(b,w,c))==portion(t,rect(b)),
{
    let r=rect(b);j::intersection(t.write.start,t.write.width,t.close,r);
    assert((|w:nat,c:nat| p::admits(b,w,c)) =~= (|w:nat,c:nat| j::inside(r.write,w) && j::inside(r.close,c)));
}

// Divide by area(rect(b)) to get the matching probability when a public
// simulator draws its two integer delays independently and uniformly.
pub proof fn uniform(b:p::Bounds,policy:Policy,clock:Clock,d:Seq<u8>,rows:Seq<p::Call>)
    requires p::ordered(b),follows(policy,Seq::empty(),rows),
        forall|w:nat,c:nat| p::admits(b,w,c) ==> #[trigger] valid(clock,w,c,Seq::empty(),rows),
    ensures ({
        let t=rect(b);let h=Seq::empty();
        let accepted=|w:nat,c:nat| execute(policy,clock,w,c,d,0,h,rows.len())==observed(rows);
        &&& portion(t,rect(every(b,d,0,rows)))<=j::count(t,accepted)
        &&& j::count(t,accepted)<=portion(t,rect(p::read_fit(b,d,0,rows)))
    }),
{
    let t=rect(b);let h=Seq::empty();
    let low=every(b,d,0,rows);let high=p::read_fit(b,d,0,rows);
    let f=|w:nat,c:nat| execute(policy,clock,w,c,d,0,h,rows.len())==observed(rows);
    assert(h+observed(rows) =~= observed(rows));
    assert forall|w:nat,c:nat| within(t,w,c) implies
        ((p::admits(low,w,c) ==> #[trigger] f(w,c)) && (f(w,c) ==> p::admits(high,w,c))) by {
        refined(b,policy,clock,w,c,d,0,h,rows);
        execution(policy,clock,w,c,d,0,h,rows);
    }
    grid_order(t.write.start,t.write.width,t.close,|w:nat,c:nat| p::admits(low,w,c),f);
    grid_order(t.write.start,t.write.width,t.close,f,|w:nat,c:nat| p::admits(high,w,c));
    rectangle_count(t,low);rectangle_count(t,high);
}
}

verus! {
// A finite original law may correlate dispatch with the syscall clock.
// End of this projection is a common public budget, or an adaptive stop.
pub struct Draw { pub write:nat,pub close:nat,pub clock:Clock,pub weight:nat }
pub type Test=spec_fn(Seq<p::Reply>)->bool;
pub open spec fn mass(draws:Seq<Draw>,pick:spec_fn(Draw)->bool)->nat decreases draws.len() {
    if draws.len()==0 {0} else {let z=draws[0];
        (if pick(z) {z.weight} else {0nat})+mass(draws.drop_first(),pick)}
}
pub open spec fn vote(policy:Policy,d:Seq<u8>,n:nat,test:Test,z:Draw)->bool {
    test(execute(policy,z.clock,z.write,z.close,d,0,Seq::empty(),n))
}

proof fn extend_stop(policy:Policy,z:Draw,d:Seq<u8>,u:nat,h:Seq<p::Reply>,k:nat,n:nat)
    requires k<=n,policy(execute(policy,z.clock,z.write,z.close,d,u,h,k)).is_none(),
    ensures execute(policy,z.clock,z.write,z.close,d,u,h,k)==execute(policy,z.clock,z.write,z.close,d,u,h,n),
    decreases k,
{
    if k>0 && policy(h).is_some() {
        let cmd=policy(h).unwrap().2;
        let r=p::result(d,u,p::phase(z.write,z.close,(z.clock)(h,z.write,z.close)),cmd);
        extend_stop(policy,z,d,u+p::consumed(r),h.push(r),(k-1) as nat,(n-1) as nat);
    }
}

// Unqualified trials retain their original weight and may have any outcome.
pub open spec fn credited(b:p::Bounds,d:Seq<u8>,rows:Seq<p::Call>,z:Draw)->bool {
    p::admits(every(b,d,0,rows),z.write,z.close)
        && valid(z.clock,z.write,z.close,Seq::empty(),rows)
}

proof fn witness_mass(draws:Seq<Draw>,b:p::Bounds,policy:Policy,d:Seq<u8>,rows:Seq<p::Call>,n:nat,test:Test)
    requires p::ordered(b),follows(policy,Seq::empty(),rows),
        rows.len()<=n,rows.len()==n || policy(observed(rows)).is_none(),
    ensures ({
        let all=mass(draws,|_:Draw| true);
        let yes=mass(draws,|z:Draw| vote(policy,d,n,test,z));
        let good=mass(draws,|z:Draw| credited(b,d,rows,z));
        &&& yes<=all
        &&& if test(observed(rows)) {good<=yes} else {yes+good<=all}
    }),
    decreases draws.len(),
{
    if draws.len()>0 {
        let z=draws[0];let tail=draws.drop_first();
        witness_mass(tail,b,policy,d,rows,n,test);
        if credited(b,d,rows,z) {
            shrinking(b,d,0,rows,z.write,z.close);
            let h=Seq::empty();
            refined(b,policy,z.clock,z.write,z.close,d,0,h,rows);
            execution(policy,z.clock,z.write,z.close,d,0,h,rows);
            assert(h+observed(rows) =~= observed(rows));
            if rows.len()<n {extend_stop(policy,z,d,0,h,rows.len(),n);}
        }
    }
}

// Independently weighted real and ideal laws on the same mass scale.
// The common forced history can be established with different windows
// and dispatch bounds on each side. No coupling of their clocks is used.
pub proof fn stopped_advantage(left:Seq<Draw>,right:Seq<Draw>,lb:p::Bounds,rb:p::Bounds,
    lp:Policy,rp:Policy,ld:Seq<u8>,rd:Seq<u8>,lr:Seq<p::Call>,rr:Seq<p::Call>,n:nat,test:Test)
    requires p::ordered(lb),p::ordered(rb),
        follows(lp,Seq::empty(),lr),follows(rp,Seq::empty(),rr),observed(lr)==observed(rr),
        lr.len()<=n,lr.len()==n || lp(observed(lr)).is_none(),
        rr.len()<=n,rr.len()==n || rp(observed(rr)).is_none(),
        mass(left,|_:Draw| true)==mass(right,|_:Draw| true),
    ensures ({
        let total=mass(left,|_:Draw| true);
        let x=mass(left,|z:Draw| vote(lp,ld,n,test,z));
        let y=mass(right,|z:Draw| vote(rp,rd,n,test,z));
        let a=mass(left,|z:Draw| credited(lb,ld,lr,z));
        let b=mass(right,|z:Draw| credited(rb,rd,rr,z));
        let overlap=if a<b {a} else {b};
        &&& x+overlap<=y+total && y+overlap<=x+total
    }),
{
    witness_mass(left,lb,lp,ld,lr,n,test);
    witness_mass(right,rb,rp,rd,rr,n,test);
}
}

verus! {
// Marginal dispatch measurements suffice for conservative rectangle
// probabilities even when write and close delays are correlated.
pub proof fn marginal_box(draws:Seq<Draw>,r:p::Bounds)
    ensures ({
        let total=mass(draws,|_:Draw| true);
        let w=mass(draws,|z:Draw| r.ws<=z.write<=r.we);
        let c=mass(draws,|z:Draw| r.cs<=z.close<=r.ce);
        let both=mass(draws,|z:Draw| p::admits(r,z.write,z.close));
        &&& w+c<=total+both && both<=w && both<=c
    }),
    decreases draws.len(),
{
    if draws.len()>0 {marginal_box(draws.drop_first(),r);}
}
}

verus! {
pub struct Witness {pub bounds:p::Bounds,pub rows:Seq<p::Call>}
pub type Pair=(Witness,Witness);
pub open spec fn usable(z:Witness,policy:Policy,n:nat)->bool {
    p::ordered(z.bounds) && follows(policy,Seq::empty(),z.rows) && z.rows.len()<=n &&
        (z.rows.len()==n || policy(observed(z.rows)).is_none())
}
pub open spec fn catalog(pairs:Seq<Pair>,lp:Policy,rp:Policy,n:nat)->bool decreases pairs.len() {
    pairs.len()==0 || ({
        let (l,r)=pairs[0];
        &&& usable(l,lp,n) && usable(r,rp,n) && observed(l.rows)==observed(r.rows)
        &&& forall|i:int| 0<i<pairs.len() ==> observed((#[trigger] pairs[i]).0.rows)!=observed(l.rows)
        &&& catalog(pairs.drop_first(),lp,rp,n)
    })
}
pub open spec fn common_weight(left:Seq<Draw>,right:Seq<Draw>,ld:Seq<u8>,rd:Seq<u8>,q:Pair)->nat {
    let (l,r)=q;
    let a=mass(left,|z:Draw| credited(l.bounds,ld,l.rows,z));
    let b=mass(right,|z:Draw| credited(r.bounds,rd,r.rows,z));
    if a<b {a} else {b}
}
pub open spec fn saved(left:Seq<Draw>,right:Seq<Draw>,ld:Seq<u8>,rd:Seq<u8>,pairs:Seq<Pair>,test:Test)->nat
    decreases pairs.len(),
{
    if pairs.len()==0 {0} else {
        (if test(observed(pairs[0].0.rows)) {common_weight(left,right,ld,rd,pairs[0])} else {0nat})
        +saved(left,right,ld,rd,pairs.drop_first(),test)
    }
}
proof fn same_saved(left:Seq<Draw>,right:Seq<Draw>,ld:Seq<u8>,rd:Seq<u8>,pairs:Seq<Pair>,a:Test,b:Test)
    requires forall|i:int| 0<=i<pairs.len() ==> a(observed((#[trigger] pairs[i]).0.rows))==b(observed(pairs[i].0.rows)),
    ensures saved(left,right,ld,rd,pairs,a)==saved(left,right,ld,rd,pairs,b),
    decreases pairs.len(),
{
    if pairs.len()>0 {
        let t=pairs.drop_first();
        assert forall|i:int| 0<=i<t.len() implies a(observed((#[trigger] t[i]).0.rows))==b(observed(t[i].0.rows))
            by {assert(t[i]==pairs[i+1]);}
        same_saved(left,right,ld,rd,t,a,b);
    }
}
proof fn partition(draws:Seq<Draw>,policy:Policy,d:Seq<u8>,n:nat,test:Test,keep:Test)
    ensures mass(draws,|z:Draw| vote(policy,d,n,test,z))==
        mass(draws,|z:Draw| vote(policy,d,n,|h:Seq<p::Reply>| test(h) && keep(h),z))+
        mass(draws,|z:Draw| vote(policy,d,n,|h:Seq<p::Reply>| test(h) && !keep(h),z)),
    decreases draws.len(),
{if draws.len()>0 {partition(draws.drop_first(),policy,d,n,test,keep);}}

proof fn saved_votes(left:Seq<Draw>,right:Seq<Draw>,ld:Seq<u8>,rd:Seq<u8>,lp:Policy,rp:Policy,n:nat,
    pairs:Seq<Pair>,test:Test)
    requires catalog(pairs,lp,rp,n),
    ensures saved(left,right,ld,rd,pairs,test)<=mass(left,|z:Draw| vote(lp,ld,n,test,z)),
        saved(left,right,ld,rd,pairs,test)<=mass(right,|z:Draw| vote(rp,rd,n,test,z)),
    decreases pairs.len(),
{
    if pairs.len()>0 {
        let (l,r)=pairs[0];let tail=pairs.drop_first();let key=observed(l.rows);
        let keep=|h:Seq<p::Reply>| h==key;
        let yes=|h:Seq<p::Reply>| test(h) && keep(h);
        let rest=|h:Seq<p::Reply>| test(h) && !keep(h);
        witness_mass(left,l.bounds,lp,ld,l.rows,n,yes);witness_mass(right,r.bounds,rp,rd,r.rows,n,yes);
        partition(left,lp,ld,n,test,keep);partition(right,rp,rd,n,test,keep);
        assert forall|i:int| 0<=i<tail.len() implies test(observed((#[trigger] tail[i]).0.rows))==
                rest(observed(tail[i].0.rows)) by {assert(tail[i]==pairs[i+1]);}
        same_saved(left,right,ld,rd,tail,test,rest);
        saved_votes(left,right,ld,rd,lp,rp,n,tail,rest);
    }
}
proof fn saved_split(left:Seq<Draw>,right:Seq<Draw>,ld:Seq<u8>,rd:Seq<u8>,pairs:Seq<Pair>,test:Test)
    ensures saved(left,right,ld,rd,pairs,|_:Seq<p::Reply>| true)==
        saved(left,right,ld,rd,pairs,test)+saved(left,right,ld,rd,pairs,|h:Seq<p::Reply>| !test(h)),
    decreases pairs.len(),
{if pairs.len()>0 {saved_split(left,right,ld,rd,pairs.drop_first(),test);}}

proof fn complements(draws:Seq<Draw>,policy:Policy,d:Seq<u8>,n:nat,test:Test)
    ensures mass(draws,|_:Draw| true)==mass(draws,|z:Draw| vote(policy,d,n,test,z))+
        mass(draws,|z:Draw| vote(policy,d,n,|h:Seq<p::Reply>| !test(h),z)),
    decreases draws.len(),
{if draws.len()>0 {complements(draws.drop_first(),policy,d,n,test);}}

// Catalogs need not be exhaustive. Sum the common forced mass of
// disjoint complete stopped records. No mass is credited twice.
pub proof fn catalog_advantage(left:Seq<Draw>,right:Seq<Draw>,ld:Seq<u8>,rd:Seq<u8>,lp:Policy,rp:Policy,
    n:nat,pairs:Seq<Pair>,test:Test)
    requires catalog(pairs,lp,rp,n),mass(left,|_:Draw| true)==mass(right,|_:Draw| true),
    ensures ({
        let total=mass(left,|_:Draw| true);
        let covered=saved(left,right,ld,rd,pairs,|_:Seq<p::Reply>| true);
        let x=mass(left,|z:Draw| vote(lp,ld,n,test,z));let y=mass(right,|z:Draw| vote(rp,rd,n,test,z));
        &&& x+covered<=y+total && y+covered<=x+total
    }),
{
    saved_votes(left,right,ld,rd,lp,rp,n,pairs,test);
    saved_votes(left,right,ld,rd,lp,rp,n,pairs,|h:Seq<p::Reply>| !test(h));
    saved_split(left,right,ld,rd,pairs,test);
    complements(left,lp,ld,n,test);complements(right,rp,rd,n,test);
}
}

verus! {
// Two dispatch slots per event with exactly uniform marginals. Only their
// dependence changes. Marginals with total 2*m force cell weights
// [a, m-a; m-a, a]. The independent simulator assigns 1/4 to each cell.
pub open spec fn cell(a:bool)->int {if a {1} else {0}}
pub proof fn balanced(table:(nat,nat,nat,nat),m:nat)
    requires table.0+table.1==m,table.2+table.3==m,table.0+table.2==m,table.1+table.3==m,
    ensures table.0==table.3,table.1==table.2,table.0<=m,table.1==m-table.0,
{}

pub proof fn midpoint(m:nat,a:nat,test:spec_fn(bool,bool)->bool)
    requires a<=m,
    ensures ({
        let diag=cell(test(true,true))+cell(test(false,false));
        let off=cell(test(true,false))+cell(test(false,true));
        let diff=2*(a*diag+(m-a)*off)-m*(diag+off);
        // Divide by 4*m when m>0.
        &&& -(2*m as int)<=diff<=2*m
    }),
{
    let diag=cell(test(true,true))+cell(test(false,false));
    let off=cell(test(true,false))+cell(test(false,true));
    assert(2*(a*diag+(m-a)*off)-m*(diag+off)==(2*a-m)*(diag-off)) by(nonlinear_arith);
    assert(-(2*m as int)<=(2*a-m)*(diag-off)<=2*m) by(nonlinear_arith)
        requires -(m as int)<=2*a-m<=m,-2<=diag-off<=2;
}

pub open spec fn two_reads()->Policy {
    |h:Seq<p::Reply>| if h.len()==0 {Some((1_000_050_000,1_000_050_000,p::Cmd::Read(256)))}
    else if h.len()==1 {
        let cmd=if h[0]==p::Reply::Again {p::Cmd::Ready} else {p::Cmd::Read(1)};
        Some((1_100_050_000,1_100_050_000,cmd))
    } else {None}
}
pub open spec fn same_slot(h:Seq<p::Reply>)->bool {
    h.len()==2 && ((h[0]==p::Reply::Again && h[1]==p::Reply::Ready(true,false)) ||
        ((match h[0] {p::Reply::Data(bytes)=>bytes.len()>0,_=>false}) && h[1]==p::Reply::Data(Seq::empty())))
}
pub proof fn two_slot_test(d:Seq<u8>,early_write:bool,early_close:bool)
    requires 0<d.len()<=256,
    ensures ({
        let w=if early_write {1_000_000_000nat} else {1_000_100_000nat};
        let c=if early_close {1_100_000_000nat} else {1_100_100_000nat};
        let clock=|h:Seq<p::Reply>,_w:nat,_c:nat| if h.len()==0 {1_000_050_000nat} else {1_100_050_000nat};
        same_slot(execute(two_reads(),clock,w,c,d,0,Seq::empty(),2))==(early_write==early_close)
    }),
{
    reveal_with_fuel(execute,3);
    assert(d.subrange(0,d.len() as int) =~= d);
    assert(d.subrange(0,0) =~= Seq::<u8>::empty());
    assert(d.subrange(d.len() as int,d.len() as int) =~= Seq::<u8>::empty());
}

// The two endpoint laws give the reached test probabilities 0 and 1.
// Any one simulator, even with other possible replies, has gap >=1/2
// from at least one, as seen by this same test.
pub proof fn minimax_lower(yes:nat,total:nat)
    requires total>0,yes<=total,
    ensures 2*yes>=total || 2*(total-yes)>=total,
{}
}
