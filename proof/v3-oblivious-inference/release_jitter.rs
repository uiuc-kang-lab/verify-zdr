//! Independent uniform offsets on write and close targets in integer clock ticks.
use vstd::prelude::*;

verus! {
pub struct Span {pub start:nat,pub width:nat}
pub struct Targets {pub write:Span,pub close:Span}
pub type Test=spec_fn(nat,nat)->bool;

pub open spec fn inside(s:Span,t:nat)->bool {s.start<=t<s.start+s.width}
pub open spec fn overlap(a:Span,b:Span)->Span {
    let start=if a.start>b.start {a.start} else {b.start};
    let end=if a.start+a.width<b.start+b.width {a.start+a.width} else {b.start+b.width};
    Span{start,width:if end>start {(end-start) as nat} else {0}}
}
pub open spec fn area(t:Targets)->nat {t.write.width*t.close.width}
pub open spec fn line(s:nat,n:nat,f:spec_fn(nat)->bool)->nat decreases n {
    if n==0 {0} else {line(s,(n-1) as nat,f)+(if f((s+n-1) as nat) {1nat} else {0})}
}
pub open spec fn grid(x:nat,n:nat,y:Span,f:Test)->nat decreases n {
    if n==0 {0} else {
        grid(x,(n-1) as nat,y,f)+line(y.start,y.width,|k:nat| f((x+n-1) as nat,k))
    }
}
pub open spec fn count(t:Targets,f:Test)->nat {grid(t.write.start,t.write.width,t.close,f)}

pub proof fn line_bounds(s:nat,n:nat,f:spec_fn(nat)->bool)
    ensures line(s,n,f)<=n,
    decreases n,
{if n>0 {line_bounds(s,(n-1) as nat,f);}}

pub proof fn line_split(s:nat,a:nat,b:nat,f:spec_fn(nat)->bool)
    ensures line(s,a+b,f)==line(s,a,f)+line(s+a,b,f),
    decreases b,
{if b>0 {line_split(s,a,(b-1) as nat,f);}}

proof fn line_slice(s:Span,k:Span,f:spec_fn(nat)->bool)
    requires s.start<=k.start && k.start+k.width<=s.start+s.width,
    ensures line(k.start,k.width,f)<=line(s.start,s.width,f)<=line(k.start,k.width,f)+s.width-k.width,
{
    let a=(k.start-s.start) as nat;let b=(s.width-a-k.width) as nat;
    line_split(s.start,a+k.width,b,f);line_split(s.start,a,k.width,f);
    line_bounds(s.start,a,f);line_bounds(k.start+k.width,b,f);
}
proof fn grid_bounds(x:nat,n:nat,y:Span,f:Test)
    ensures grid(x,n,y,f)<=n*y.width,
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;grid_bounds(x,k,y,f);line_bounds(y.start,y.width,|z:nat| f(x+k,z));
        assert(n*y.width==k*y.width+y.width) by(nonlinear_arith) requires n==k+1;
    } else {assert(n*y.width==0) by(nonlinear_arith) requires n==0;}
}
pub proof fn grid_split(x:nat,a:nat,b:nat,y:Span,f:Test)
    ensures grid(x,a+b,y,f)==grid(x,a,y,f)+grid(x+a,b,y,f),
    decreases b,
{
    if b>0 {grid_split(x,a,(b-1) as nat,y,f);}
}
proof fn vertical(x:nat,n:nat,y:Span,sub:Span,f:Test)
    requires y.start<=sub.start && sub.start+sub.width<=y.start+y.width,
    ensures grid(x,n,sub,f)<=grid(x,n,y,f)<=grid(x,n,sub,f)+n*y.width-n*sub.width,
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;vertical(x,k,y,sub,f);
        line_slice(y,sub,|z:nat| f(x+k,z));
        assert(n*y.width==k*y.width+y.width && n*sub.width==k*sub.width+sub.width)
            by(nonlinear_arith) requires n==k+1;
    } else {assert(n*y.width==0 && n*sub.width==0) by(nonlinear_arith) requires n==0;}
}
proof fn common(t:Targets,sub:Targets,f:Test)
    requires t.write.start<=sub.write.start && sub.write.start+sub.write.width<=t.write.start+t.write.width,
        t.close.start<=sub.close.start && sub.close.start+sub.close.width<=t.close.start+t.close.width,
    ensures count(sub,f)<=count(t,f)<=count(sub,f)+area(t)-area(sub),
{
    let x=t.write.start;let a=(sub.write.start-x) as nat;let n=sub.write.width;
    let b=(t.write.width-a-n) as nat;
    grid_split(x,a+n,b,t.close,f);grid_split(x,a,n,t.close,f);
    grid_bounds(x,a,t.close,f);grid_bounds(x+a+n,b,t.close,f);
    vertical(sub.write.start,n,t.close,sub.close,f);
    assert(area(t)==a*t.close.width+n*t.close.width+b*t.close.width) by(nonlinear_arith)
        requires t.write.width==a+n+b;
}

pub proof fn hits(s:nat,n:nat,t:Span)
    ensures line(s,n,|v:nat| inside(t,v))==overlap(Span{start:s,width:n},t).width,
    decreases n,
{if n>0 {hits(s,(n-1) as nat,t);}}

pub proof fn intersection(x:nat,n:nat,y:Span,b:Targets)
    ensures grid(x,n,y,|u:nat,v:nat| inside(b.write,u) && inside(b.close,v))==
        overlap(Span{start:x,width:n},b.write).width*overlap(y,b.close).width,
    decreases n,
{
    let rect=|u:nat,v:nat| inside(b.write,u) && inside(b.close,v);
    if n>0 {
        let k=(n-1) as nat;intersection(x,k,y,b);
        let m=overlap(Span{start:x,width:k},b.write).width;
        let h=overlap(y,b.close).width;
        hits(x,n,b.write);hits(x,k,b.write);
        if inside(b.write,x+k) {
            assert((|z:nat| rect(x+k,z)) =~= (|z:nat| inside(b.close,z)));
            hits(y.start,y.width,b.close);
            assert((m+1)*h==m*h+h) by(nonlinear_arith);
        } else {
            assert((|z:nat| rect(x+k,z)) =~= (|_:nat| false));
            empty_line(y.start,y.width);
        }
    } else {assert(0nat*overlap(y,b.close).width==0) by(nonlinear_arith);}
}
proof fn empty_line(s:nat,n:nat)
    ensures line(s,n,|_:nat| false)==0,
    decreases n,
{if n>0 {empty_line(s,(n-1) as nat);}}

pub proof fn exact(a:Targets,b:Targets,test:Test)
    requires a.write.width==b.write.width && a.close.width==b.close.width,
        a.write.width>0 && a.close.width>0,
    ensures ({
        let sub=Targets{write:overlap(a.write,b.write),close:overlap(a.close,b.close)};
        let gap=area(a) as int-area(sub) as int;
        let accept=|x:nat,y:nat| inside(a.write,x) && inside(a.close,y);
        &&& -gap<=count(a,test) as int-count(b,test) as int<=gap
        &&& count(a,accept) as int-count(b,accept) as int==gap
    }),
{
    let sub=Targets{write:overlap(a.write,b.write),close:overlap(a.close,b.close)};
    if sub.write.width>0 && sub.close.width>0 {
        common(a,sub,test);common(b,sub,test);
    } else {
        assert(area(sub)==0) by(nonlinear_arith) requires sub.write.width==0 || sub.close.width==0;
        grid_bounds(a.write.start,a.write.width,a.close,test);grid_bounds(b.write.start,b.write.width,b.close,test);
    }
    intersection(a.write.start,a.write.width,a.close,a);
    intersection(b.write.start,b.write.width,b.close,a);
    assert(overlap(b.write,a.write)==sub.write && overlap(b.close,a.close)==sub.close);
}
}

verus! {
pub proof fn line_residual(s:nat,n:nat,l:spec_fn(nat)->bool,r:spec_fn(nat)->bool,b:spec_fn(nat)->bool)
    requires forall|x:nat| (#[trigger] l(x))!=r(x) ==> b(x),
    ensures line(s,n,l)<=line(s,n,r)+line(s,n,b),line(s,n,r)<=line(s,n,l)+line(s,n,b),
    decreases n,
{if n>0 {line_residual(s,(n-1) as nat,l,r,b);}}

proof fn residual(x:nat,n:nat,y:Span,l:Test,r:Test,b:Test)
    requires forall|i:nat,k:nat| (#[trigger] l(i,k))!=r(i,k) ==> b(i,k),
    ensures grid(x,n,y,l)<=grid(x,n,y,r)+grid(x,n,y,b),
        grid(x,n,y,r)<=grid(x,n,y,l)+grid(x,n,y,b),
    decreases n,
{
    if n>0 {
        let i=(x+n-1) as nat;
        residual(x,(n-1) as nat,y,l,r,b);
        line_residual(y.start,y.width,|k:nat| l(i,k),|k:nat| r(i,k),|k:nat| b(i,k));
    }
}

pub open spec fn shared(a:Targets,b:Targets)->Targets {
    Targets{write:overlap(a.write,b.write),close:overlap(a.close,b.close)}
}
pub proof fn padded(a:Targets,b:Targets,l:Test,r:Test,bad:Test)
    requires a.write.width==b.write.width && a.close.width==b.close.width,
        forall|x:nat,y:nat| (#[trigger] l(x,y))!=r(x,y) ==> bad(x,y),
    ensures ({
        let s=shared(a,b);let budget=(area(a)-area(s)) as nat+count(s,bad);
        let x=count(a,l);let y=count(b,r);
        &&& x<=y+budget && y<=x+budget && budget<=area(a)
    }),
{
    let s=shared(a,b);
    grid_bounds(s.write.start,s.write.width,s.close,bad);
    assert(area(s)<=area(a)) by(nonlinear_arith)
        requires s.write.width<=a.write.width,s.close.width<=a.close.width;
    if s.write.width>0 && s.close.width>0 {
        common(a,s,l);common(b,s,r);
        residual(s.write.start,s.write.width,s.close,l,r,bad);
    } else {
        assert(area(s)==0) by(nonlinear_arith) requires s.write.width==0 || s.close.width==0;
        grid_bounds(a.write.start,a.write.width,a.close,l);grid_bounds(b.write.start,b.write.width,b.close,r);
    }
}

// One shared ticket adds the same offset to both targets. Write-to-close
// spacing remains observable, even if either individual target looks padded.
pub proof fn one_offset(a:nat,b:nat,c:nat,d:nat,n:nat)
    requires b>=a,d>=c,b-a!=d-c,
    ensures ({
        let sees=|x:nat,y:nat| y as int-x as int==b as int-a as int;
        &&& line(0,n,|k:nat| sees(a+k,b+k))==n
        &&& line(0,n,|k:nat| sees(c+k,d+k))==0
    }),
    decreases n,
{if n>0 {one_offset(a,b,c,d,(n-1) as nat);}}
}

verus! {
pub open spec fn separation(a:nat,b:nat)->nat {
    if a>=b {(a-b) as nat} else {(b-a) as nat}
}
pub open spec fn surviving(width:nat,shift:nat)->nat {
    if shift>=width {0} else {(width-shift) as nat}
}
pub proof fn displacement(a:Targets,b:Targets,dw:nat,dc:nat)
    requires a.write.width==b.write.width,a.close.width==b.close.width,
        separation(a.write.start,b.write.start)<=dw,separation(a.close.start,b.close.start)<=dc,
    ensures area(shared(a,b))>=surviving(a.write.width,dw)*surviving(a.close.width,dc),
        dw==separation(a.write.start,b.write.start) && dc==separation(a.close.start,b.close.start)
            ==> area(shared(a,b))==surviving(a.write.width,dw)*surviving(a.close.width,dc),
{
    let s=shared(a,b);let w=surviving(a.write.width,dw);let c=surviving(a.close.width,dc);
    assert(s.write.width>=w && s.close.width>=c);
    assert(s.write.width*s.close.width>=w*c) by(nonlinear_arith)
        requires s.write.width>=w,s.close.width>=c;
}

// The prototype spans 256 ms in 1 ns steps. The one-millisecond
// displacement bound is an illustrative premise on the *base targets*.
pub proof fn millisecond(a:Targets,b:Targets)
    requires a.write.width==256_000_000 && a.close.width==256_000_000,
        b.write.width==a.write.width && b.close.width==a.close.width,
        separation(a.write.start,b.write.start)<=1_000_000,separation(a.close.start,b.close.start)<=1_000_000,
    ensures 65_536*(area(a)-area(shared(a,b)))<=511*area(a),
{
    displacement(a,b,1_000_000,1_000_000);
    assert(surviving(a.write.width,1_000_000)==255_000_000 && surviving(a.close.width,1_000_000)==255_000_000);
    assert(area(a)==65_536_000_000_000_000) by(nonlinear_arith)
        requires area(a)==a.write.width*a.close.width,a.write.width==256_000_000,a.close.width==256_000_000;
    let w=surviving(a.write.width,1_000_000);let h=surviving(a.close.width,1_000_000);
    assert(w*h==65_025_000_000_000_000) by(nonlinear_arith) requires w==255_000_000,h==255_000_000;
    assert(area(shared(a,b))>=w*h);
}
}
