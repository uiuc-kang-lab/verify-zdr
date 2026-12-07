// Finite integer transport along two adaptively observed setup histories.
pub mod setup_population {
use super::*;

verus! {
pub type Path=Seq<int>;

pub open spec fn sum(n:nat,f:spec_fn(int)->nat)->nat decreases n {
    if n==0 {0} else {sum((n-1) as nat,f)+f(n as int-1)}
}
pub proof fn ext(n:nat,f:spec_fn(int)->nat,g:spec_fn(int)->nat)
    requires forall|i:int|0<=i<n ==> #[trigger]f(i)==g(i),
    ensures sum(n,f)==sum(n,g), decreases n,
{ if n>0 {ext((n-1) as nat,f,g);} }
proof fn plus(n:nat,f:spec_fn(int)->nat,g:spec_fn(int)->nat)
    ensures sum(n,|i:int|f(i)+g(i))==sum(n,f)+sum(n,g),decreases n,
{if n>0{plus((n-1) as nat,f,g);}}
proof fn scale(n:nat,f:spec_fn(int)->nat,c:nat)
    ensures sum(n,|i:int|f(i)*c)==sum(n,f)*c,decreases n,
{if n>0{scale((n-1) as nat,f,c);
    let k=(n-1) as nat;let g=|i:int|f(i)*c;assert(sum(n,g)==sum(k,g)+g(k as int));assert(sum(n,f)==sum(k,f)+f(k as int));
    assert((sum((n-1) as nat,f)+f(n as int-1))*c==sum((n-1) as nat,f)*c+f(n as int-1)*c) by(nonlinear_arith); }else{assert(sum(n,f)*c==0) by(nonlinear_arith) requires sum(n,f)==0;}}
proof fn weighted(n:nat,f:spec_fn(int)->nat,g:spec_fn(int)->nat,c:nat)
    requires forall|i:int|0<=i<n ==> #[trigger]g(i)==f(i)*c,
    ensures sum(n,g)==sum(n,f)*c,decreases n,
{
    if n>0{let k=(n-1) as nat;weighted(k,f,g,c);assert(sum(n,f)==sum(k,f)+f(k as int));
        assert(sum(n,f)*c==sum(k,f)*c+g(k as int)) by(nonlinear_arith) requires
            sum(n,f)==sum(k,f)+f(k as int),g(k as int)==f(k as int)*c;
    }else{assert(sum(n,f)*c==0) by(nonlinear_arith) requires sum(n,f)==0;}
}
proof fn swap(n:nat,m:nat,a:spec_fn(int,int)->nat)
    ensures sum(n,|i:int|sum(m,|j:int|a(i,j)))==sum(m,|j:int|sum(n,|i:int|a(i,j))),decreases n,
{
    if n>0 {let k=(n-1) as nat;swap(k,m,a);
        let f=|j:int|sum(k,|i:int|a(i,j));let g=|j:int|a(k as int,j);
        plus(m,f,g);ext(m,|j:int|sum(n,|i:int|a(i,j)),|j:int|f(j)+g(j));
        let v=|i:int|sum(m,|j:int|a(i,j));assert(sum(n,v)==sum(k,v)+sum(m,g));
    }else{zeros(m);ext(m,|j:int|sum(n,|i:int|a(i,j)),|_:int|0nat);}
}
proof fn monotone(n:nat,f:spec_fn(int)->nat,g:spec_fn(int)->nat)
    requires forall|i:int|0<=i<n ==> #[trigger]f(i)<=g(i),
    ensures sum(n,f)<=sum(n,g),decreases n,
{if n>0{monotone((n-1) as nat,f,g);}}
pub open spec fn value<X>(xs:Law<X>,f:spec_fn(X)->nat)->nat{
    sum(xs.len(),|i:int|xs[i].1*f(xs[i].0))
}
pub open spec fn mass<X>(xs:Law<X>)->nat{sum(xs.len(),|i:int|xs[i].1)}
pub proof fn interpretation<X>(xs:Law<X>,f:spec_fn(X)->nat)
    ensures value(xs,f)==expectation(xs,f),mass(xs)==weight(xs),decreases xs.len(),
{
    if xs.len()>0{let p=xs.drop_last();interpretation(p,f);
        ext(p.len(),|i:int|p[i].1*f(p[i].0),|i:int|xs[i].1*f(xs[i].0));
        ext(p.len(),|i:int|p[i].1,|i:int|xs[i].1);
    }
}
pub open spec fn portion<X>(xs:Law<X>,a:spec_fn(int)->nat)->Law<X>{
    Seq::new(xs.len(),|i:int|(xs[i].0,a(i)))
}
pub open spec fn fiber<X,O>(xs:Law<X>,mark:spec_fn(X)->O,o:O)->nat{
    sum(xs.len(),|i:int|if mark(xs[i].0)==o{xs[i].1}else{0nat})
}
// A child retains the parent's conditional distribution of *every raw row*
// once its own next mark is known, including its future and protected residual.
pub open spec fn conditional<X,O>(xs:Law<X>,mark:spec_fn(X)->O,o:O,a:spec_fn(int)->nat)->bool{
    let d=fiber(xs,mark,o);let m=mass(portion(xs,a));
    forall|i:int|0<=i<xs.len() ==> if mark((#[trigger]xs[i]).0)==o{
        a(i)*d==xs[i].1*m && (a(i)>0 ==> xs[i].1>0)
    }else{a(i)==0}
}
#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(Y)]
#[verifier::reject_recursive_types(O)]
pub struct Plan<X,Y,O>{
    pub left:spec_fn(X,nat)->O,pub right:spec_fn(Y,nat)->O,pub halt:spec_fn(O)->bool,
    pub choices:spec_fn(Path)->Seq<(O,O)>,
    pub left_part:spec_fn(Path,int,int)->nat,pub right_part:spec_fn(Path,int,int)->nat,
    pub terminal:spec_fn(Path,int,int)->nat,pub equal:spec_fn(X,Y)->bool,
}
pub open spec fn conserved<X>(xs:Law<X>,n:nat,a:spec_fn(int,int)->nat)->bool{
    forall|i:int|0<=i<xs.len() ==> sum(n,|j:int|a(j,i))==(#[trigger]xs[i]).1
}
pub open spec fn packet<X>(xs:Law<X>,a:spec_fn(int,int)->nat,j:int)->Law<X>{portion(xs,|i:int|a(j,i))}
impl<X,Y,O> Plan<X,Y,O>{
pub open spec fn lp(self,h:Path)->spec_fn(int,int)->nat{|j:int,i:int|(self.left_part)(h,j,i)}
pub open spec fn rp(self,h:Path)->spec_fn(int,int)->nat{|j:int,i:int|(self.right_part)(h,j,i)}
    pub open spec fn local(self,h:Path,x:Law<X>,y:Law<Y>)->bool{
        let edges=(self.choices)(h);let l=self.lp(h);let r=self.rp(h);
        &&& conserved(x,edges.len(),l) && conserved(y,edges.len(),r)
        &&& forall|j:int|0<=j<edges.len() ==> ({
            let (a,b)=#[trigger]edges[j];
            &&& mass(packet(x,l,j))==mass(packet(y,r,j))
            &&& conditional(x,|v:X|(self.left)(v,h.len()),a,|i:int|l(j,i))
            &&& conditional(y,|v:Y|(self.right)(v,h.len()),b,|i:int|r(j,i))
        })
    }
pub open spec fn leaves(self,h:Path,x:Law<X>,y:Law<Y>)->bool{
        let mat=|i:int,j:int|(self.terminal)(h,i,j);
        &&& forall|i:int|0<=i<x.len() ==> sum(y.len(),|j:int|mat(i,j))==(#[trigger]x[i]).1
        &&& forall|j:int|0<=j<y.len() ==> sum(x.len(),|i:int|mat(i,j))==(#[trigger]y[j]).1
    }
    pub open spec fn valid(self,h:Path,n:nat,x:Law<X>,y:Law<Y>)->bool decreases n{
        &&& mass(x)==mass(y)
        &&& mass(x)>0 ==> if n==0{self.leaves(h,x,y)}else{
            let edges=(self.choices)(h);let l=self.lp(h);let r=self.rp(h);
            &&& self.local(h,x,y)
            &&& forall|j:int|0<=j<edges.len() && (#[trigger]edges[j]).0==edges[j].1 ==>
                self.valid(h.push(j),if (self.halt)(edges[j].0){0}else{(n-1) as nat},packet(x,l,j),packet(y,r,j))
        }
    }
    // public_loss selects first unequal observed marks. The complementary
    // charge is disagreement of the protected endpoint on surviving leaves.
    pub open spec fn leaf(self,h:Path,x:Law<X>,y:Law<Y>,public_loss:bool)->nat{
        if mass(x)==0 || public_loss{0}else{sum(x.len(),|i:int|sum(y.len(),|j:int|
            if (self.equal)(x[i].0,y[j].0){0nat}else{(self.terminal)(h,i,j)}))}
    }
    pub open spec fn follow(self,prev:spec_fn(Path,Law<X>,Law<Y>,bool)->nat,h:Path,x:Law<X>,y:Law<Y>,public_loss:bool,j:int)->nat{
        let (a,b)=(self.choices)(h)[j];let left=packet(x,self.lp(h),j);let right=packet(y,self.rp(h),j);
        if a!=b {if public_loss{mass(left)}else{0nat}}else if (self.halt)(a){self.leaf(h.push(j),left,right,public_loss)}
        else{prev(h.push(j),left,right,public_loss)}
    }
    pub open spec fn metric(self,n:nat)->spec_fn(Path,Law<X>,Law<Y>,bool)->nat decreases n{
        if n==0{|h:Path,x:Law<X>,y:Law<Y>,k:bool|self.leaf(h,x,y,k)}else{
            let prev=self.metric((n-1) as nat);
            |h:Path,x:Law<X>,y:Law<Y>,k:bool|if mass(x)==0{0}else{
                sum((self.choices)(h).len(),|j:int|self.follow(prev,h,x,y,k,j))}
        }
    }
    pub open spec fn loss(self,h:Path,n:nat,x:Law<X>,y:Law<Y>,k:bool)->nat{(self.metric(n))(h,x,y,k)}
    pub open spec fn edge(self,h:Path,n:nat,x:Law<X>,y:Law<Y>,k:bool,j:int)->nat{
        self.follow(self.metric((n-1) as nat),h,x,y,k,j)
    }
    proof fn expand(self,h:Path,n:nat,x:Law<X>,y:Law<Y>,k:bool)
        requires n>0,mass(x)>0,
        ensures self.loss(h,n,x,y,k)==sum((self.choices)(h).len(),|j:int|self.edge(h,n,x,y,k,j)),
    {
        let prev=self.metric((n-1) as nat);
        let before=|j:int|self.follow(prev,h,x,y,k,j);let after=|j:int|self.edge(h,n,x,y,k,j);
        assert(self.loss(h,n,x,y,k)==sum((self.choices)(h).len(),before));
        ext((self.choices)(h).len(),before,after);
    }
}
proof fn allocation<X>(x:Law<X>,n:nat,a:spec_fn(int,int)->nat,f:spec_fn(X)->nat)
    requires conserved(x,n,a),ensures sum(n,|j:int|value(packet(x,a,j),f))==value(x,f),
{
    let cell=|j:int,i:int|a(j,i)*f(x[i].0);
    swap(n,x.len(),cell);
    assert forall|j:int|0<=j<n implies #[trigger]value(packet(x,a,j),f)==sum(x.len(),|i:int|cell(j,i)) by{
        ext(x.len(),|i:int|packet(x,a,j)[i].1*f(packet(x,a,j)[i].0),|i:int|cell(j,i));
    }
    ext(n,|j:int|value(packet(x,a,j),f),|j:int|sum(x.len(),|i:int|cell(j,i)));
    assert forall|i:int|0<=i<x.len() implies sum(n,|j:int|cell(j,i))==(#[trigger]x[i]).1*f(x[i].0) by{
        let mult=|j:int|a(j,i)*f(x[i].0);
        assert((|j:int|cell(j,i)) =~= mult);
        assert(sum(n,|j:int|a(j,i))==x[i].1);
        weighted(n,|j:int|a(j,i),|j:int|cell(j,i),f(x[i].0));
    }
    ext(x.len(),|i:int|sum(n,|j:int|cell(j,i)),|i:int|x[i].1*f(x[i].0));
}
pub proof fn mass_value<X>(x:Law<X>,f:spec_fn(X)->nat,q:nat)
    requires forall|v:X|#[trigger]f(v)<=q, ensures value(x,f)<=mass(x)*q,
{
    let g=|i:int|x[i].1*q; let p=|i:int|x[i].1*f(x[i].0);
    assert forall|i:int|0<=i<x.len() implies #[trigger]p(i)<=g(i) by{
        assert(f(x[i].0)<=q);
        assert(x[i].1*f(x[i].0)<=x[i].1*q) by(nonlinear_arith) requires f(x[i].0)<=q;
    }
    monotone(x.len(),p,g);weighted(x.len(),|i:int|x[i].1,g,q);
    assert((|i:int|x[i].1*q) =~= g);
    assert(value(x,f)==sum(x.len(),p));assert(mass(x)*q==sum(x.len(),g));
}
proof fn aggregate(n:nat,a:spec_fn(int)->nat,b:spec_fn(int)->nat,d:spec_fn(int)->nat,e:spec_fn(int)->nat,q:nat)
    requires forall|i:int|0<=i<n ==> #[trigger]a(i)<=b(i)+(d(i)+e(i))*q,
    ensures sum(n,a)<=sum(n,b)+(sum(n,d)+sum(n,e))*q,decreases n,
{
    if n>0{let k=(n-1) as nat;aggregate(k,a,b,d,e,q);
        assert((sum(k,d)+sum(k,e)+d(k as int)+e(k as int))*q==
            (sum(k,d)+sum(k,e))*q+(d(k as int)+e(k as int))*q) by(nonlinear_arith);
    }
}
proof fn zeros(n:nat) ensures sum(n,|_:int|0nat)==0,decreases n,
{if n>0{zeros((n-1) as nat);}}
pub open spec fn rect(n:nat,m:nat,c:spec_fn(int,int)->nat)->nat{sum(n,|i:int|sum(m,|j:int|c(i,j)))}
proof fn row_pay<X>(x:Law<X>,m:nat,mat:spec_fn(int,int)->nat,f:spec_fn(X)->nat,c:spec_fn(int,int)->nat)
    requires forall|i:int|0<=i<x.len() ==> sum(m,|j:int|mat(i,j))==(#[trigger]x[i]).1,
        forall|i:int,j:int|0<=i<x.len() && 0<=j<m ==> #[trigger]c(i,j)==mat(i,j)*f(x[i].0),
    ensures rect(x.len(),m,c)==value(x,f),
{
    let v=|i:int|sum(m,|j:int|c(i,j));
    assert forall|i:int|0<=i<x.len() implies #[trigger]v(i)==x[i].1*f(x[i].0) by{
        let w=|j:int|mat(i,j);assert(sum(m,w)==x[i].1);
        weighted(m,w,|j:int|c(i,j),f(x[i].0));
    }
    ext(x.len(),v,|i:int|x[i].1*f(x[i].0));
}
proof fn terminal<X,Y,O>(p:Plan<X,Y,O>,h:Path,x:Law<X>,y:Law<Y>,f:spec_fn(X)->nat,g:spec_fn(Y)->nat,q:nat)
    requires p.leaves(h,x,y),mass(x)>0,
        forall|v:X|#[trigger]f(v)<=q, forall|v:X,w:Y|#[trigger](p.equal)(v,w) ==> f(v)==g(w),
    ensures value(x,f)<=value(y,g)+p.loss(h,0,x,y,false)*q,
{
    let a=|i:int,j:int|(p.terminal)(h,i,j)*f(x[i].0);
    let b=|i:int,j:int|(p.terminal)(h,i,j)*g(y[j].0);
    let d=|i:int,j:int|if (p.equal)(x[i].0,y[j].0){0nat}else{(p.terminal)(h,i,j)};
    let rows=|i:int|sum(y.len(),|j:int|a(i,j));let cols=|i:int|sum(y.len(),|j:int|b(i,j));
    let charge=|i:int|sum(y.len(),|j:int|d(i,j));
    row_pay(x,y.len(),|i:int,j:int|(p.terminal)(h,i,j),f,a);
    let lmat=|i:int,j:int|(p.terminal)(h,i,j);let rmat=|j:int,i:int|(p.terminal)(h,i,j);
    assert forall|j:int|0<=j<y.len() implies sum(x.len(),|i:int|rmat(j,i))==(#[trigger]y[j]).1 by{
        assert((|i:int|rmat(j,i)) =~= (|i:int|lmat(i,j)));assert(sum(x.len(),|i:int|lmat(i,j))==y[j].1);
    }
    let bt=|j:int,i:int|b(i,j);
    row_pay(y,x.len(),rmat,g,bt);
    swap(x.len(),y.len(),b);
    assert forall|i:int|0<=i<x.len() implies #[trigger]rows(i)<=cols(i)+(charge(i)+0nat)*q by {
        let left=|j:int|a(i,j);let right=|j:int|b(i,j);let fee=|j:int|d(i,j);
        assert forall|j:int|0<=j<y.len() implies #[trigger]left(j)<=right(j)+(fee(j)+0nat)*q by{
            let v=x[i].0;let z=y[j].0;let t=(p.terminal)(h,i,j);
            if (p.equal)(v,z){assert(f(v)==g(z));}else{assert(f(v)<=q);assert(t*f(v)<=t*q) by(nonlinear_arith) requires f(v)<=q;}
        }
        aggregate(y.len(),left,right,fee,|_:int|0nat,q);zeros(y.len());
    }
    aggregate(x.len(),rows,cols,charge,|_:int|0nat,q);zeros(x.len());
    assert(value(x,f)==sum(x.len(),rows));assert(value(y,g)==sum(x.len(),cols)) by{
        let trans=|j:int|sum(x.len(),|i:int|b(i,j));let btrows=|j:int|sum(x.len(),|i:int|bt(j,i));
        assert forall|j:int|0<=j<y.len() implies #[trigger]trans(j)==btrows(j) by{ext(x.len(),|i:int|b(i,j),|i:int|bt(j,i));}
        ext(y.len(),trans,btrows);
    }
    assert(p.loss(h,0,x,y,false)==sum(x.len(),charge)) by{
        let z=|i:int|sum(y.len(),|j:int|if (p.equal)(x[i].0,y[j].0){0nat}else{(p.terminal)(h,i,j)});
        assert forall|i:int|0<=i<x.len() implies #[trigger]z(i)==charge(i) by{
            ext(y.len(),|j:int|d(i,j),|j:int|if (p.equal)(x[i].0,y[j].0){0nat}else{(p.terminal)(h,i,j)});
        }ext(x.len(),z,charge);
    }
}
pub proof fn transport<X,Y,O>(p:Plan<X,Y,O>,h:Path,n:nat,x:Law<X>,y:Law<Y>,
    f:spec_fn(X)->nat,g:spec_fn(Y)->nat,q:nat)
    requires p.valid(h,n,x,y),forall|v:X|#[trigger]f(v)<=q,
        forall|v:X,w:Y|#[trigger](p.equal)(v,w) ==> f(v)==g(w),
    ensures value(x,f)<=value(y,g)+(p.loss(h,n,x,y,true)+p.loss(h,n,x,y,false))*q,
    decreases n,
{
    if mass(x)==0{mass_value(x,f,q);}else if n==0{terminal(p,h,x,y,f,g,q);}else{
        let edges=(p.choices)(h);let l=p.lp(h);let r=p.rp(h);
        let a=|j:int|value(packet(x,l,j),f);let b=|j:int|value(packet(y,r,j),g);
        let fee=|k:bool,j:int|p.edge(h,n,x,y,k,j);
        assert forall|j:int|0<=j<edges.len() implies #[trigger]a(j)<=b(j)+(fee(true,j)+fee(false,j))*q by{
            let (u,v)=edges[j];let left=packet(x,l,j);let right=packet(y,r,j);
            if u!=v {mass_value(left,f,q);}else{
                transport(p,h.push(j),if (p.halt)(u){0}else{(n-1) as nat},left,right,f,g,q);
            }
        }
        aggregate(edges.len(),a,b,|j:int|fee(true,j),|j:int|fee(false,j),q);
        allocation(x,edges.len(),l,f);allocation(y,edges.len(),r,g);
        p.expand(h,n,x,y,true);p.expand(h,n,x,y,false);
        assert(p.loss(h,n,x,y,true)==sum(edges.len(),|j:int|fee(true,j))) by{ext(edges.len(),|j:int|p.edge(h,n,x,y,true,j),|j:int|fee(true,j));}
        assert(p.loss(h,n,x,y,false)==sum(edges.len(),|j:int|fee(false,j))) by{ext(edges.len(),|j:int|p.edge(h,n,x,y,false,j),|j:int|fee(false,j));}
    }
}
proof fn complement<X>(x:Law<X>,f:spec_fn(X)->nat,q:nat)
    requires forall|v:X|#[trigger]f(v)<=q,
    ensures value(x,f)+value(x,|v:X|(q-f(v)) as nat)==mass(x)*q,
{
    let a=|i:int|x[i].1*f(x[i].0);let b=|i:int|x[i].1*((q-f(x[i].0)) as nat);
    let g=|i:int|x[i].1*q;
    assert forall|i:int|0<=i<x.len() implies #[trigger]a(i)+b(i)==g(i) by{
        assert(f(x[i].0)<=q);assert(x[i].1*f(x[i].0)+x[i].1*((q-f(x[i].0)) as nat)==x[i].1*q)
            by(nonlinear_arith) requires f(x[i].0)<=q;
    }
    plus(x.len(),a,b);ext(x.len(),|i:int|a(i)+b(i),g);weighted(x.len(),|i:int|x[i].1,g,q);
    let fc=|v:X|(q-f(v)) as nat;ext(x.len(),|i:int|x[i].1*fc(x[i].0),b);
}
pub proof fn bracket<X,Y,O>(p:Plan<X,Y,O>,n:nat,x:Law<X>,y:Law<Y>,f:spec_fn(X)->nat,g:spec_fn(Y)->nat,q:nat)
    requires p.valid(Seq::empty(),n,x,y),forall|v:X|#[trigger]f(v)<=q,forall|w:Y|#[trigger]g(w)<=q,
        forall|v:X,w:Y|#[trigger](p.equal)(v,w) ==> f(v)==g(w),
    ensures ({
        let h=Seq::empty();let t=(p.loss(h,n,x,y,true)+p.loss(h,n,x,y,false))*q;
        &&& expectation(x,f)<=expectation(y,g)+t && expectation(y,g)<=expectation(x,f)+t && weight(x)==weight(y)
    }),
{
    let h=Seq::empty();transport(p,h,n,x,y,f,g,q);
    let fc=|v:X|(q-f(v)) as nat;let gc=|v:Y|(q-g(v)) as nat;
    transport(p,h,n,x,y,fc,gc,q);complement(x,f,q);complement(y,g,q);
    interpretation(x,f);interpretation(y,g);
}

pub proof fn next_column<X,Y,O>(p:Plan<X,Y,O>,h:Path,x:Law<X>,y:Law<Y>,o:O)
    requires p.local(h,x,y),ensures ({
        let edges=(p.choices)(h);let part=p.lp(h);
        &&& sum(edges.len(),|j:int|if edges[j].0==o{mass(packet(x,part,j))}else{0nat})
            ==fiber(x,|v:X|(p.left)(v,h.len()),o)
        &&& forall|j:int,i:int|0<=j<edges.len() && 0<=i<x.len() && (#[trigger]edges[j]).0==o
            && (p.left)((#[trigger]x[i]).0,h.len())==o ==>
            (part(j,i))*fiber(x,|v:X|(p.left)(v,h.len()),o)==x[i].1*mass(packet(x,part,j))
    }),
{
    let edges=(p.choices)(h);let part=p.lp(h);
    let f=|v:X|if (p.left)(v,h.len())==o{1nat}else{0nat};
    allocation(x,edges.len(),part,f);
    ext(x.len(),|i:int|x[i].1*f(x[i].0),|i:int|if (p.left)(x[i].0,h.len())==o{x[i].1}else{0nat});
    let a=|j:int|value(packet(x,part,j),f);
    let b=|j:int|if edges[j].0==o{mass(packet(x,part,j))}else{0nat};
    assert forall|j:int|0<=j<edges.len() implies #[trigger]a(j)==b(j) by{
        let sub=packet(x,part,j);let u=edges[j].0;
        assert(conditional(x,|v:X|(p.left)(v,h.len()),u,|i:int|part(j,i)));
        let raw=|i:int|sub[i].1*f(sub[i].0);
        assert forall|i:int|0<=i<x.len() implies #[trigger]raw(i)==(if u==o{sub[i].1}else{0nat}) by{
            if (p.left)(x[i].0,h.len())!=u{assert(part(j,i)==0);}else{assert(sub[i].0==x[i].0);}
        }
        if u==o{ext(x.len(),raw,|i:int|sub[i].1);}else{ext(x.len(),raw,|i:int|0nat);zeros(x.len());}
    }
    ext(edges.len(),a,b);
    let mark=|v:X|(p.left)(v,h.len());
    let goal=|i:int|if mark(x[i].0)==o{x[i].1}else{0nat};
    ext(x.len(),|i:int|x[i].1*f(x[i].0),goal);
    assert(value(x,f)==fiber(x,mark,o));assert(value(x,f)==sum(edges.len(),b));
    assert forall|j:int,i:int|0<=j<edges.len() && 0<=i<x.len() && (#[trigger]edges[j]).0==o && (p.left)((#[trigger]x[i]).0,h.len())==o
        implies part(j,i)*fiber(x,|v:X|(p.left)(v,h.len()),o)==x[i].1*mass(packet(x,part,j)) by{
        assert(conditional(x,|v:X|(p.left)(v,h.len()),o,|s:int|part(j,s)));assert((|s:int|part(j,s))(i)==part(j,i));
    }
}
proof fn one(n:nat,f:spec_fn(int)->nat,i:int) requires 0<=i<n,ensures f(i)<=sum(n,f),decreases n,
{if i+1<n{one((n-1) as nat,f,i);}}
pub proof fn exact<X,Y,O>(p:Plan<X,Y,O>,n:nat,x:Law<X>,y:Law<Y>,f:spec_fn(X)->nat,g:spec_fn(Y)->nat)
    requires p.valid(Seq::empty(),n,x,y),p.loss(Seq::empty(),n,x,y,true)+p.loss(Seq::empty(),n,x,y,false)==0,
        forall|v:X,w:Y|#[trigger](p.equal)(v,w) ==> f(v)==g(w),
    ensures expectation(x,f)==expectation(y,g),
{
    let a=|i:int|f(x[i].0);let b=|i:int|g(y[i].0);let q=sum(x.len(),a)+sum(y.len(),b);
    let fl=|v:X|if f(v)<=q{f(v)}else{q};let gl=|v:Y|if g(v)<=q{g(v)}else{q};
    bracket(p,n,x,y,fl,gl,q);
    assert forall|i:int|0<=i<x.len() implies #[trigger]a(i)<=q by{one(x.len(),a,i);}
    assert forall|i:int|0<=i<y.len() implies #[trigger]b(i)<=q by{one(y.len(),b,i);}
    assert forall|i:int|0<=i<x.len() implies (#[trigger]x[i]).1*f(x[i].0)==x[i].1*fl(x[i].0) by{one(x.len(),a,i);}
    assert forall|i:int|0<=i<y.len() implies (#[trigger]y[i]).1*g(y[i].0)==y[i].1*gl(y[i].0) by{one(y.len(),b,i);}
    ext(x.len(),|i:int|x[i].1*f(x[i].0),|i:int|x[i].1*fl(x[i].0));
    ext(y.len(),|i:int|y[i].1*g(y[i].0),|i:int|y[i].1*gl(y[i].0));
    interpretation(x,f);interpretation(x,fl);interpretation(y,g);interpretation(y,gl);
}

pub proof fn rescale<X>(rows:Law<X>,m:nat,f:spec_fn(X)->nat)
    ensures expectation(trial_sampling::copies(rows,m),f)==m*expectation(rows,f),
{
    let ys=trial_sampling::copies(rows,m);
    let a=|i:int|rows[i].1*f(rows[i].0);let b=|i:int|ys[i].1*f(ys[i].0);
    assert forall|i:int|0<=i<rows.len() implies #[trigger]b(i)==a(i)*m by{
        assert((m*rows[i].1)*f(rows[i].0)==(rows[i].1*f(rows[i].0))*m) by(nonlinear_arith);
    }
    ext(rows.len(),b,|i:int|a(i)*m);scale(rows.len(),a,m);
    interpretation(rows,f);interpretation(ys,f);
    assert(value(rows,f)*m==m*value(rows,f)) by(nonlinear_arith);
}
pub proof fn accounted<X,Y,O>(p:Plan<X,Y,O>,h:Path,n:nat,x:Law<X>,y:Law<Y>)
    requires p.valid(h,n,x,y),
    ensures p.loss(h,n,x,y,true)+p.loss(h,n,x,y,false)<=mass(x),decreases n,
{
    if mass(x)>0{
        if n==0{
            let a=|i:int|sum(y.len(),|j:int|if (p.equal)(x[i].0,y[j].0){0nat}else{(p.terminal)(h,i,j)});
            assert forall|i:int|0<=i<x.len() implies #[trigger]a(i)<=x[i].1 by{
                let mat=|u:int,j:int|(p.terminal)(h,u,j);assert(sum(y.len(),|j:int|mat(i,j))==x[i].1);
                assert((|j:int|mat(i,j)) =~= (|j:int|(p.terminal)(h,i,j)));
                monotone(y.len(),|j:int|if (p.equal)(x[i].0,y[j].0){0nat}else{(p.terminal)(h,i,j)},|j:int|(p.terminal)(h,i,j));
            }
            monotone(x.len(),a,|i:int|x[i].1);
            assert(p.loss(h,n,x,y,true)==0);
            assert(p.loss(h,n,x,y,false)==sum(x.len(),a));
            assert(sum(x.len(),a)<=mass(x));
        }else{
            let es=(p.choices)(h);let l=p.lp(h);let r=p.rp(h);
            let fee=|k:bool,j:int|p.edge(h,n,x,y,k,j);
            let m=|j:int|mass(packet(x,l,j));let pay=|j:int|fee(true,j)+fee(false,j);
            assert forall|j:int|0<=j<es.len() implies #[trigger]pay(j)<=m(j) by{
                if es[j].0==es[j].1{accounted(p,h.push(j),if (p.halt)(es[j].0){0}else{(n-1) as nat},packet(x,l,j),packet(y,r,j));}
            }
            plus(es.len(),|j:int|fee(true,j),|j:int|fee(false,j));monotone(es.len(),pay,m);
            let u=|_:X|1nat;allocation(x,es.len(),l,u);
            assert forall|j:int|0<=j<es.len() implies #[trigger]m(j)==value(packet(x,l,j),u) by{
                let z=packet(x,l,j);ext(z.len(),|i:int|z[i].1,|i:int|z[i].1*u(z[i].0));
            }
            ext(es.len(),m,|j:int|value(packet(x,l,j),u));assert(value(x,u)==mass(x)) by{weighted(x.len(),|i:int|x[i].1,|i:int|x[i].1*u(x[i].0),1);}
            p.expand(h,n,x,y,true);p.expand(h,n,x,y,false);
            assert(p.loss(h,n,x,y,true)==sum(es.len(),|j:int|fee(true,j))) by{ext(es.len(),|j:int|p.edge(h,n,x,y,true,j),|j:int|fee(true,j));}
            assert(p.loss(h,n,x,y,false)==sum(es.len(),|j:int|fee(false,j))) by{ext(es.len(),|j:int|p.edge(h,n,x,y,false,j),|j:int|fee(false,j));}
            let left=|j:int|fee(true,j);let right=|j:int|fee(false,j);
            ext(es.len(),pay,|j:int|left(j)+right(j));
            assert(sum(es.len(),pay)==sum(es.len(),left)+sum(es.len(),right));
            assert(sum(es.len(),m)==mass(x));assert(p.loss(h,n,x,y,true)+p.loss(h,n,x,y,false)<=mass(x));
        }
    }else{
        if n==0{assert(p.loss(h,n,x,y,true)==0 && p.loss(h,n,x,y,false)==0);}
        else{let prev=p.metric((n-1) as nat);assert(p.loss(h,n,x,y,true)==0 && p.loss(h,n,x,y,false)==0);}
    }
}
}
}
