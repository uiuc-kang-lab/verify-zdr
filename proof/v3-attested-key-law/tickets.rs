//! An explicit common ticket population for the real and simulated handshake experiments.
use super::*;
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
verus! {
pub type Address=(nat,nat,nat,nat,nat); // caller, DH pair, first seal, final CK, final seal
pub open spec fn prefix(p:Population)->nat {p.contexts*p.samples*p.samples}
pub open spec fn size(p:Population)->nat {let w=s::width();((p.contexts*(p.samples*p.samples)*w)*w)*w}
pub open spec fn unpack(p:Population,r:nat)->Address {
    let w=s::width();let n=p.samples*p.samples;let h=r/w/w/w;
    (h/n,h%n,r/w/w%w,r/w%w,r%w)
}
pub open spec fn weight(p:Population,r:nat)->nat {(p.weight)(unpack(p,r).0)}
pub open spec fn run<P:noise::Primitives,S>(p:Population,l:Plans<S>,r:nat,real:bool)->Outcome<S>{
    let (i,u,a,k,b)=unpack(p,r);let n=p.setup(u).public().names;let x=l(i);
    if real {
        let first=first::honest(p,u);let z=o::flight::<P>(p.group,x.caller,n,first.1);
        output::<P,S>(p.group,x,n,first.1,mix::derive(mix::mac::<P>(),first.0,z.input))
    } else {hidden::<P,S>(p.group,x,n,s::word(a),s::word(b),s::word(k))}
}
pub open spec fn sum(p:Population,v:spec_fn(nat)->nat)->nat {f::sum(size(p),|r:nat|weight(p,r)*v(r))}
pub open spec fn rate<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>,real:bool)->nat {
    sum(p,|r:nat|t::vote(v(run::<P,S>(p,l,r,real))))
}
proof fn bins(n:nat,m:nat,v:spec_fn(nat,nat)->nat)
    requires m>0,
    ensures f::sum(n*m,|r:nat|v(r/m,r%m))==f::sum(n,|i:nat|f::sum(m,|j:nat|v(i,j))),
{
    let packed=|r:nat|v(r/m,r%m);s::grid(n,m,packed);
    let a=|i:nat|f::sum(m,|j:nat|packed(i*m+j));let b=|i:nat|f::sum(m,|j:nat|v(i,j));
    assert forall|i:nat|i<n implies #[trigger] a(i)==b(i) by {
        let x=|j:nat|packed(i*m+j);let y=|j:nat|v(i,j);
        assert forall|j:nat|j<m implies #[trigger] x(j)==y(j) by {
            lemma_fundamental_div_mod_converse((i*m+j) as int,m as int,i as int,j as int);
        }
        s::ext(m,x,y);
    }
    s::ext(n,a,b);
}
pub open spec fn integrate(p:Population,v:spec_fn(Address)->nat)->nat {
    let w=s::width();let n=p.samples*p.samples;
    f::sum(p.contexts,|i:nat|f::sum(n,|u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|v((i,u,a,k,b)))))))
}
pub proof fn expand(p:Population,v:spec_fn(Address)->nat)
    requires p.samples>0,
    ensures f::sum(size(p),|r:nat|v(unpack(p,r)))==integrate(p,v),
{
    hide(f::sum);hide(s::width);
    s::word_mass();let w=s::width();let n=p.samples*p.samples;let b=p.contexts*n;
    assert(n>0) by(nonlinear_arith) requires p.samples>0,n==p.samples*p.samples;
    let last=|i:nat,s:nat|v((i/w/w/n,i/w/w%n,i/w%w,i%w,s));bins(b*w*w,w,last);
    assert((|r:nat|v(unpack(p,r))) =~= (|r:nat|last(r/w,r%w)));
    let tail=|j:nat,k:nat|f::sum(w,|s:nat|v((j/w/n,j/w%n,j%w,k,s)));
    bins(b*w,w,tail);
    let x=|i:nat|f::sum(w,|s:nat|last(i,s));let y=|i:nat|tail(i/w,i%w);
    assert forall|i:nat| #[trigger] x(i)==y(i) by {
        assert((|s:nat|last(i,s)) =~= (|s:nat|v((i/w/w/n,i/w/w%n,i/w%w,i%w,s))));
    }
    assert(x =~= y);
    let head=|u:nat,a:nat|f::sum(w,|k:nat|f::sum(w,|s:nat|v((u/n,u%n,a,k,s))));
    bins(b,w,head);
    let aa=|j:nat|f::sum(w,|k:nat|tail(j,k));let bb=|j:nat|head(j/w,j%w);
    assert forall|j:nat| #[trigger] aa(j)==bb(j) by {
        assert((|k:nat|tail(j,k)) =~= (|k:nat|f::sum(w,|s:nat|v((j/w/n,j/w%n,j%w,k,s)))));
    }
    assert(aa =~= bb);
    let row=|i:nat,u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|v((i,u,a,k,b)))));
    bins(p.contexts,n,row);
    let cc=|u:nat|f::sum(w,|a:nat|head(u,a));let dd=|u:nat|row(u/n,u%n);
    assert forall|u:nat| #[trigger] cc(u)==dd(u) by {
        assert((|a:nat|head(u,a)) =~= (|a:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|v((u/n,u%n,a,k,b))))));
    }
    assert(cc =~= dd);
    assert(f::sum(size(p),|r:nat|v(unpack(p,r)))==f::sum(b*w*w,x));
    assert(f::sum(b*w*w,y)==f::sum(b*w,aa));
    assert(f::sum(b*w,bb)==f::sum(b,cc));
    assert(f::sum(b,dd)==f::sum(p.contexts,|i:nat|f::sum(n,|u:nat|row(i,u))));
    let rr=|i:nat|f::sum(n,|u:nat|row(i,u));
    let SS=|i:nat|f::sum(n,|u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|v((i,u,a,k,b))))));
    assert forall|i:nat| #[trigger] rr(i)==SS(i) by {
        assert((|u:nat|row(i,u)) =~= (|u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|v((i,u,a,k,b)))))));
    }
    assert(rr =~= SS);
}
pub open spec fn actual<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>,i:nat,u:nat)->nat {
    let n=p.setup(u).public().names;let first=first::honest(p,u);
    t::vote(start_vote::<P,S>(p.group,l,v)(i,n,first))
}
pub open spec fn point<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>,real:bool)->spec_fn(Address)->nat {
    |z:Address|{let (i,u,a,k,b)=z;let n=p.setup(u).public().names;
        (p.weight)(i)*if real {actual::<P,S>(p,l,v,i,u)}
        else {t::vote(v(hidden::<P,S>(p.group,l(i),n,s::word(a),s::word(b),s::word(k))))}}
}
pub proof fn actual_sum<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)
    ensures fold(p,|i:nat,u:nat|actual::<P,S>(p,l,v,i,u))==count::<P,S>(p,l,v,true),
{
    hide(f::sum);hide(start_vote);
    let test=start_vote::<P,S>(p.group,l,v);let q=first::experiment(p,test);
    let src=|i:nat|product::by_key(q,test,i,true);
    let f=|i:nat,u:nat|actual::<P,S>(p,l,v,i,u);
    let dst=|i:nat|(p.weight)(i)*f::sum(p.samples*p.samples,|u:nat|f(i,u));
    assert forall|i:nat|i<p.contexts implies #[trigger] src(i)==dst(i) by {
        let a=|u:nat|product::draw(q,test,i,u,true);let b=|u:nat|f(i,u);
        assert forall|u:nat|u<p.samples*p.samples implies #[trigger] a(u)==(p.weight)(i)*b(u) by {
            assert(q.setup(u).keys==p.setup(u).keys && q.setup(u).public().names==p.setup(u).public().names);
            assert(first::honest(q,u)==first::honest(p,u));
            let bit=test(i,p.setup(u).public().names,first::honest(p,u));let h=(p.weight)(i);
            assert(b(u)==t::vote(bit));
            assert(a(u)==if bit{h}else{0nat});
            if bit {assert(h*1nat==h) by(nonlinear_arith);}else{assert(h*0nat==0) by(nonlinear_arith);}
        }
        s::ext(p.samples*p.samples,a,|u:nat|(p.weight)(i)*b(u));s::scale(p.samples*p.samples,(p.weight)(i),b);
    }
    s::ext(p.contexts,src,dst);
}
proof fn cube(n:nat,v:nat)
    ensures f::sum(n,|_:nat|f::sum(n,|_:nat|f::sum(n,|_:nat|v)))==n*n*n*v,
{
    s::constant(n,v);s::constant(n,n*v);s::constant(n,n*(n*v));
    assert((|_:nat|f::sum(n,|_:nat|v)) =~= (|_:nat|n*v));
    assert((|_:nat|f::sum(n,|_:nat|f::sum(n,|_:nat|v))) =~= (|_:nat|n*(n*v)));
    assert(n*(n*(n*v))==n*n*n*v) by(nonlinear_arith);
}
pub proof fn normalize<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>,real:bool)
    requires p.samples>0,
    ensures rate::<P,S>(p,l,v,real)==if real{s::width()*s::width()*s::width()*count::<P,S>(p,l,v,true)}else{simulated::<P,S>(p,l,v)},
{
    hide(f::sum);hide(s::width);hide(output);
    let w=s::width();let z=point::<P,S>(p,l,v,real);
    expand(p,z);
    assert((|r:nat|z(unpack(p,r))) =~= (|r:nat|weight(p,r)*t::vote(v(run::<P,S>(p,l,r,real)))));
    let inside=|i:nat,u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|z((i,u,a,k,b)))));
    let raw=|i:nat,u:nat|if real{w*w*w*actual::<P,S>(p,l,v,i,u)}else{later::<P,S>(p,l,v,i,u)};
    assert forall|i:nat,u:nat| #[trigger] inside(i,u)==(p.weight)(i)*raw(i,u) by {
        let wgt=(p.weight)(i);let x=l(i);let n=p.setup(u).public().names;
        let d=|a:nat,k:nat,b:nat|t::vote(v(hidden::<P,S>(p.group,x,n,s::word(a),s::word(b),s::word(k))));
        if real {
            let q=actual::<P,S>(p,l,v,i,u);
            cube(w,wgt*q);
            let ra=|a:nat|f::sum(w,|k:nat|f::sum(w,|j:nat|z((i,u,a,k,j))));
            let rb=|_:nat|f::sum(w,|_:nat|f::sum(w,|_:nat|wgt*q));
            assert forall|a:nat|a<w implies #[trigger] ra(a)==rb(a) by {
                let ca=|k:nat|f::sum(w,|j:nat|z((i,u,a,k,j)));let cb=|_:nat|f::sum(w,|_:nat|wgt*q);
                assert forall|k:nat|k<w implies #[trigger] ca(k)==cb(k) by {
                    assert((|j:nat|z((i,u,a,k,j))) =~= (|_:nat|wgt*q));
                }
                s::ext(w,ca,cb);
            }
            s::ext(w,ra,rb);
            assert(w*w*w*(wgt*q)==wgt*(w*w*w*q)) by(nonlinear_arith);
        } else {
            let a=|i0:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|z((i,u,i0,k,b))));
            let b=|i0:nat|ideal::<P,S>(p.group,x,n,i0,v);
            assert forall|i0:nat|i0<w implies #[trigger] a(i0)==wgt*b(i0) by {
                let ev=end_vote::<P,S>(p.group,x,n,s::word(i0),v);
                let fixed=|k:nat|f::sum(w,|j:nat|z((i,u,i0,k,j)));
                let free=|k:nat|f::sum(w,|j:nat|s::detect(ev,(s::word(k),s::word(j))));
                assert forall|k:nat|k<w implies #[trigger] fixed(k)==wgt*free(k) by {
                    let y=|j:nat|s::detect(ev,(s::word(k),s::word(j)));
                    assert((|j:nat|z((i,u,i0,k,j))) =~= (|j:nat|wgt*y(j)));
                    s::scale(w,wgt,y);
                }
                s::ext(w,fixed,|k:nat|wgt*free(k));s::scale(w,wgt,free);
            }
            s::ext(w,a,|j:nat|wgt*b(j));s::scale(w,wgt,b);
        }
    }
    let outer=|i:nat|f::sum(p.samples*p.samples,|u:nat|inside(i,u));
    let agg=|i:nat|(p.weight)(i)*f::sum(p.samples*p.samples,|u:nat|raw(i,u));
    assert forall|i:nat|i<p.contexts implies #[trigger] outer(i)==agg(i) by {
        let a=|u:nat|inside(i,u);let b=|u:nat|raw(i,u);
        assert(a =~= (|u:nat|(p.weight)(i)*b(u)));s::scale(p.samples*p.samples,(p.weight)(i),b);
    }
    s::ext(p.contexts,outer,agg);
    let direct=|i:nat|f::sum(p.samples*p.samples,|u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|z((i,u,a,k,b))))));
    assert forall|i:nat| #[trigger] outer(i)==direct(i) by {
        assert((|u:nat|inside(i,u)) =~= (|u:nat|f::sum(w,|a:nat|f::sum(w,|k:nat|f::sum(w,|b:nat|z((i,u,a,k,b)))))));
    }
    assert(outer =~= direct);assert(integrate(p,z)==f::sum(p.contexts,outer));
    let sample=|r:nat|t::vote(v(run::<P,S>(p,l,r,real)));
    assert((|r:nat|weight(p,r)*sample(r)) =~= (|r:nat|z(unpack(p,r))));
    assert(rate::<P,S>(p,l,v,real)==integrate(p,z));
    assert(fold(p,raw)==f::sum(p.contexts,agg));
    assert(rate::<P,S>(p,l,v,real)==fold(p,raw));
    if real {
        let a=|i:nat,u:nat|actual::<P,S>(p,l,v,i,u);
        assert(raw =~= (|i:nat,u:nat|w*w*w*a(i,u)));
        actual_sum::<P,S>(p,l,v);scale_fold(p,a,w*w*w);
    } else {assert(raw =~= (|i:nat,u:nat|later::<P,S>(p,l,v,i,u)));}
}
pub proof fn single<P:noise::Primitives,S>(p:Population,l:Plans<S>,v:Vote<S>)
    requires direct::represented(p),p.h==mix::mac::<P>(),legal(p,l),
    ensures t::dist(ideal_scale()*rate::<P,S>(p,l,v,true),ideal_scale()*rate::<P,S>(p,l,v,false))<=price::<P,S>(p,l,v),
{
    one::<P,S>(p,l,v);normalize::<P,S>(p,l,v,true);normalize::<P,S>(p,l,v,false);
    let w=s::width();product::power(32,32);s::word_mass();
    let j=product::unused();let d=hk::space(1);let a=count::<P,S>(p,l,v,true);
    assert(j==w*w && d==w*w*w*w);
    assert((j*w*w)*(w*w*w*a)==(w*w*w*d)*a) by(nonlinear_arith) requires j==w*w,d==w*w*w*w;
}
}
