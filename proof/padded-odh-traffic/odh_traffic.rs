//! Continue the public first-target experiment through both Noise flights and the duplex vote.
use vstd::prelude::*;
use super as c;
use confined_boundary::{client,preimage,policy};
use crate::{duplex,experiment::{Point,Group},finite as f,first,noise,probability::Population,
    reduction as h,second_mix as m,split_law as s,traffic as t,product};
verus! {
pub struct Caller {
    pub binding:spec_fn(Point)->h::Bytes,
    pub ephemeral:nat,
    pub resume:spec_fn(first::Powers,h::Bytes,h::Bytes)->duplex::Context,
}
pub type Callers=spec_fn(nat)->Caller;
pub open spec fn binding<C:client::Primitives>(nonce:Point,deployment:[Point;4])->spec_fn(Point)->h::Bytes {
    |key:Point|C::digest(preimage::binding_input(&nonce,&key,&C::digest(preimage::deployment_input(&deployment))))@
}
pub proof fn approved<C:client::Primitives>(expected:policy::Policy,encoded:h::Bytes,nonce:Point,
    accepted:client::Accepted<C::Handshake>,first_packet:h::Bytes)
    requires client::accepted::<C>(expected,encoded,&nonce,accepted,first_packet),
    ensures binding::<C>(nonce,*expected.deployment)(accepted.session().key)==accepted.session().binding@,
        accepted.session().key@==encoded.subrange(4,36),
{client::accepted_binding::<C>(expected,encoded,&nonce,accepted,first_packet);}
pub open spec fn initial<P:noise::Primitives>(x:Caller,n:first::Powers)->h::Bytes {
    P::sha(P::sha(noise::protocol_model()+(x.binding)(n.1))+n.1@)
}
pub open spec fn packet<P:noise::Primitives>(x:Caller,n:first::Powers,key:h::Bytes)->h::Bytes {
    m::flight::<P>(n.0@,initial::<P>(x,n),(Seq::empty(),key))
}
pub open spec fn flight<P:noise::Primitives>(g:Group,x:Caller,n:first::Powers,key:h::Bytes)->c::Flight {
    let first=packet::<P>(x,n,key);
    c::Flight{public:(g.public)(x.ephemeral)@,
        prior:P::sha(P::sha(initial::<P>(x,n)+n.0@)+first.subrange(32,48)),
        input:(g.encode)((g.dh)(x.ephemeral,n.0)),
        resume:|second:h::Bytes|(x.resume)(n,first,second)}
}
pub open spec fn vote<P:noise::Primitives>(g:Group,x:Caller,n:first::Powers,b:bool)->s::Vote {
    |pair:h::Pair|{let z=flight::<P>(g,x,n,pair.1);
        c::observe::<P>(z,b)(m::derive(m::mac::<P>(),pair.0,z.input))}
}
pub open spec fn test<P:noise::Primitives>(g:Group,x:Callers,b:bool)->first::Vote {
    |i:nat,n:first::Powers,pair:h::Pair|vote::<P>(g,x(i),n,b)(pair)
}
pub open spec fn price<P:noise::Primitives>(g:Group,x:Caller,n:first::Powers)->nat {
    f::sum(s::width(),|j:nat|c::cost::<P>(flight::<P>(g,x,n,s::word(j))))
}
pub open spec fn lawful<P:noise::Primitives>(g:Group,x:Caller,n:first::Powers)->bool {
    forall|j:nat|j<s::width() ==> c::valid(#[trigger] flight::<P>(g,x,n,s::word(j)))
}
pub proof fn reached<P:noise::Primitives>(p:Population,u:nat,x:Caller,a:h::Bytes,e:h::Bytes,
    msg1:h::Bytes,ck1:h::Bytes,h1:h::Bytes,msg2:h::Bytes,ck2:h::Bytes,h2:h::Bytes)
    requires ({
        let setup=p.setup(u);let n=setup.public().names;let g=p.group;
        &&& p.h==m::mac::<P>()
        &&& P::public_model(a)==n.0@ && P::public_model(e)==(g.public)(x.ephemeral)@
        &&& P::dh_model(a,n.1@)==Some((g.encode)(g.shared(setup.keys)))
        &&& P::dh_model(e,n.0@)==Some((g.encode)((g.dh)(x.ephemeral,n.0)))
        &&& noise::write_relation::<P>(noise::protocol_model(),initial::<P>(x,n),a,n.1@,msg1,ck1,h1)
        &&& noise::write_relation::<P>(ck1,h1,e,n.0@,msg2,ck2,h2)
    }),
    ensures ({
        let n=p.setup(u).public().names;let first_pair=first::honest(p,u);
        let z=flight::<P>(p.group,x,n,first_pair.1);
        let second_pair=m::derive(m::mac::<P>(),first_pair.0,z.input);
        &&& ck1==first_pair.0 && ck2==second_pair.0
        &&& msg1==packet::<P>(x,n,first_pair.1) && h1==z.prior
        &&& msg2==m::flight::<P>(z.public,z.prior,second_pair)
        &&& c::context::<P>(z,second_pair.1)==(x.resume)(n,msg1,msg2)
    }),
{
    let setup=p.setup(u);let n=setup.public().names;let g=p.group;
    let i=(g.encode)(g.shared(setup.keys));let j=(g.encode)((g.dh)(x.ephemeral,n.0));
    first::protocol();first::noise::<P>(p,u);h::source::<P>(noise::protocol_model(),i);
    m::reached::<P>(noise::protocol_model(),initial::<P>(x,n),a,n.1@,msg1,ck1,h1,i);
    m::reached::<P>(ck1,h1,e,n.0@,msg2,ck2,h2,j);
}
pub proof fn grouped<P:noise::Primitives>(g:Group,x:Caller,p:first::Powers,b:bool)
    ensures s::product(vote::<P>(g,x,p,b))==f::sum(s::width(),|j:nat|c::endpoint::<P>(flight::<P>(g,x,p,s::word(j)),b)),
{
    hide(f::sum);hide(s::width);hide(c::observe);hide(m::derive);
    let w=s::width();let v=vote::<P>(g,x,p,b);
    let q=|i:nat,j:nat|s::detect(v,(s::word(i),s::word(j)));
    c::transpose(w,w,q);
    let a=|j:nat|f::sum(w,|i:nat|q(i,j));
    let k=|j:nat|c::endpoint::<P>(flight::<P>(g,x,p,s::word(j)),b);
    assert forall|j:nat|j<w implies #[trigger] a(j)==k(j) by {
        let z=flight::<P>(g,x,p,s::word(j));let v2=c::observe::<P>(z,b);
        let left=|i:nat|q(i,j);let right=|i:nat|s::detect(v2,m::derive(m::mac::<P>(),s::word(i),z.input));
        assert forall|i:nat|i<w implies #[trigger] left(i)==right(i) by {}
        s::ext(w,left,right);
    }
    s::ext(w,a,k);
    let l=|i:nat|f::sum(w,|j:nat|q(i,j));
    let r=|i:nat|f::sum(w,|j:nat|s::detect(v,(s::word(i),s::word(j))));
    assert forall|i:nat|i<w implies #[trigger] l(i)==r(i) by {
        assert((|j:nat|q(i,j)) =~= (|j:nat|s::detect(v,(s::word(i),s::word(j)))));
    }
    s::ext(w,l,r);
}
pub proof fn row<P:noise::Primitives>(g:Group,x:Caller,p:first::Powers)
    requires lawful::<P>(g,x,p),
    ensures t::dist(c::real_scale()*s::product(vote::<P>(g,x,p,false)),
        c::real_scale()*s::product(vote::<P>(g,x,p,true)))<=price::<P>(g,x,p),
{
    hide(c::cost);hide(c::endpoint);hide(c::real_scale);hide(flight);hide(s::product);hide(f::sum);hide(s::width);
    let z=|j:nat|flight::<P>(g,x,p,s::word(j));
    let a=|j:nat|c::endpoint::<P>(z(j),false);let b=|j:nat|c::endpoint::<P>(z(j),true);
    let cost=|j:nat|c::cost::<P>(z(j));
    assert forall|j:nat|j<s::width() implies t::dist(c::real_scale()*a(j),c::real_scale()*b(j))<=#[trigger] cost(j)
        by {c::comparison::<P>(z(j));}
    c::collect(s::width(),a,b,cost,c::real_scale());grouped::<P>(g,x,p,false);grouped::<P>(g,x,p,true);
    assert(a =~= (|j:nat|c::endpoint::<P>(flight::<P>(g,x,p,s::word(j)),false)));
    assert(b =~= (|j:nat|c::endpoint::<P>(flight::<P>(g,x,p,s::word(j)),true)));
    assert(cost =~= (|j:nat|c::cost::<P>(flight::<P>(g,x,p,s::word(j)))));
    assert(s::product(vote::<P>(g,x,p,false))==f::sum(s::width(),a));
    assert(s::product(vote::<P>(g,x,p,true))==f::sum(s::width(),b));
    assert(price::<P>(g,x,p)==f::sum(s::width(),cost));
}
pub proof fn ideal(p:Population,v:first::Vote,i:nat,u:nat)
    ensures ({
        let n=p.setup(u).public().names;let one=|pair:h::Pair|v(i,n,pair);
        product::draw(p,v,i,u,false)==(p.weight)(i)*s::product(one)
    }),
{
    hide(f::sum);hide(f::power);
    let n=p.setup(u).public().names;let w=(p.weight)(i);let one=|pair:h::Pair|v(i,n,pair);
    let weighted=product::weighted(p,v,i,u);
    let a=|i:nat|f::sum(s::width(),|j:nat|weighted((s::word(i),s::word(j))));
    let b=|i:nat|f::sum(s::width(),|j:nat|s::detect(one,(s::word(i),s::word(j))));
    assert forall|i:nat|i<s::width() implies #[trigger] a(i)==w*b(i) by {
        let left=|j:nat|weighted((s::word(i),s::word(j)));
        let right=|j:nat|s::detect(one,(s::word(i),s::word(j)));
        assert forall|j:nat|j<s::width() implies #[trigger] left(j)==w*right(j) by {
            let pair=(s::word(i),s::word(j));
            if one(pair) { assert(w*1nat==w) by(nonlinear_arith); } else { assert(w*0nat==0) by(nonlinear_arith); }
        }
        s::ext(s::width(),left,|j:nat|w*right(j));s::scale(s::width(),w,right);
    }
    s::ext(s::width(),a,|i:nat|w*b(i));s::scale(s::width(),w,b);
    let direct=|i:nat|f::sum(product::width(),|j:nat|weighted((f::bytes(i,32),f::bytes(j,32))));
    assert(s::width()==product::width());
    assert forall|i:nat|i<s::width() implies #[trigger] direct(i)==a(i) by {
        assert((|j:nat|weighted((f::bytes(i,32),f::bytes(j,32)))) =~= (|j:nat|weighted((s::word(i),s::word(j)))));
    }
    s::ext(s::width(),direct,a);
    assert(product::separate(weighted)==f::sum(product::width(),direct));
    assert(s::product(one)==f::sum(s::width(),b));
}
pub open spec fn operand<P:noise::Primitives>(base:Population,x:Callers,b:bool,is_real:bool)->nat {
    let v=test::<P>(base.group,x,b);product::direct(first::experiment(base,v),v,is_real)
}
pub open spec fn charge<P:noise::Primitives>(base:Population,x:Callers,b:bool)->nat {
    let p=first::experiment(base,test::<P>(base.group,x,b));
    p.residual()+h::gap(p.votes(h::Game::ExpandReal(0)),p.votes(h::Game::ExpandRF(0)))
}
pub open spec fn cell<P:noise::Primitives>(p:Population,x:Callers,i:nat,u:nat)->nat {
    (p.weight)(i)*price::<P>(p.group,x(i),p.setup(u).public().names)
}
pub open spec fn subtotal<P:noise::Primitives>(p:Population,x:Callers,i:nat)->nat {
    f::sum(p.samples*p.samples,|u:nat|cell::<P>(p,x,i,u))
}
pub open spec fn legal<P:noise::Primitives>(base:Population,x:Callers)->bool {
    forall|i:nat,u:nat|i<base.contexts && u<base.samples*base.samples ==>
        #[trigger] lawful::<P>(base.group,x(i),base.setup(u).public().names)
}
pub proof fn weighted_row<P:noise::Primitives>(base:Population,x:Callers,i:nat,u:nat)
    requires lawful::<P>(base.group,x(i),base.setup(u).public().names),
    ensures ({
        let v=|b:bool|test::<P>(base.group,x,b);
        let draw=|b:bool|product::draw(first::experiment(base,v(b)),v(b),i,u,false);
        t::dist(c::real_scale()*draw(false),c::real_scale()*draw(true))<=cell::<P>(base,x,i,u)
    }),
{
    hide(f::sum);hide(s::product);hide(c::real_scale);hide(price);hide(vote);hide(product::draw);
    let n=base.setup(u).public().names;let w=(base.weight)(i);let k=c::real_scale();
    let raw=|b:bool|s::product(vote::<P>(base.group,x(i),n,b));
    let v=|b:bool|test::<P>(base.group,x,b);
    let draw=|b:bool|product::draw(first::experiment(base,v(b)),v(b),i,u,false);
    assert forall|b:bool|#[trigger] draw(b)==w*raw(b) by {
        let p=first::experiment(base,v(b));ideal(p,v(b),i,u);
        assert(p.setup(u).public().names==n);
        assert((|pair:h::Pair|v(b)(i,n,pair)) =~= vote::<P>(base.group,x(i),n,b));
    }
    let q=price::<P>(base.group,x(i),n);row::<P>(base.group,x(i),n);
    assert(t::dist(k*raw(false),k*raw(true))<=q);
    c::scaled(k*raw(false),k*raw(true),w);
    assert(w*t::dist(k*raw(false),k*raw(true))<=w*q) by(nonlinear_arith)
        requires t::dist(k*raw(false),k*raw(true))<=q;
    assert forall|b:bool|k*#[trigger] draw(b)==w*(k*raw(b)) by {
        assert(k*draw(b)==w*(k*raw(b))) by(nonlinear_arith) requires draw(b)==w*raw(b);
    }
}
pub proof fn averaged<P:noise::Primitives>(base:Population,x:Callers)
    requires legal::<P>(base,x),
    ensures t::dist(c::real_scale()*operand::<P>(base,x,false,false),c::real_scale()*operand::<P>(base,x,true,false))
        <=f::sum(base.contexts,|i:nat|subtotal::<P>(base,x,i)),
{
    hide(product::draw);hide(c::real_scale);hide(cell);hide(f::sum);hide(lawful);
    let v=|b:bool|test::<P>(base.group,x,b);let p=|b:bool|first::experiment(base,v(b));
    let left=|i:nat|product::by_key(p(false),v(false),i,false);
    let right=|i:nat|product::by_key(p(true),v(true),i,false);
    let sub=|i:nat|subtotal::<P>(base,x,i);let k=c::real_scale();
    assert forall|i:nat|i<base.contexts implies t::dist(k*left(i),k*right(i))<=#[trigger] sub(i) by {
        let a=|u:nat|product::draw(p(false),v(false),i,u,false);
        let b=|u:nat|product::draw(p(true),v(true),i,u,false);
        let prices=|u:nat|cell::<P>(base,x,i,u);
        assert forall|u:nat|u<base.samples*base.samples implies t::dist(k*a(u),k*b(u))<=#[trigger] prices(u)
            by {weighted_row::<P>(base,x,i,u);}
        c::collect(base.samples*base.samples,a,b,prices,k);
    }
    c::collect(base.contexts,left,right,sub,k);
}
pub proof fn comparison<P:noise::Primitives>(base:Population,x:Callers)
    requires crate::direct::represented(base),legal::<P>(base,x),base.h==m::mac::<P>(),
    ensures ({
        let k=c::real_scale();let d=h::space(1);
        t::dist(k*(d*operand::<P>(base,x,false,true)),k*(d*operand::<P>(base,x,true,true)))<=
            k*(charge::<P>(base,x,false)+charge::<P>(base,x,true))
            +product::unused()*f::sum(base.contexts,|i:nat|subtotal::<P>(base,x,i))
    }),
{
    hide(operand);hide(charge);hide(subtotal);hide(c::real_scale);hide(product::unused);hide(h::space);hide(f::sum);
    let k=c::real_scale();let d=h::space(1);let w=product::unused();
    let a=|b:bool|operand::<P>(base,x,b,true);let i=|b:bool|operand::<P>(base,x,b,false);
    let fee=|b:bool|charge::<P>(base,x,b);let cost=f::sum(base.contexts,|j:nat|subtotal::<P>(base,x,j));
    assert forall|b:bool|t::dist(k*(d*a(b)),w*(k*i(b)))<=k*#[trigger] fee(b) by {
        let v=test::<P>(base.group,x,b);let p=first::experiment(base,v);
        assert forall|u:nat|u<p.samples*p.samples implies {
            let setup=p.setup(u);let keys=setup.keys;let n=setup.public().names;
            let z=#[trigger] p.group.shared(p.setup(u).keys);
            &&& z==(p.group.dh)(keys.b,n.0)
            &&& (p.group.encode)(z).len()==32
        } by {
            assert(p.setup(u).keys==base.setup(u).keys);
            assert(p.setup(u).public().names==base.setup(u).public().names);
            assert((base.group.encode)(base.group.shared(base.setup(u).keys)).len()==32);
        }
        crate::direct::finite_bound(base,v);
        reveal(operand);reveal(charge);
        assert(t::dist(d*a(b),w*i(b))<=fee(b));
        c::scaled(d*a(b),w*i(b),k);
        assert(k*t::dist(d*a(b),w*i(b))<=k*fee(b)) by(nonlinear_arith) requires t::dist(d*a(b),w*i(b))<=fee(b);
        assert(k*(w*i(b))==w*(k*i(b))) by(nonlinear_arith);
    }
    averaged::<P>(base,x);let l=k*i(false);let r=k*i(true);
    c::scaled(l,r,w);
    assert(w*t::dist(l,r)<=w*cost) by(nonlinear_arith) requires t::dist(l,r)<=cost;
    assert(t::dist(k*(d*a(false)),w*l)<=k*fee(false));
    assert(t::dist(k*(d*a(true)),w*r)<=k*fee(true));
    assert(k*(fee(false)+fee(true))==k*fee(false)+k*fee(true)) by(nonlinear_arith);
}
}
