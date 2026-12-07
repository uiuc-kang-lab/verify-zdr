//! Two independent traffic keys and a common continuation from the first public frame.
use vstd::prelude::*;
use crate::{blocks::Table,selected as s,padded as p,traffic as t};
verus! {
pub type Frame=Option<Seq<u8>>;
pub type Next=spec_fn(Frame)->Option<s::Send>;
pub type Vote=spec_fn(Frame,Frame)->bool;
pub type Keys=t::Local<Table>;
pub open spec fn valid(msg:Option<s::Send>)->bool {match msg {None=>true,Some(x)=>x.valid()}}
pub open spec fn frame(msg:Option<s::Send>,bit:bool,key:Table)->Frame {
    match msg {None=>None,Some(m)=>Some(p::frame(t::table_reply(key,m.query(bit),false)))}
}
pub proof fn issued_frame(m:s::Send,bit:bool,table:Table,key:Seq<u8>)
    requires m.valid(),forall|c:u32| (#[trigger] table(0,c))@==crate::blocks::real_block(key,0,c),
    ensures frame(Some(m),bit,table)==Some(confined_boundary::packet_game::packet_frame(
        crate::wire_source::seal(key,m.operand(bit)))),
{
    let q=m.query(bit);
    t::actual(table,q,false);s::ciphertext(&m,bit,table,key);
}
pub open spec fn leaf(m:Option<s::Send>,next:Next,v:Vote,a:bool,b:bool,k:Table,j:Table)->nat {
    let f=frame(m,a,k);t::vote(v(f,frame(next(f),b,j)))
}
pub open spec fn horizon()->nat {492544}
pub open spec fn votes(m:Option<s::Send>,next:Next,v:Vote,a:bool,b:bool)->spec_fn(Table,Table)->nat {
    |k:Table,j:Table|leaf(m,next,v,a,b,k,j)
}
pub open spec fn count(m:Option<s::Send>,next:Next,v:Vote,a:bool,b:bool,ks:Keys,js:Keys)->nat {
    let f=votes(m,next,v,a,b);t::units(horizon())*t::sum(ks,|k:Table|t::sum(js,|j:Table|f(k,j)))
}
pub open spec fn row(m:Option<s::Send>)->t::Local<s::Row<()>> {seq![(((),m),1nat)]}
pub type PublicVote=spec_fn((),Frame)->bool;
pub open spec fn refcount(m:Option<s::Send>,keys:Keys,v:PublicVote,bit:bool)->nat {
    t::ideal(row(m),keys,s::ask::<()>(bit),s::test(v),horizon(),false)
}
pub proof fn one(m:Option<s::Send>,keys:Keys,v:PublicVote,bit:bool)
    requires valid(m),
    ensures ({
        let d=row(m); let f=s::test(v); let l=s::ask::<()>(bit);
        &&& t::real(d,keys,l,f,horizon(),false)==t::units(horizon())*t::sum(keys,|k:Table|t::vote(v((),frame(m,bit,k))))
        &&& refcount(m,keys,v,bit)==refcount(m,keys,v,!bit)
    })
{
    hide(t::table_reply);hide(t::units);hide(t::from_bits);hide(t::ideal_vote);hide(t::population);
    let d=row(m);
    assert(d.len()==1 && d.last()==( ((),m),1nat) && d.drop_last().len()==0);
    assert forall|i:int|0<=i<d.len() implies valid(#[trigger] d[i].0.1) by {assert(i==0);}
    let ask=s::ask::<()>(bit);let test=s::test(v);
    let inner=|x:s::Row<()>|t::sum(keys,|k:Table|t::real_vote(x,ask,test,k,false));
    assert(t::sum(d,inner)==t::sum(d.drop_last(),inner)+d.last().1*inner(d.last().0));
    assert(t::sum(d.drop_last(),inner)==0);
    s::selected(d,keys,v);
    if bit {} else {}
    assert(refcount(m,keys,v,bit)==refcount(m,keys,v,!bit));
    assert((|k:Table|t::real_vote(((),m),s::ask::<()>(bit),s::test(v),k,false)) =~=
        (|k:Table|t::vote(v((),frame(m,bit,k)))));
}

// Generic identities for finite weighted laws. Neither independence nor an exchange
// of sums is introduced as a premise about the endpoints.
pub proof fn linear<A>(d:t::Local<A>,f:spec_fn(A)->nat,g:spec_fn(A)->nat,c:nat)
    ensures t::sum(d,|x:A|f(x)+c*g(x))==t::sum(d,f)+c*t::sum(d,g),
    decreases d.len(),
{
    reveal_with_fuel(t::sum,2);
    if d.len()>0 {
        let p=d.drop_last();let w=d.last().1;let x=d.last().0;
        let l=|x:A|f(x)+c*g(x);
        assert(t::sum(d,l)==t::sum(p,l)+w*l(x));
        assert(t::sum(d,f)==t::sum(p,f)+w*f(x));
        assert(t::sum(d,g)==t::sum(p,g)+w*g(x));
        linear(p,f,g,c);
        let w=d.last().1;let x=d.last().0;
        assert(w*(f(x)+c*g(x))==w*f(x)+c*(w*g(x))) by(nonlinear_arith);
        assert(c*(t::sum(d.drop_last(),g)+w*g(x))==c*t::sum(d.drop_last(),g)+c*(w*g(x))) by(nonlinear_arith);
        assert(t::sum(p,l)==t::sum(p,f)+c*t::sum(p,g));
        assert(t::sum(d,l)==t::sum(d,f)+c*t::sum(d,g));
    } else {
        assert(t::sum(d,|x:A|f(x)+c*g(x))==0 && t::sum(d,f)==0 && t::sum(d,g)==0);
        assert(c*0nat==0) by(nonlinear_arith);
    }
}
pub proof fn scale<A>(d:t::Local<A>,f:spec_fn(A)->nat,c:nat)
    ensures t::sum(d,|x:A|c*f(x))==c*t::sum(d,f),decreases d.len(),
{
    reveal_with_fuel(t::sum,2);
    if d.len()>0 {
        let p=d.drop_last();let w=d.last().1;let x=d.last().0;
        let l=|x:A|c*f(x);
        assert(t::sum(d,l)==t::sum(p,l)+w*l(x));
        assert(t::sum(d,f)==t::sum(p,f)+w*f(x));
        scale(p,f,c);
        let w=d.last().1;let x=d.last().0;
        assert(c*(t::sum(d.drop_last(),f)+w*f(x))==c*t::sum(d.drop_last(),f)+w*(c*f(x))) by(nonlinear_arith);
        assert(t::sum(p,l)==c*t::sum(p,f));
        assert(t::sum(d,l)==c*t::sum(d,f));
    } else {
        assert(t::sum(d,|x:A|c*f(x))==0 && t::sum(d,f)==0);
        assert(c*0nat==0) by(nonlinear_arith);
    }
}
pub proof fn exchange<A,B>(d:t::Local<A>,e:t::Local<B>,f:spec_fn(A,B)->nat)
    ensures t::sum(d,|x:A|t::sum(e,|y:B|f(x,y)))==t::sum(e,|y:B|t::sum(d,|x:A|f(x,y))),
    decreases d.len(),
{
    reveal_with_fuel(t::sum,2);
    if d.len()>0 {
        let p=d.drop_last();let (x,w)=d.last();
        let l=|u:A|t::sum(e,|y:B|f(u,y));
        assert(t::sum(d,l)==t::sum(p,l)+w*l(x));
        exchange(p,e,f);
        let a=|y:B|t::sum(p,|u:A|f(u,y));let b=|y:B|f(x,y);
        linear(e,a,b,w);
        assert((|y:B|t::sum(d,|u:A|f(u,y))) =~= (|y:B|a(y)+w*b(y)));
        assert(t::sum(e,|y:B|a(y)+w*b(y))==t::sum(e,a)+w*t::sum(e,b));
        assert(t::sum(p,l)==t::sum(e,a));
        assert(l(x)==t::sum(e,b));
        assert(t::sum(d,l)==t::sum(e,|y:B|t::sum(d,|u:A|f(u,y))));
    }else{
        let zero=|_:B|0nat;
        scale(e,zero,0);
        assert(t::sum(e,|y:B|0nat*zero(y))==0nat*t::sum(e,zero));
        assert((|y:B|0nat*zero(y)) =~= (|_:B|0nat*0nat));
        assert(0nat*t::sum(e,zero)==0) by(nonlinear_arith);
        assert((|y:B|t::sum(d,|u:A|f(u,y))) =~= (|_:B|0nat*0nat));
    }
}
pub open spec fn first_view(next:Next,v:Vote,b:bool,j:Table)->PublicVote {
    |_:(),f:Frame|v(f,frame(next(f),b,j))
}
pub open spec fn second_view(v:Vote,f:Frame)->PublicVote {|_:(),g:Frame|v(f,g)}
pub open spec fn ref1(m:Option<s::Send>,next:Next,v:Vote,ks:Keys,js:Keys,a:bool,b:bool)->nat {
    t::sum(js,|j:Table|refcount(m,ks,first_view(next,v,b,j),a))
}
pub open spec fn second_ref_at(m:Option<s::Send>,next:Next,v:Vote,js:Keys,a:bool)->spec_fn(Table,bool)->nat {
    |k:Table,z:bool|{let f=frame(m,a,k);refcount(next(f),js,second_view(v,f),z)}
}
pub open spec fn ref2(m:Option<s::Send>,next:Next,v:Vote,ks:Keys,js:Keys,a:bool,b:bool)->nat {
    let id=second_ref_at(m,next,v,js,a);t::sum(ks,|k:Table|id(k,b))
}
pub open spec fn real1(m:Option<s::Send>,next:Next,v:Vote,ks:Keys,js:Keys,a:bool,b:bool)->nat {
    t::sum(js,|j:Table|t::real(row(m),ks,s::ask::<()>(a),s::test(first_view(next,v,b,j)),horizon(),false))
}
pub open spec fn real2(m:Option<s::Send>,next:Next,v:Vote,ks:Keys,js:Keys,a:bool,b:bool)->nat {
    t::sum(ks,|k:Table|{let f=frame(m,a,k);
        t::real(row(next(f)),js,s::ask::<()>(b),s::test(second_view(v,f)),horizon(),false)})
}
pub proof fn first(m:Option<s::Send>,next:Next,v:Vote,ks:Keys,js:Keys,a:bool,b:bool)
    requires valid(m),
    ensures count(m,next,v,a,b,ks,js)==real1(m,next,v,ks,js,a,b),
        ref1(m,next,v,ks,js,a,b)==ref1(m,next,v,ks,js,!a,b),
{
    hide(t::table_reply);hide(t::units);hide(t::ideal_vote);hide(t::population);hide(t::real);hide(t::ideal);hide(t::sum);
    let h=t::units(horizon());
    let f=votes(m,next,v,a,b);
    let marginal=|j:Table|t::sum(ks,|k:Table|f(k,j));
    let rv=|j:Table|t::real(row(m),ks,s::ask::<()>(a),s::test(first_view(next,v,b,j)),horizon(),false);
    assert(rv =~= (|j:Table|h*marginal(j))) by {
        assert forall|j:Table| rv(j)==h*#[trigger] marginal(j) by {
            let view=first_view(next,v,b,j);one(m,ks,view,a);
            assert((|k:Table|t::vote(view((),frame(m,a,k)))) =~= (|k:Table|f(k,j)));
        }
    }
    scale(js,marginal,h);exchange(ks,js,f);
    assert(real1(m,next,v,ks,js,a,b)==t::sum(js,rv));
    assert(t::sum(js,rv)==h*t::sum(js,marginal));
    assert(t::sum(js,marginal)==t::sum(ks,|k:Table|t::sum(js,|j:Table|f(k,j))));
    assert(count(m,next,v,a,b,ks,js)==h*t::sum(ks,|k:Table|t::sum(js,|j:Table|f(k,j))));
    assert((|j:Table|refcount(m,ks,first_view(next,v,b,j),a)) =~=
           (|j:Table|refcount(m,ks,first_view(next,v,b,j),!a))) by {
        assert forall|j:Table| #[trigger] refcount(m,ks,first_view(next,v,b,j),a)==
            refcount(m,ks,first_view(next,v,b,j),!a) by {one(m,ks,first_view(next,v,b,j),a);}
    }
}
pub proof fn second(m:Option<s::Send>,next:Next,v:Vote,ks:Keys,js:Keys,a:bool,b:bool)
    requires forall|f:Frame|valid(#[trigger] next(f)),
    ensures count(m,next,v,a,b,ks,js)==real2(m,next,v,ks,js,a,b),
        ref2(m,next,v,ks,js,a,b)==ref2(m,next,v,ks,js,a,!b),
{
    hide(t::table_reply);hide(t::units);hide(t::ideal_vote);hide(t::population);hide(t::real);hide(t::ideal);hide(t::sum);
    let h=t::units(horizon());
    let tally=votes(m,next,v,a,b);let marginal=|k:Table|t::sum(js,|j:Table|tally(k,j));
    let rv=|k:Table|{let f=frame(m,a,k);
        t::real(row(next(f)),js,s::ask::<()>(b),s::test(second_view(v,f)),horizon(),false)};
    assert(rv =~= (|k:Table|h*marginal(k))) by {
        assert forall|k:Table| rv(k)==h*#[trigger] marginal(k) by {
            let f=frame(m,a,k);let view=second_view(v,f);one(next(f),js,view,b);
            assert((|j:Table|t::vote(view((),frame(next(f),b,j)))) =~= (|j:Table|tally(k,j)));
        }
    }
    scale(ks,marginal,h);
    let id=second_ref_at(m,next,v,js,a);
    assert((|k:Table|id(k,b)) =~= (|k:Table|id(k,!b))) by {
        assert forall|k:Table| #[trigger] id(k,b)==id(k,!b) by {
            let f=frame(m,a,k);one(next(f),js,second_view(v,f),b);
        }
    }
}
pub proof fn duplex(m:Option<s::Send>,next:Next,v:Vote,ks:Keys,js:Keys)
    requires valid(m),forall|f:Frame|valid(#[trigger] next(f)),
    ensures ({
        let end0=count(m,next,v,false,false,ks,js);let end1=count(m,next,v,true,true,ks,js);
        &&& t::dist(end0,end1)<=
            t::dist(real1(m,next,v,ks,js,false,false),ref1(m,next,v,ks,js,false,false))+
            t::dist(real1(m,next,v,ks,js,true,false),ref1(m,next,v,ks,js,true,false))+
            t::dist(real2(m,next,v,ks,js,true,false),ref2(m,next,v,ks,js,true,false))+
            t::dist(real2(m,next,v,ks,js,true,true),ref2(m,next,v,ks,js,true,true))
    })
{
    hide(count);hide(real1);hide(real2);hide(ref1);hide(ref2);
    first(m,next,v,ks,js,false,false);first(m,next,v,ks,js,true,false);
    second(m,next,v,ks,js,true,false);second(m,next,v,ks,js,true,true);
}
// Draw the common initial caller context before either independent key. Each row
// may carry its own private operands, public-rule coins and final observation.
pub type Context=(Option<s::Send>,Next,Vote);
pub open spec fn legal(x:Context)->bool {
    valid(x.0) && forall|f:Frame|valid(#[trigger] (x.1)(f))
}
pub enum Stage { Endpoint, FirstReal, FirstIdeal, SecondReal, SecondIdeal }
pub open spec fn tally(x:Context,stage:Stage,ks:Keys,js:Keys,a:bool,b:bool)->nat {
    let (m,n,v)=x;
    match stage {
        Stage::Endpoint=>count(m,n,v,a,b,ks,js),
        Stage::FirstReal=>real1(m,n,v,ks,js,a,b),
        Stage::FirstIdeal=>ref1(m,n,v,ks,js,a,b),
        Stage::SecondReal=>real2(m,n,v,ks,js,a,b),
        Stage::SecondIdeal=>ref2(m,n,v,ks,js,a,b),
    }
}
pub open spec fn run(d:t::Local<Context>,stage:Stage,ks:Keys,js:Keys,a:bool,b:bool)->nat {
    t::sum(d,|x:Context|tally(x,stage,ks,js,a,b))
}
proof fn aggregate(d:t::Local<Context>,ks:Keys,js:Keys,a:bool,b:bool)
    requires forall|i:int|0<=i<d.len() ==> legal(#[trigger] d[i].0),
    ensures run(d,Stage::Endpoint,ks,js,a,b)==run(d,Stage::FirstReal,ks,js,a,b),
        run(d,Stage::Endpoint,ks,js,a,b)==run(d,Stage::SecondReal,ks,js,a,b),
        run(d,Stage::FirstIdeal,ks,js,a,b)==run(d,Stage::FirstIdeal,ks,js,!a,b),
        run(d,Stage::SecondIdeal,ks,js,a,b)==run(d,Stage::SecondIdeal,ks,js,a,!b),
    decreases d.len(),
{
    hide(count);hide(real1);hide(real2);hide(ref1);hide(ref2);
    if d.len()>0 {
        let p=d.drop_last();
        assert forall|i:int|0<=i<p.len() implies legal(#[trigger] p[i].0) by {assert(p[i]==d[i]);}
        aggregate(p,ks,js,a,b);
        assert(d.last()==d[d.len()-1]);
        let (m,next,v)=d.last().0;
        first(m,next,v,ks,js,a,b);second(m,next,v,ks,js,a,b);
    }
}
pub proof fn finite_duplex(d:t::Local<Context>,ks:Keys,js:Keys)
    requires forall|i:int|0<=i<d.len() ==> legal(#[trigger] d[i].0),
    ensures t::dist(run(d,Stage::Endpoint,ks,js,false,false),run(d,Stage::Endpoint,ks,js,true,true))<=
        t::dist(run(d,Stage::FirstReal,ks,js,false,false),run(d,Stage::FirstIdeal,ks,js,false,false))+
        t::dist(run(d,Stage::FirstReal,ks,js,true,false),run(d,Stage::FirstIdeal,ks,js,true,false))+
        t::dist(run(d,Stage::SecondReal,ks,js,true,false),run(d,Stage::SecondIdeal,ks,js,true,false))+
        t::dist(run(d,Stage::SecondReal,ks,js,true,true),run(d,Stage::SecondIdeal,ks,js,true,true)),
{
    hide(run);
    aggregate(d,ks,js,false,false);aggregate(d,ks,js,true,false);aggregate(d,ks,js,true,true);
}

}
