use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use joint_environment as joint;
#[cfg(verus_keep_ghost)]
use crate::cuts::{third,pass,fibers};

verus! {
pub type Guess=Option<Seq<u8>>;
pub type Replies=spec_fn(u8,u8)->Guess;
pub open spec fn common(k:int,g:Guess)->bool {
    g.is_some() && g.unwrap().len()==k && (k<1 || g.unwrap()[0]==0) && (k<2 || g.unwrap()[1]==0)
}
pub open spec fn low_hits(x:u8,n:nat,k:int,f:Replies)->nat
    decreases n,
{
    if n==0 {0} else {
        let y=(n-1) as u8;
        low_hits(x,(n-1) as nat,k,f)+ if pass(x,y,k,f(x,y)) {1nat} else {0nat}
    }
}
pub open spec fn hits(n:nat,k:int,f:Replies)->nat
    decreases n,
{
    if n==0 {0} else {hits((n-1) as nat,k,f)+low_hits((n-1) as u8,256,k,f)}
}
pub open spec fn lows(n:nat,k:int,g:Guess)->nat {
    if k<4 {n} else if (g.unwrap()[3] as nat)<n {1} else {0}
}
pub open spec fn groups(n:nat,k:int,g:Guess)->nat {
    if k<3 {n} else if 1<=g.unwrap()[2]<=n {1} else {0}
}
pub proof fn one_group(x:u8,n:nat,k:int,f:Replies,g:Guess)
    requires x<32,n<=256,0<=k<=4,forall|y:u8| #[trigger] f(x,y)==g,
    ensures low_hits(x,n,k,f)==if common(k,g) && (k<3 || g.unwrap()[2]==1+x){lows(n,k,g)}else{0nat},
    decreases n,
{
    if n>0 {
        let y=(n-1) as u8;
        one_group(x,(n-1) as nat,k,f,g);
        fibers(x,y,k,g);
        assert(f(x,y)==g);
    }
}
pub proof fn all_groups(n:nat,k:int,f:Replies,g:Guess)
    requires n<=32,0<=k<=4,forall|x:u8,y:u8| x<32 ==> #[trigger] f(x,y)==g,
    ensures hits(n,k,f)==if common(k,g){groups(n,k,g)*lows(256,k,g)}else{0nat},
    decreases n,
{
    if n>0 {
        let x=(n-1) as u8;
        all_groups((n-1) as nat,k,f,g);
        one_group(x,256,k,f,g);
        let a=groups(n,k,g);let b=groups((n-1) as nat,k,g);let v=lows(256,k,g);
        if common(k,g) {
            if k<3 || g.unwrap()[2]==1+x {
                assert(a==b+1);
                assert(low_hits(x,256,k,f)==v);
                assert(a*v==b*v+v) by(nonlinear_arith) requires a==b+1;
            } else {
                assert(a==b);
                assert(low_hits(x,256,k,f)==0);
            }
        }
        assert(hits(n,k,f)==hits((n-1) as nat,k,f)+low_hits(x,256,k,f));
    } else if common(k,g) {
        assert(groups(0,k,g)==0);
    }
}
pub open spec fn private_body(x:u8,y:u8)->Seq<u8> {
    seq![90u8,78u8,82u8,49u8,0u8,0u8,0u8,1u8]+Seq::new((third(x,y)-8) as nat,|_:int| 120u8)
}

pub proof fn admitted_body(x:u8,y:u8)
    requires x<32,
    ensures private_body(x,y).len()==third(x,y),231<=private_body(x,y).len()<=8422,
        confined_boundary::records::inference_request_valid(private_body(x,y),16384,1),
        forall|j:int| 8<=j<private_body(x,y).len() ==> #[trigger] private_body(x,y)[j]==120u8,
{
    crate::cuts::family(x,y);
    let m=private_body(x,y);
    assert(m.take(8) =~= seq![90u8,78u8,82u8,49u8,0u8,0u8,0u8,1u8]);
}

// Exactly 13 private fair bits suffice on this quantified environment branch.
pub fn generate(bits:u16)->(body:Vec<u8>)
    requires bits<8192,
    ensures body@==private_body((bits>>8) as u8,bits as u8),
        confined_boundary::records::inference_request_valid(body@,16384,1),
        body.len()==231+bits,
{
    assert(((bits>>8) as u8)<32 && bits as u32 == ((bits>>8) as u32)*256u32+(bits as u8) as u32)
        by(bit_vector) requires bits<8192u16;
    let ghost x=(bits>>8) as u8;let ghost y=bits as u8;
    let mut result=vec![90u8,78,82,49,0,0,0,1];
    let n=231+bits as usize;
    proof {admitted_body(x,y);}
    assert(result@ =~= private_body(x,y).take(8));
    while result.len()<n
        invariant 8<=result.len()<=n, n==third(x,y),result@==private_body(x,y).take(result.len() as int),
        decreases n-result.len(),
    {
        result.push(120u8);
        assert(result@ =~= private_body(x,y).take(result.len() as int));
    }
    assert(result@ =~= private_body(x,y));
    result
}

// The fixed host is called by joint::advance on its actual HostHistory.
// The secret prompt is passed through the private U interface. Neither
// arbitrary hidden functionality state nor honest coins have to agree.
pub proof fn stopped_ideal<F,M,K,T,P,A,D,L>(
    propose:joint::Propose<M,A,T,D>,fun:joint::Functionality<F,Seq<u8>,A,D,K,L>,
    publish:joint::Publish<M,A,D,L,T,P>,host:joint::Host<P,A>,
    past:joint::History<P>,signal:Seq<u8>,states:spec_fn(u8,u8)->F,coins:spec_fn(u8,u8)->K,
    sim:M,t:T,k:int,view:spec_fn(P)->Guess,
)
    requires 0<=k<=4,
        forall|x:u8,y:u8| #![trigger private_body(x,y)] x<32 ==> {
            let a=host(joint::host_history(past),signal);
            let d=propose(sim,a,t);
            fun(states(x,y),private_body(x,y),a,d,coins(x,y)).1
            ==fun(states(0,0),private_body(0,0),a,d,coins(0,0)).1
        },
    ensures ({
        let w=joint::ideal(propose,fun,publish);
        let replies=|x:u8,y:u8| view(joint::advance(w,host,(states(x,y),sim),past,
            (private_body(x,y),signal),(coins(x,y),t)).1.public);
        &&& hits(32,k,replies)<=if k<=2{8192nat}else if k==3{256nat}else{1nat}
        &&& forall|x:u8,y:u8| x<32 ==> #[trigger] private_body(x,y).len()==third(x,y)
    }),
{
    let w=joint::ideal(propose,fun,publish);
    let a=host(joint::host_history(past),signal);
    let replies=|x:u8,y:u8| view(joint::advance(w,host,(states(x,y),sim),past,
        (private_body(x,y),signal),(coins(x,y),t)).1.public);
    let g=replies(0,0);
    assert forall|x:u8,y:u8| x<32 implies #[trigger] replies(x,y)==g by {
        assert(fun(states(x,y),private_body(x,y),a,propose(sim,a,t),coins(x,y)).1
            ==fun(states(0,0),private_body(0,0),a,propose(sim,a,t),coins(0,0)).1);
        joint::simulator_inputs(propose,fun,publish,states(x,y),states(0,0),sim,
            private_body(x,y),private_body(0,0),a,coins(x,y),coins(0,0),t);
    }
    all_groups(32,k,replies,g);
    if common(k,g) {
        if k<=2 {
            assert(groups(32,k,g)==32 && lows(256,k,g)==256);
        } else if k==3 {
            assert(groups(32,k,g)<=1 && lows(256,k,g)==256);
        } else {
            assert(groups(32,k,g)<=1 && lows(256,k,g)==1);
        }
    }
    assert(hits(32,k,replies)<=if k<=2{8192nat}else if k==3{256nat}else{1nat});
    assert forall|x:u8,y:u8| x<32 implies #[trigger] private_body(x,y).len()==third(x,y) by {
        crate::cuts::family(x,y);
    }
}
}
