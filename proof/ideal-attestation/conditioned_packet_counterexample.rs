pub mod correlation_example {
use super::*;
use packet_reduction::{product,Seed};
verus! {
pub open spec fn seed(b:bool)->Seed<bool>{Seed{inner:b,words:seq![0u64]}}
pub open spec fn actual()->Law<(bool,Seed<bool>)>{seq![((false,seed(false)),2nat),((true,seed(true)),2nat)]}
pub open spec fn independent()->Law<(bool,Seed<bool>)>{product(seq![(false,1nat),(true,1nat)],seq![(seed(false),1nat),(seed(true),1nat)])}
proof fn two<X>(x:X,a:nat,y:X,b:nat,f:spec_fn(X)->nat)
    ensures expectation(seq![(x,a),(y,b)],f)==a*f(x)+b*f(y),
        weight(seq![(x,a),(y,b)])==a+b,
{
    let row=seq![(x,a),(y,b)];let p=seq![(x,a)];
    assert(row.drop_last() =~=p);assert(p.drop_last().len()==0);
    assert(row.last()==(y,b) && p.last()==(x,a));
    reveal_with_fuel(expectation,3);reveal_with_fuel(weight,3);
}
proof fn evaluate(f:spec_fn((bool,Seed<bool>))->nat)
    ensures expectation(actual(),f)==2*f((false,seed(false)))+2*f((true,seed(true))),
        expectation(independent(),f)==f((false,seed(false)))+f((false,seed(true)))+f((true,seed(false)))+f((true,seed(true))),
{
    let l=seq![(false,1nat),(true,1nat)];let g=seq![(seed(false),1nat),(seed(true),1nat)];
    let both=|x:bool|expectation(g,|y:Seed<bool>|f((x,y)));
    packet_reduction::separate(l,g,f);two(false,1,true,1,both);
    two(seed(false),1,seed(true),1,|y:Seed<bool>|f((false,y)));
    two(seed(false),1,seed(true),1,|y:Seed<bool>|f((true,y)));
    two((false,seed(false)),2,(true,seed(true)),2,f);
}
pub proof fn marginals()
    ensures ({
        let p=|x:(bool,Seed<bool>)|if x.0 {1nat}else{0nat};
        let s=|x:(bool,Seed<bool>)|if x.1.inner {1nat}else{0nat};
        let equal=|x:(bool,Seed<bool>)|if x.0==x.1.inner {1nat}else{0nat};
        &&& weight(actual())==4 && weight(independent())==4
        &&& expectation(actual(),p)==2 && expectation(independent(),p)==2
        &&& expectation(actual(),s)==2 && expectation(independent(),s)==2
        &&& expectation(actual(),equal)==4 && expectation(independent(),equal)==2
    }),
{
    let left=|x:(bool,Seed<bool>)|if x.0{1nat}else{0nat};
    let right=|x:(bool,Seed<bool>)|if x.1.inner{1nat}else{0nat};
    let eq=|x:(bool,Seed<bool>)|if x.0==x.1.inner{1nat}else{0nat};
    let one=|_:(bool,Seed<bool>)|1nat;
    evaluate(left);evaluate(right);evaluate(eq);evaluate(one);
    finite_oracle::constant(independent(),one,1);finite_oracle::constant(actual(),one,1);
}
// All public histories are identical. Selecting only equal joint outcomes
// nevertheless changes the challenger's key law.
pub proof fn hidden_survival()
    ensures ({
        let rs:Law<device_prefix::Row<bool,u8>>=seq![(((false,7u8),(false,7u8)),1nat),(((true,7u8),(false,7u8)),1nat)];
        let public=|r:device_prefix::Row<bool,u8>|if r.0.1==r.1.1 {1nat}else{0nat};
        let kept=|r:device_prefix::Row<bool,u8>|if r.0==r.1 {1nat}else{0nat};
        let key=|r:device_prefix::Row<bool,u8>|if r.0.0 {1nat}else{0nat};
        let retained_key=|r:device_prefix::Row<bool,u8>|if r.0==r.1 && r.0.0 {1nat}else{0nat};
        &&& weight(rs)==2 && expectation(rs,public)==2 && expectation(rs,kept)==1
        &&& expectation(rs,key)==1 && expectation(rs,retained_key)==0
    }),
{
    let rs:Law<device_prefix::Row<bool,u8>>=seq![(((false,7u8),(false,7u8)),1nat),(((true,7u8),(false,7u8)),1nat)];
    let e=((false,7u8),(false,7u8));let u=((true,7u8),(false,7u8));
    two(e,1,u,1,|r:device_prefix::Row<bool,u8>|if r.0.1==r.1.1 {1nat}else{0nat});
    two(e,1,u,1,|r:device_prefix::Row<bool,u8>|if r.0==r.1 {1nat}else{0nat});
    two(e,1,u,1,|r:device_prefix::Row<bool,u8>|if r.0.0 {1nat}else{0nat});
    two(e,1,u,1,|r:device_prefix::Row<bool,u8>|if r.0==r.1 && r.0.0 {1nat}else{0nat});
}

}
}
