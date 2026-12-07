//! Complete B between A's handshake and its environment-selected request.
use vstd::prelude::*;
use confined_boundary::effects;
use roster::{duplex as d,first,noise,odh_traffic as o,probability::Population,product::rows as r,
    second_mix as m,split_law as split,stopped as st,traffic,traffic_keys as k,two};
verus! {

pub open spec fn matches_body(s:roster::selected::Send,cap:u32,body:Seq<u8>)->bool {
    let record=confined_boundary::packet_game::request(roster::stock::zero_id(),body);
    &&& roster::stock::supported(roster::Direction::Initiator,cap) && body.len()<=cap
    &&& confined_boundary::records::inference_request_valid(body,16384,256)
    &&& s.valid() && !s.known()
    &&& s.operand(true).len()==cap+13
    &&& s.operand(true)[0]==0 && s.operand(true)[1]==0
    &&& 256*(s.operand(true)[2] as int)+s.operand(true)[3] as int==record.len()
    &&& forall|i:int|4+record.len()<=i<s.operand(true).len() ==> #[trigger] s.operand(true)[i]==0
    &&& s.operand(true).subrange(4,4+record.len() as int)==record
    &&& s.operand(false)==roster::stock::public_operand(roster::Direction::Initiator,cap)
}
pub fn prepare_body(cap:u32,body:&[u8])->(out:Option<roster::selected::Send>)
    requires roster::stock::supported(roster::Direction::Initiator,cap),
    ensures out.is_some()==(body.len()<=cap && confined_boundary::records::inference_request_valid(body@,16384,256)),
        out matches Some(s) ==> matches_body(s,cap,body@),
{
    if body.len()>cap as usize || confined_boundary::records::inference_tokens(body,16384,256).is_none() {return None;}
    let zero=[0u8;8];let mut record=vec![1u8];record.extend_from_slice(&zero);record.extend_from_slice(body);
    proof {
        assert(zero@ =~= roster::stock::zero_id());
        assert(record@ =~= confined_boundary::packet_game::request(roster::stock::zero_id(),body@));
    }
    let prepared=roster::selected::prepare(roster::Direction::Initiator,cap,&record,false);
    confined_boundary::composition::clear(&mut record);
    Some(prepared)
}
pub proof fn differing_inputs(left:roster::selected::Send,right:roster::selected::Send,cap:u32,x:Seq<u8>,y:Seq<u8>)
    requires x!=y,matches_body(left,cap,x),matches_body(right,cap,y),
    ensures left.operand(true)!=right.operand(true),left.operand(false)==right.operand(false),
{
    if left.operand(true)==right.operand(true) {
        let a=confined_boundary::packet_game::request(roster::stock::zero_id(),x);
        let b=confined_boundary::packet_game::request(roster::stock::zero_id(),y);
        assert(a.len()==b.len());assert(a==b);
        assert(a.skip(9) =~= x);assert(b.skip(9) =~= y);
    }
}
pub struct Schedule {
    pub launch:spec_fn(st::History)->two::Following,
    pub input:spec_fn(st::History,two::View)->Seq<u8>,
    pub application:spec_fn(st::History,Seq<u8>)->d::Context,
    pub vote:spec_fn(two::View,two::View)->bool,
}
pub struct Parked {pub history:st::History, pub keys:Option<(Seq<u8>,Seq<u8>)>}
pub open spec fn park<P:noise::Primitives>(a:two::Start,y:st::Policies,row:nat)->Parked {
    let i=r::context(a.law,row);let u=r::key(a.law,row);let n=a.law.setup(u).public().names;
    let v=first::honest(a.law,u);let p=y(i);let x=(a.callers)(i);let offer=st::offered(p,n.1);
    if !st::accept(p,n.1,offer) {Parked{history:offer,keys:None}} else {
        let one=o::packet::<P>(x,n,v.1);let first=st::first_read(p,offer,one);
        if first.first!=Some(effects::frame(one)){Parked{history:first,keys:None}}else{
            let z=o::flight::<P>(a.law.group,x,n,v.1);let pair=m::derive(m::mac::<P>(),v.0,z.input);
            let two=m::flight::<P>(z.public,z.prior,pair);let last=st::second_read(p,first,two);
            Parked{history:last,keys:if last.second==Some(effects::frame(two)){Some(split::derive(m::mac::<P>(),pair.0))}else{None}}
        }
    }
}
pub open spec fn middle<P:noise::Primitives>(b:Population,z:Schedule,h:st::History,j:nat,bit:bool)->two::View {
    let f=(z.launch)(h);two::project::<P>(two::start(b,f),f.policies,j,bit)
}
pub open spec fn resume(z:Schedule,a:Parked,b:two::View,bit:bool)->two::View {
    let traffic=match a.keys {
        None=>None,
        Some(keys)=>{
            let body=(z.input)(a.history,b); let ctx=(z.application)(a.history,body);
            let req=k::wire(ctx.0,bit,keys.0);Some((req,k::wire((ctx.1)(req),bit,keys.1)))
        }
    };
    two::View{history:a.history,traffic}
}
pub open spec fn run<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,i:nat,j:nat,l:bool,h:bool)->bool {
    let retained=park::<P>(a,p,i);let mid=middle::<P>(b,z,retained.history,j,h);
    (z.vote)(resume(z,retained,mid,l),mid)
}
pub open spec fn stock_operand(cap:u32,body:Seq<u8>)->Option<roster::selected::Send> {
    if exists|s:roster::selected::Send|matches_body(s,cap,body) {
        Some(choose|s:roster::selected::Send|matches_body(s,cap,body))
    } else {None}
}
pub open spec fn stock_schedule(z:Schedule,cap:u32)->Schedule {
    Schedule{application:|h:st::History,body:Seq<u8>|{
        let ctx=(z.application)(h,body);(stock_operand(cap,body),ctx.1,ctx.2)
    },..z}
}
pub proof fn actual_request(z:Schedule,cap:u32,a:Parked,mid:two::View,s:roster::selected::Send,bit:bool)
    requires a.keys.is_some(),matches_body(s,cap,(z.input)(a.history,mid)),
    ensures resume(stock_schedule(z,cap),a,mid,bit).traffic.unwrap().0==k::wire(Some(s),bit,a.keys.unwrap().0),
{
    let body=(z.input)(a.history,mid);let other=stock_operand(cap,body).unwrap();
    assert(stock_operand(cap,body).is_some());
    assert(matches_body(other,cap,body));
    let record=confined_boundary::packet_game::request(roster::stock::zero_id(),body);
    assert forall|i:int|0<=i<s.operand(true).len() implies s.operand(true)[i]==#[trigger] other.operand(true)[i] by {
        if 4<=i<4+record.len() {
            assert(s.operand(true).subrange(4,4+record.len() as int)[i-4]==s.operand(true)[i]);
            assert(other.operand(true).subrange(4,4+record.len() as int)[i-4]==other.operand(true)[i]);
        }
    }
    assert(s.operand(bit) =~= other.operand(bit));
}
// This tester fixes only B's independently sampled row. Its simulated B chooses
// its caller after observing A's handshake. The request may depend on B's reply.
pub open spec fn left_policy<P:noise::Primitives>(p:st::Policies,b:Population,z:Schedule,j:nat)->st::Policies {
    |i:nat|st::Policy{application:|h:st::History|{
        let mid=middle::<P>(b,z,h,j,false);(z.application)(h,(z.input)(h,mid))
    },..p(i)}
}
pub open spec fn left_vote<P:noise::Primitives>(b:Population,z:Schedule,j:nat)->two::Observe {
    |v:two::View|(z.vote)(v,middle::<P>(b,z,v.history,j,false))
}
pub open spec fn right_vote(z:Schedule,a:Parked)->two::Observe {
    |mid:two::View|(z.vote)(resume(z,a,mid,true),mid)
}
pub proof fn left_view<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,i:nat,j:nat,bit:bool)
    ensures ({let x=park::<P>(a,p,i);let y=middle::<P>(b,z,x.history,j,false);
        two::project::<P>(a,left_policy::<P>(p,b,z,j),i,bit)==resume(z,x,y,bit)}),
{
    hide(middle);hide(k::wire);hide(split::derive);hide(m::derive);hide(o::flight);
    let c=r::context(a.law,i);let u=r::key(a.law,i);let n=a.law.setup(u).public().names;
    let v=first::honest(a.law,u);let caller=(a.callers)(c);let s=p(c);let left=left_policy::<P>(p,b,z,j)(c);
    let h=st::offered(s,n.1);assert(st::offered(left,n.1)==h);
    if st::accept(s,n.1,h) {
        let one=o::packet::<P>(caller,n,v.1);let first=st::first_read(s,h,one);
        assert(st::first_read(left,h,one)==first);
        if first.first==Some(effects::frame(one)) {
            let z0=o::flight::<P>(a.law.group,caller,n,v.1);let keys=m::derive(m::mac::<P>(),v.0,z0.input);
            let two=m::flight::<P>(z0.public,z0.prior,keys);let last=st::second_read(s,first,two);
            assert(st::second_read(left,first,two)==last);
        }
    }
}
pub proof fn left_run<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,i:nat,j:nat,bit:bool)
    ensures run::<P>(a,b,p,z,i,j,bit,false)==r::run::<P>(a.law,a.callers,
        two::observing(left_policy::<P>(p,b,z,j),left_vote::<P>(b,z,j)),i,bit),
{
    left_view::<P>(a,b,p,z,i,j,bit);
    two::captured::<P>(a,left_policy::<P>(p,b,z,j),i,bit,left_vote::<P>(b,z,j));
}
pub proof fn right_run<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,i:nat,j:nat,bit:bool)
    ensures ({let x=park::<P>(a,p,i);let f=(z.launch)(x.history);
        run::<P>(a,b,p,z,i,j,true,bit)==r::run::<P>(b,f.callers,two::observing(f.policies,right_vote(z,x)),j,bit)}),
{
    let x=park::<P>(a,p,i);let f=(z.launch)(x.history);
    two::captured::<P>(two::start(b,f),f.policies,j,bit,right_vote(z,x));
}
pub open spec fn left_test<P:noise::Primitives>(b:Population,p:st::Policies,z:Schedule,j:nat)->st::Policies {
    two::observing(left_policy::<P>(p,b,z,j),left_vote::<P>(b,z,j))
}
pub open spec fn right_start<P:noise::Primitives>(a:two::Start,p:st::Policies,z:Schedule,i:nat)->two::Following {
    let x=park::<P>(a,p,i);let f=(z.launch)(x.history);
    two::Following{callers:f.callers,policies:two::observing(f.policies,right_vote(z,x))}
}
pub open spec fn passed<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,i:nat,j:nat,l:bool,h:bool)->nat {
    if run::<P>(a,b,p,z,i,j,l,h){1nat}else{0nat}
}
pub open spec fn trials<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule,l:bool,h:bool)->nat {
    r::sum(a.law,|i:nat|r::sum(b,|j:nat|passed::<P>(a,b,p,z,i,j,l,h)))
}
pub proof fn comparison<P:noise::Primitives>(a:two::Start,b:Population,p:st::Policies,z:Schedule)
    requires forall|j:nat| j<r::size(b) ==> two::valid::<P>(a,#[trigger] left_test::<P>(b,p,z,j)),
        forall|i:nat| i<r::size(a.law) ==> {let f=#[trigger] right_start::<P>(a,p,z,i);
            two::valid::<P>(two::start(b,f),f.policies)},
    ensures ({
        let left=r::sum(b,|j:nat|two::fee::<P>(a,left_test::<P>(b,p,z,j)));
        let right=r::sum(a.law,|i:nat|{let f=right_start::<P>(a,p,z,i);two::fee::<P>(two::start(b,f),f.policies)});
        traffic::dist(two::scale()*trials::<P>(a,b,p,z,false,false),
            two::scale()*trials::<P>(a,b,p,z,true,true))<=left+right
    }),
{
    hide(run);hide(park);hide(two::fee);hide(two::scale);hide(two::valid);hide(r::run);hide(r::sum);
    let bit=|i:nat,j:nat,l:bool,h:bool|if run::<P>(a,b,p,z,i,j,l,h){1nat}else{0nat};
    let col=|j:nat,l:bool|r::sum(a.law,|i:nat|bit(i,j,l,false));
    let row=|i:nat,h:bool|r::sum(b,|j:nat|bit(i,j,true,h));
    let fl=|j:nat|two::fee::<P>(a,left_test::<P>(b,p,z,j));
    let fr=|i:nat|{let f=right_start::<P>(a,p,z,i);two::fee::<P>(two::start(b,f),f.policies)};
    assert forall|j:nat|j<r::size(b) implies traffic::dist(two::scale()*col(j,false),two::scale()*col(j,true))<=#[trigger] fl(j) by {
        let t=left_test::<P>(b,p,z,j);
        assert forall|l:bool|#[trigger] col(j,l)==r::sum(a.law,|i:nat|if r::run::<P>(a.law,a.callers,t,i,l){1nat}else{0nat}) by {
            assert((|i:nat|bit(i,j,l,false)) =~= (|i:nat|if r::run::<P>(a.law,a.callers,t,i,l){1nat}else{0nat})) by {
                assert forall|i:nat|#[trigger] bit(i,j,l,false)==(if r::run::<P>(a.law,a.callers,t,i,l){1nat}else{0nat})
                    by {left_run::<P>(a,b,p,z,i,j,l);}
            }
        }
        two::single::<P>(a,t);
    }
    assert forall|i:nat|i<r::size(a.law) implies traffic::dist(two::scale()*row(i,false),two::scale()*row(i,true))<=#[trigger] fr(i) by {
        let f=right_start::<P>(a,p,z,i);
        assert forall|h:bool|#[trigger] row(i,h)==r::sum(b,|j:nat|if r::run::<P>(b,f.callers,f.policies,j,h){1nat}else{0nat}) by {
            assert((|j:nat|bit(i,j,true,h)) =~= (|j:nat|if r::run::<P>(b,f.callers,f.policies,j,h){1nat}else{0nat})) by {
                assert forall|j:nat|#[trigger] bit(i,j,true,h)==(if r::run::<P>(b,f.callers,f.policies,j,h){1nat}else{0nat})
                    by {right_run::<P>(a,b,p,z,i,j,h);}
            }
        }
        two::single::<P>(two::start(b,f),f.policies);
    }
    let scale=two::scale();
    r::collect(b,|j:nat|col(j,false),|j:nat|col(j,true),fl,scale);
    r::collect(a.law,|i:nat|row(i,false),|i:nat|row(i,true),fr,scale);
    assert forall|l:bool|#[trigger] trials::<P>(a,b,p,z,l,false)==r::sum(b,|j:nat|col(j,l)) by {
        let f=|i:nat,j:nat|bit(i,j,l,false);
        r::swap(a.law,b,f);
        let orig=|i:nat|r::sum(b,|j:nat|passed::<P>(a,b,p,z,i,j,l,false));
        assert(orig =~= (|i:nat|r::sum(b,|j:nat|f(i,j)))) by {
            assert forall|i:nat|#[trigger] orig(i)==r::sum(b,|j:nat|f(i,j)) by {
                assert((|j:nat|passed::<P>(a,b,p,z,i,j,l,false)) =~= (|j:nat|f(i,j)));
            }
        }
        assert((|j:nat|col(j,l)) =~= (|j:nat|r::sum(a.law,|i:nat|f(i,j)))) by {
            assert forall|j:nat|#[trigger] col(j,l)==r::sum(a.law,|i:nat|f(i,j)) by {
                assert((|i:nat|bit(i,j,l,false)) =~= (|i:nat|f(i,j)));
            }
        }
    }
    assert forall|h:bool|#[trigger] trials::<P>(a,b,p,z,true,h)==r::sum(a.law,|i:nat|row(i,h)) by {
        let orig=|i:nat|r::sum(b,|j:nat|passed::<P>(a,b,p,z,i,j,true,h));
        assert(orig =~= (|i:nat|row(i,h))) by {
            assert forall|i:nat|#[trigger] orig(i)==row(i,h) by {
                assert((|j:nat|passed::<P>(a,b,p,z,i,j,true,h)) =~= (|j:nat|bit(i,j,true,h)));
            }
        }
    }
    assert(traffic::dist(scale*trials::<P>(a,b,p,z,false,false),scale*trials::<P>(a,b,p,z,true,false))<=r::sum(b,fl));
    assert(traffic::dist(scale*trials::<P>(a,b,p,z,true,false),scale*trials::<P>(a,b,p,z,true,true))<=r::sum(a.law,fr));
}
}
