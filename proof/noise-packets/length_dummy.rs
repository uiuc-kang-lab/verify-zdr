//! Equal-length application records for an honest private traffic simulation.
use vstd::prelude::*;
use confined_boundary::{composition::{Failure,Transport},noise_nk::{Channel,Primitives},offer};
#[cfg(verus_keep_ghost)]
use confined_boundary::{effects::Hash,transcript::PublicReport,freshness::Nonces,packet_game as packet,records,finite_oracle::{self as law,Law},
    receipt_channel_hybrid as wire};

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Role {Request,Response}
pub open spec fn byte(r:Role,j:int)->u8 {
    match r {
        Role::Request=>if j==0 {1} else if j<9 {0} else if j==9 {90} else if j==10 {78}
            else if j==11 {82} else if j==12 {49} else if j<16 {0} else if j==16 {1} else {32},
        Role::Response=>if j==0 {2} else if j<10 {0} else {32},
    }
}
pub open spec fn dummy(r:Role,n:nat)->Seq<u8> {Seq::new(n,|j:int| byte(r,j))}
pub open spec fn synthetic_id()->Seq<u8> {seq![0u8,0,0,0,0,0,0,0]}
// Instantiates both Zero(dummy_direction(Zero(m)))=Zero(m) reductions used
// in the computational proof. The public dummy functions ignore input contents.
pub proof fn length_equation(r:Role,m:Seq<u8>)
    ensures packet::zero(dummy(r,packet::zero(m).len()))==packet::zero(m),
        dummy(r,packet::zero(m).len())==dummy(r,m.len()),
{
    packet::zero_lengths(dummy(r,packet::zero(m).len()),m);
}
pub proof fn envelopes(n:nat,maximum:usize)
    ensures 9<=n<=9+maximum ==> records::request_valid(dummy(Role::Request,n),maximum)
        && dummy(Role::Request,n).subrange(1,9)==synthetic_id(),
        17<=n<=17+maximum ==> records::inference_request_valid(dummy(Role::Request,n).skip(9),maximum,1)
            && forall|i:int| 17<=i<n ==> #[trigger] dummy(Role::Request,n)[i]==32,
        10<=n<=10+maximum ==> records::response_valid(dummy(Role::Response,n),synthetic_id(),maximum)
            && dummy(Role::Response,n)[9]==0,
{
    if n>=9 {assert(dummy(Role::Request,n).subrange(1,9) =~= synthetic_id());}
    if n>=10 {
        assert forall|j:int| 0<=j<8 implies #[trigger] dummy(Role::Response,n)[j+1]==synthetic_id()[j] by {
            assert(j==0 || j==1 || j==2 || j==3 || j==4 || j==5 || j==6 || j==7);
        }
    }
}
/// A client that retains a distinct real request ID rejects the synthetic
/// response even when lengths coincide. Its abort must be jointly modeled.
pub proof fn retained_id(n:nat,expected:Seq<u8>,maximum:usize)
    requires n>=10,expected.len()==8,expected!=synthetic_id(),
    ensures !records::response_valid(dummy(Role::Response,n),expected,maximum),
{
    if records::response_valid(dummy(Role::Response,n),expected,maximum) {
        assert(expected =~= synthetic_id()) by {
            assert forall|j:int| 0<=j<8 implies #[trigger] expected[j]==synthetic_id()[j] by {
                assert(dummy(Role::Response,n)[j+1]==expected[j]);
                assert(j==0 || j==1 || j==2 || j==3 || j==4 || j==5 || j==6 || j==7);
            }
        }
    }
}
pub fn from_length(role:Role,n:usize)->(v:Vec<u8>)
    ensures v@==dummy(role,n as nat),
{
    let mut out=Vec::new();
    while out.len()<n
        invariant out.len()<=n,forall|i:int| 0<=i<out.len() ==> #[trigger] out@[i]==byte(role,i),
        decreases n-out.len(),
    {
        let i=out.len();
        let b=match role {
            Role::Request=>match i {0=>1,1..=8=>0,9=>90,10=>78,11=>82,12=>49,13..=15=>0,16=>1,_=>32},
            Role::Response=>match i {0=>2,1..=9=>0,_=>32},
        };
        out.push(b);
    }
    assert(out@ =~= dummy(role,n as nat));
    out
}

pub fn send<P:Primitives>(role:Role,channel:&mut Channel<P>,cipher_len:usize,out:&mut[u8])->(result:Result<usize,Failure>)
    requires 16<=cipher_len<=65535,old(out).len()>=4+cipher_len,
    ensures (result is Ok)==(!old(channel).send_used() && !old(channel).failed()),
        final(channel).send_used(),final(channel).seal_calls()==old(channel).seal_calls()+1,
        final(channel).session()==old(channel).session(),final(channel).endpoint()==old(channel).endpoint(),
        final(channel).transcript()==old(channel).transcript(),final(channel).received()==old(channel).received(),
        final(out)@.skip(4+cipher_len as int)==old(out)@.skip(4+cipher_len as int),
        match result {
            Ok(n)=>({
                let plain=dummy(role,(cipher_len-16) as nat);
                let cipher=P::seal_model(old(channel).send_key(),0,Seq::empty(),plain);
                &&& n==4+cipher_len && cipher.len()==cipher_len
                &&& final(out)@.take(n as int)==packet::packet_frame(cipher)
                &&& final(channel).sent()==old(channel).sent().push(plain)
            }),
            Err(_)=>final(out)@==old(out)@ && final(channel).failed() && final(channel).sent()==old(channel).sent(),
        },
{
    let plain=from_length(role,cipher_len-16);
    let end=4+cipher_len;
    let sent=channel.seal_once(&plain,&mut out[4..end]);
    match sent {
        Err(e)=>{assert(out@ =~= old(out)@);Err(e)}
        Ok(n)=>{
            proof {
                assert(n==cipher_len);
                assert(out@.subrange(4,end as int).take(n as int) =~= out@.subrange(4,end as int));
                old(channel).packet_operations(out@.subrange(4,end as int),plain@);
                assert(out@.subrange(4,end as int)==P::seal_model(old(channel).send_key(),0,Seq::empty(),plain@));
            }
            let ghost before=out@;
            offer::write_word(out,0,n as u32);
            proof {
                assert(offer::word_bytes(n as u32) =~= out@.take(4));
                assert(out@.subrange(4,end as int) =~= before.subrange(4,end as int));
                assert(out@.take(end as int) =~= offer::word_bytes(n as u32)+before.subrange(4,end as int));
                assert(out@.skip(end as int) =~= old(out)@.skip(end as int));
            }
            Ok(end)
        }
    }
}

pub enum SourceCommand { Private(Role,Seq<u8>), Known(Role,Seq<u8>), Public(Seq<u8>) }
pub enum LengthCommand { Private(Role,nat), Known(Role,Seq<u8>), Public(Seq<u8>) }
pub enum WireCommand { Send(Role,Seq<u8>), Public(Seq<u8>) }
pub open spec fn admit(cmd:SourceCommand)->LengthCommand {
    match cmd {SourceCommand::Private(r,m)=>LengthCommand::Private(r,m.len()),
        SourceCommand::Known(r,m)=>LengthCommand::Known(r,m),SourceCommand::Public(p)=>LengthCommand::Public(p)}
}
pub open spec fn prepare(cmd:LengthCommand)->WireCommand {
    match cmd {LengthCommand::Private(r,n)=>WireCommand::Send(r,dummy(r,n)),
        LengthCommand::Known(r,m)=>WireCommand::Send(r,m),LengthCommand::Public(p)=>WireCommand::Public(p)}
}
pub open spec fn cv(cmd:SourceCommand,real_arm:bool)->WireCommand {
    match cmd {SourceCommand::Private(r,m)=>WireCommand::Send(r,if real_arm {m} else {dummy(r,packet::zero(m).len())}),
        SourceCommand::Known(r,m)=>WireCommand::Send(r,m),SourceCommand::Public(p)=>WireCommand::Public(p)}
}
/// Both record modes admit exactly the same message-length comparisons on
/// either side of the game's nonce-zero guard.
pub proof fn prepare_guard(role:Role,m:Seq<u8>,known:bool,counter:u64)
    ensures (counter==0 && packet::zero(m)==packet::zero(if known {m} else {dummy(role,packet::zero(m).len())}))==(counter==0),
{
    length_equation(role,m);
}
/// Both arms are reachable and differ on valid, equal-length inputs in
/// each direction, while an explicitly public value passes through in both.
pub proof fn nontrivial_arms()
    ensures ({
        let req=dummy(Role::Request,18).update(17,88u8);
        let resp=dummy(Role::Response,11).update(10,88u8);
        &&& records::request_valid(req,9) && records::inference_request_valid(req.skip(9),1,1)
        &&& records::response_valid(resp,synthetic_id(),1)
        &&& cv(SourceCommand::Private(Role::Request,req),true)!=cv(SourceCommand::Private(Role::Request,req),false)
        &&& cv(SourceCommand::Private(Role::Response,resp),true)!=cv(SourceCommand::Private(Role::Response,resp),false)
        &&& cv(SourceCommand::Known(Role::Response,resp),true)==cv(SourceCommand::Known(Role::Response,resp),false)
    }),
{
    envelopes(11,1);envelopes(18,1);
    let req=dummy(Role::Request,18).update(17,88u8);
    let resp=dummy(Role::Response,11).update(10,88u8);
    assert(req[17]!=dummy(Role::Request,18)[17]);
    assert(resp[10]!=dummy(Role::Response,11)[10]);
}
pub proof fn dummy_arm(xs:Seq<SourceCommand>,ys:Seq<SourceCommand>)
    requires xs.map_values(|c:SourceCommand| admit(c))==ys.map_values(|c:SourceCommand| admit(c)),
    ensures xs.map_values(|c:SourceCommand| cv(c,false))==
        xs.map_values(|c:SourceCommand| admit(c)).map_values(|l:LengthCommand| prepare(l)),
        xs.map_values(|c:SourceCommand| cv(c,false))==ys.map_values(|c:SourceCommand| cv(c,false)),
{
    assert forall|c:SourceCommand| #[trigger] cv(c,false)==prepare(admit(c)) by {
        if let SourceCommand::Private(r,m)=c {length_equation(r,m);}
    }
    assert(xs.map_values(|c:SourceCommand| cv(c,false)) =~=
        xs.map_values(|c:SourceCommand| admit(c)).map_values(|l:LengthCommand| prepare(l)));
    assert(xs.map_values(|c:SourceCommand| cv(c,false)) =~= ys.map_values(|c:SourceCommand| cv(c,false)));
}
// Joint public views include adversary-visible ordering, aborts and side
// observations; an arm couples these to that arm's full computational game.
pub struct PublicView<E,L> {pub wire:Seq<E>,pub side:L}
/// An observer can choose how much of the public tape to read after seeing
/// the released frames and the supplied public annotations (including an abort).
pub open spec fn prefix<D:Hash,L>(xs:Seq<packet::Export>,side:L,
    read_cut:spec_fn(Seq<u8>,L)->nat)->PublicView<u8,L>
{
    let all=packet::frames::<D>(xs);
    let wanted=read_cut(all,side);
    let cut=if wanted<all.len() {wanted} else {all.len()};
    PublicView{wire:all.take(cut as int),side}
}
pub proof fn source_prefix<D:Hash,L>(xs:Seq<packet::Export>,side:L,
    read_cut:spec_fn(Seq<u8>,L)->nat,observe:spec_fn(PublicView<u8,L>)->bool)
    ensures ({
        let all=packet::frames::<D>(xs);
        let wanted=read_cut(all,side);
        let cut=if wanted<all.len() {wanted} else {all.len()};
        let report=PublicReport{items:packet::projected(xs),accepted:cut};
        observe(prefix::<D,L>(xs,side,read_cut))==observe(PublicView{wire:report.writes::<D>(),side})
    }),
{
    let all=packet::frames::<D>(xs);
    let wanted=read_cut(all,side);
    packet::export_report::<D>(xs,if wanted<all.len() {wanted} else {all.len()});
}
pub struct Visit<E,L> {pub deployed:PublicView<E,L>,pub game:PublicView<E,L>}
pub open spec fn mis<E,L>(rows:Law<Visit<E,L>>)->nat {
    law::expectation(rows,|x:Visit<E,L>| if x.deployed==x.game {0nat} else {1nat})
}
pub open spec fn tested<E,L>(rows:Law<Visit<E,L>>,d:spec_fn(PublicView<E,L>)->bool,deployment:bool)->nat {
    law::expectation(rows,|x:Visit<E,L>| if d(if deployment {x.deployed} else {x.game}) {1nat} else {0nat})
}
pub proof fn arm<E,L>(rows:Law<Visit<E,L>>,d:spec_fn(PublicView<E,L>)->bool)
    ensures wire::gap(tested(rows,d,true),tested(rows,d,false))<=mis(rows),
    decreases rows.len(),
{
    if rows.len()>0 {arm(rows.drop_last(),d);}
}
pub proof fn pass_bound<E,L>(rows:Law<Visit<E,L>>,d:spec_fn(PublicView<E,L>)->bool)
    ensures tested(rows,d,false)<=law::weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {pass_bound(rows.drop_last(),d);}
}
pub proof fn computational_hop<E,L>(left:Law<Visit<E,L>>,right:Law<Visit<E,L>>,
    d:spec_fn(PublicView<E,L>)->bool,eps:nat)
    requires law::weight(left)==law::weight(right),
        ({
            let w=law::weight(left);let x=tested(left,d,false);let y=tested(right,d,false);
            wire::guess(x,y,w)<=wire::guess(y,x,w)+2*eps &&
                wire::guess(y,x,w)<=wire::guess(x,y,w)+2*eps
        }),
    ensures wire::gap(tested(left,d,true),tested(right,d,true))<=mis(left)+eps+mis(right),
{
    arm(left,d);arm(right,d);pass_bound(left,d);pass_bound(right,d);
}
// Equal ciphertext marginals and equal abort marginals allow perfect joint
// distinction. The two rows in each finite experiment have equal weight.
pub proof fn marginal_counterexample()
    ensures ({
        let a=seq![((false,false),1nat),((true,true),1nat)];
        let b=seq![((false,true),1nat),((true,false),1nat)];
        &&& law::weight(a)==2 && law::weight(b)==2
        &&& wire::wins(a,|p:(bool,bool)| p.0)==wire::wins(b,|p:(bool,bool)| p.0)==1
        &&& wire::wins(a,|p:(bool,bool)| p.1)==wire::wins(b,|p:(bool,bool)| p.1)==1
        &&& wire::wins(a,|p:(bool,bool)| p.0==p.1)==2 && wire::wins(b,|p:(bool,bool)| p.0==p.1)==0
    }),
{
    let a=seq![((false,false),1nat),((true,true),1nat)];
    let b=seq![((false,true),1nat),((true,false),1nat)];
    assert(a.drop_last() =~= seq![((false,false),1nat)]);
    assert(b.drop_last() =~= seq![((false,true),1nat)]);
    assert(a.drop_last().drop_last() =~= Seq::empty());
    assert(b.drop_last().drop_last() =~= Seq::empty());
    reveal_with_fuel(law::weight,3);reveal_with_fuel(law::expectation,3);
}
}
