//! A lossless encoding of the application-fragment rounds and addressed outputs.
use super::*;
use crate::host_counter_partition::submission as io;
use v3_packet::{private_fixed_relay as pi,relay_wire_release as pr};
verus! {
pub open spec fn tag(g:Tag)->pr::Tag {
    (match g.0 {relays::Link::Outer=>pr::Link::Outer,relays::Link::Inner=>pr::Link::Inner},
     match g.1 {io::Endpoint::Caller=>pi::Endpoint::Caller,io::Endpoint::Guest=>pi::Endpoint::Guest},
     match g.2 {io::Kind::Receive=>pi::Kind::Receive,io::Kind::Send=>pi::Kind::Send,io::Kind::Eof=>pi::Kind::Eof})
}
pub open spec fn native(g:pr::Tag)->Tag {
    (match g.0 {pr::Link::Outer=>relays::Link::Outer,pr::Link::Inner=>relays::Link::Inner},
     match g.1 {pi::Endpoint::Caller=>io::Endpoint::Caller,pi::Endpoint::Guest=>io::Endpoint::Guest},
     match g.2 {pi::Kind::Receive=>io::Kind::Receive,pi::Kind::Send=>io::Kind::Send,pi::Kind::Eof=>io::Kind::Eof})
}
pub open spec fn send(f:(Tag,Seq<u8>))->pr::Fragment {(tag(f.0),f.1)}
pub open spec fn receive(f:pr::Fragment)->(Tag,Seq<u8>) {(native(f.0),f.1)}
pub open spec fn encode(h:History)->View decreases h.len() {
    if h.len()==0 {transfer::View{application:seq![],extras:transfer::Extras{
        handshakes:seq![],flags:seq![],receipts:seq![],addressed:seq![],driver:seq![]}}}
    else {
        let old=encode(h.drop_last());let n=h.drop_last().len();let row=h.last();let p=row.public;
        let e=old.extras;
        transfer::View{application:old.application+p.fragments.map(|_:int,f:(Tag,Seq<u8>)|send(f)),
            extras:transfer::Extras{handshakes:seq![],
                flags:e.flags.push((n,p.guest.0.1,p.guest.0.2)),receipts:e.receipts.push((n,p.guest.1.is_some(),seq![])),
                addressed:e.addressed.push((n,row.private)),driver:e.driver.push((p.fragments.len(),row.signal))}}
    }
}
pub open spec fn decode(v:View)->History decreases v.extras.driver.len() {
    let e=v.extras;let n=e.driver.len();
    if n==0 || e.flags.len()!=n || e.receipts.len()!=n || e.addressed.len()!=n || e.driver.last().0>v.application.len() {seq![]}
    else {
        let (length,signal)=e.driver.last();let off=v.application.len()-length;
        let before=transfer::View{application:v.application.take(off),extras:transfer::Extras{
            handshakes:seq![],flags:e.flags.drop_last(),receipts:e.receipts.drop_last(),
            addressed:e.addressed.drop_last(),driver:e.driver.drop_last()}};
        let x=e.flags.last();
        decode(before).push(j::Round{signal,public:Wire{fragments:v.application.skip(off).map(|_:int,f:pr::Fragment|receive(f)),
            guest:((0,x.1,x.2),if e.receipts.last().1{Some(0)}else{None})},private:e.addressed.last().1})
    }
}
pub open spec fn bare(h:History)->bool {
    forall|i:int|0<=i<h.len() ==> (#[trigger] h[i]).public.guest.0.0==0 &&
        (h[i].public.guest.1.is_some() ==> h[i].public.guest.1==Some(0))
}
proof fn encoding(h:History)
    ensures encode(h).extras.driver.len()==h.len(),encode(h).extras.flags.len()==h.len(),
        encode(h).extras.receipts.len()==h.len(),encode(h).extras.addressed.len()==h.len(),
        encode(h).extras.handshakes.len()==0,
    decreases h.len(),
{if h.len()>0 {encoding(h.drop_last());}}
pub proof fn inverse(h:History)
    requires bare(h),ensures decode(encode(h))==h,decreases h.len(),
{
    if h.len()>0 {
        let tail=h.drop_last();let row=h.last();let z=tail.len();
        assert forall|i:int|0<=i<tail.len() implies (#[trigger] tail[i]).public.guest.0.0==0 &&
            (tail[i].public.guest.1.is_some() ==> tail[i].public.guest.1==Some(0)) by {assert(tail[i]==h[i]);}
        inverse(tail);encoding(tail);
        let pre=encode(tail);let now=encode(h);let s=row.public.fragments;
        let sent=s.map(|_:int,f:(Tag,Seq<u8>)|send(f));let off=pre.application.len() as int;
        assert(now.application.take(off) =~= pre.application);
        assert(now.application.skip(off) =~= sent);
        assert forall|i:int|0<=i<s.len() implies #[trigger] receive(sent[i])==s[i] by {
            let g=s[i].0;match g.0 {relays::Link::Outer=>{},relays::Link::Inner=>{}}
            match g.1 {io::Endpoint::Caller=>{},io::Endpoint::Guest=>{}}
            match g.2 {io::Kind::Receive=>{},io::Kind::Send=>{},io::Kind::Eof=>{}}
        }
        assert(sent.map(|_:int,f:pr::Fragment|receive(f)) =~= s);
        assert(row==h[z as int]);assert(tail.push(row) =~= h);
        assert(now.extras.flags.drop_last() =~= pre.extras.flags);
        assert(now.extras.receipts.drop_last() =~= pre.extras.receipts);
        assert(now.extras.addressed.drop_last() =~= pre.extras.addressed);
        assert(now.extras.driver.drop_last() =~= pre.extras.driver);
        assert(pre.extras.handshakes =~= Seq::empty());
    }
}
pub(super) proof fn protocol_rows<S,C,U,A>(world:j::World<S,C,rec::Released<Tag>,U,A>,env:j::Env<Wire<Tag>,U>,
    host:j::Host<Wire<Tag>,A>,s:S,h:History,tape:Seq<C>)
    requires bare(h),
    ensures bare(j::run(rec::protocol(world),env,host,s,h,tape)),decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let next=j::advance(rec::protocol(world),host,s,h,cmd,tape[0]);
        let more=h.push(next.1);
        assert forall|i:int|0<=i<more.len() implies (#[trigger] more[i]).public.guest.0.0==0 &&
            (more[i].public.guest.1.is_some() ==> more[i].public.guest.1==Some(0)) by {
            if i<h.len() {assert(more[i]==h[i]);}else{assert(more[i]==next.1);}
        }
        protocol_rows(world,env,host,next.0,more,tape.skip(1));
    }
}
pub open spec fn application()->Codec {Codec{encode:|h:History|encode(h),decode:|v:View|decode(v)}}
pub proof fn faithful<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>)
    ensures codec_loss(o,s,application())==0,
{
    hide(encode);hide(decode);hide(j::run);
    let z=|i:nat,j:nat|{
        let h=raw(o,s,(s.draw)(i,j));t::vote(decode(encode(h))!=h)
    };
    assert forall|i:nat,j:nat| #[trigger] z(i,j)==0 by {
        let init=(s.draw)(i,j);let h=raw(o,s,init);
        protocol_rows(s.world,pull_env(o.step,o.ledger,o.host,o.env),pull_host(o.step,o.ledger,o.host),
            init.0,seq![],init.1);
        inverse(h);
    }
    let k=application();
    assert(z =~= (|i:nat,j:nat|{let h=raw(o,s,(s.draw)(i,j));t::vote((k.decode)((k.encode)(h))!=h)}));
    assert(codec_loss(o,s,k)==split::mass(z));
    assert(z =~= (|_:nat,_:nat|0nat));
    let n=v3_packet::split_law::width();
    v3_packet::split_law::constant(n,0);
    assert((|_:nat|v3_packet::finite::sum(n,|_:nat|0nat)) =~= (|_:nat|0nat));
    assert(split::mass(z)==0) by {
        let g=|i:nat|v3_packet::finite::sum(n,|j:nat|z(i,j));
        assert forall|i:nat| #[trigger] g(i)==0 by {
            assert((|j:nat|z(i,j)) =~= (|_:nat|0nat));
        }
        assert(g =~= (|_:nat|0nat));
        assert(v3_packet::finite::sum(n,g)==n*0nat);
        assert(n*0nat==0) by(nonlinear_arith);
        let c=v3_packet::comparison::real_scale();
        assert(split::mass(z)==c*v3_packet::finite::sum(n,g));
        assert(c*0nat==0) by(nonlinear_arith);
    }
}
}
