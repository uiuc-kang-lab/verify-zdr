//! Bind both application flights on each relay to a common reached interleaving.
use super::*;
verus! {
pub open spec fn wire_width(link:r::Link,response:bool)->nat {
    match link {
        r::Link::Outer=>if response {16449} else {158},
        r::Link::Inner=>if response {50} else {1085},
    }
}
pub proof fn profile_width(link:r::Link,response:bool,offer:nat,m:Send,arm:bool,k:Table)
    requires m.valid(),m.original().len()+20==wire_width(link,response),
    ensures d::frame(Some(m),arm,k).unwrap().len()==wire_width(link,response),
        wire_width(link,response)==match link {
            r::Link::Outer=>io::widths(offer)[if response {5int}else{4int}],
            r::Link::Inner=>io::inner::route(offer)[if response {5int}else{4int}],
        },
{
    let q=m.query(arm);let value=t::table_reply(k,q,false);
    crate::wire_source::size_of_digits(value.1,16);
    let hdr=confined_boundary::offer::word_bytes((value.0.len()+16) as u32);
    assert(hdr.len()==4);
    if arm {} else if m.known() {}
}
pub open spec fn calls(link:r::Link,f:io::Flight)->Seq<r::Fragment> {
    (f.read+f.sent).map(|_:int,c:io::Call|r::fragment(link,c))
}
pub proof fn lane_prefix(link:r::Link,a:io::Flight,b:io::Flight,
                         m:Send,n:Send,arm:bool,keys:Pair,k:Seq<u8>,j:Seq<u8>)
    requires m.valid(),n.valid(),a.source==io::Endpoint::Caller,b.source==io::Endpoint::Guest,
        forall|c:u32| (#[trigger] (keys.0)(0,c))@==crate::blocks::real_block(k,0,c),
        forall|c:u32| (#[trigger] (keys.1)(0,c))@==crate::blocks::real_block(j,0,c),
        a.wire==confined_boundary::packet_game::packet_frame(crate::wire_source::seal(k,m.operand(arm))),
        b.wire==confined_boundary::packet_game::packet_frame(crate::wire_source::seal(j,n.operand(arm))),
        io::frame(a.wire,a.source,a.read,a.sent),io::frame(b.wire,b.source,b.read,b.sent),
        b.read.len()>0 ==> a.sent.len()==a.wire.len(),
    ensures ({
        let fs=(d::frame(Some(m),arm,keys.0),d::frame(Some(n),arm,keys.1));
        let actual=calls(link,a)+calls(link,b);
        &&& actual.len()<=events(link,fs).len()
        &&& actual==events(link,fs).take(actual.len() as int)
    }),
{
    reached(link,a,m,arm,keys.0,k);reached(link,b,n,arm,keys.1,j);
    d::issued_frame(m,arm,keys.0,k);d::issued_frame(n,arm,keys.1,j);
    r::capture(link,a);r::capture(link,b);
    let fs=(Some(a.wire),Some(b.wire));let actual=calls(link,a)+calls(link,b);
    assert forall|h:int|0<=h<actual.len() implies #[trigger] actual[h]==events(link,fs)[h] by {
        if h<calls(link,a).len() {assert(actual[h]==calls(link,a)[h]);}
        else {
            assert(b.read.len()>0);
            assert(a.sent.len()==a.wire.len() && a.read.len()==a.wire.len());
            assert(actual[h]==calls(link,b)[h-calls(link,a).len()]);
        }
    }
    assert(actual =~= events(link,fs).take(actual.len() as int));
}
pub proof fn extend(g:Seq<r::Link>,o:Seq<r::Fragment>,i:Seq<r::Fragment>,a:Seq<r::Fragment>,b:Seq<r::Fragment>)
    requires r::can_read(g,o,i),o.len()<=a.len(),i.len()<=b.len(),
        o==a.take(o.len() as int),i==b.take(i.len() as int),
    ensures r::merge(g,o,i)==r::merge(g,a,b),decreases g.len(),
{
    if g.len()>0 {
        match g[0] {
            r::Link::Outer=>{
                assert(o.skip(1) =~= a.skip(1).take(o.len()-1));
                extend(g.skip(1),o.skip(1),i,a.skip(1),b);
            },
            r::Link::Inner=>{
                assert(i.skip(1) =~= b.skip(1).take(i.len()-1));
                extend(g.skip(1),o,i.skip(1),a,b.skip(1));
            },
        }
    }
}
pub proof fn reached_joint(obs:Observer,outer:Frames,inner:Frames,o:Seq<r::Fragment>,i:Seq<r::Fragment>,cut:nat)
    requires ({
        let a=events(r::Link::Outer,outer);let b=events(r::Link::Inner,inner);
        let g=grants(obs.policy,seq![],a,b,obs.fuel);
        &&& o.len()<=a.len() && i.len()<=b.len()
        &&& o==a.take(o.len() as int) && i==b.take(i.len() as int)
        &&& cut<=g.len() && r::can_read(g.take(cut as int),o,i)
    }),
    ensures ({
        let a=events(r::Link::Outer,outer);let b=events(r::Link::Inner,inner);
        let g=grants(obs.policy,seq![],a,b,obs.fuel);
        &&& r::merge(g.take(cut as int),o,i)==r::merge(g,a,b).take(cut as int)
    }),
{
    let a=events(r::Link::Outer,outer);let b=events(r::Link::Inner,inner);
    let g=grants(obs.policy,seq![],a,b,obs.fuel);
    supported(obs.policy,seq![],a,b,obs.fuel);r::stopped(g,a,b,cut);
    extend(g.take(cut as int),o,i,a,b);
}
}
