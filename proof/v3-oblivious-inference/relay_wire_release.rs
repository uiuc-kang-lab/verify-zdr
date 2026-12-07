//! Reconstruct the public inner and outer relay byte events from released prefixes.
use crate::host_counter_partition::submission as io;
use super::reconstruction::Released;
use vstd::prelude::*;
verus! {
pub enum Link { Outer, Inner }
pub type Tag=(Link,io::Endpoint,io::Kind);
pub type Fragment=(Tag,Seq<u8>);
pub open spec fn fragment(link:Link,c:io::Call)->Fragment {((link,c.side,c.kind),c.bytes)}
pub open spec fn bytes(link:Link,source:io::Endpoint,seen:Seq<u8>,sent:nat)->Seq<Fragment> {
    Seq::new(seen.len(),|i:int|((link,source,io::Kind::Receive),seq![seen[i]]))+
    Seq::new(sent,|i:int|((link,io::flip(source),io::Kind::Send),seq![seen[i]]))
}
pub proof fn capture(link:Link,f:io::Flight)
    requires io::frame(f.wire,f.source,f.read,f.sent),
    ensures f.sent.len()<=f.read.len()<=f.wire.len(),
        (f.read+f.sent).map(|_:int,c:io::Call|fragment(link,c))==
            bytes(link,f.source,f.wire.take(f.read.len() as int),f.sent.len()),
{
    io::unit(f.wire,0,f.source,io::Kind::Receive,f.read);
    io::unit(f.wire,0,io::flip(f.source),io::Kind::Send,f.sent);
    let seen=f.wire.take(f.read.len() as int);
    let visible=(f.read+f.sent).map(|_:int,c:io::Call|fragment(link,c));
    let model=bytes(link,f.source,seen,f.sent.len());
    assert forall|i:int| 0<=i<visible.len() implies #[trigger] visible[i]==model[i] by {
        if i<f.read.len() {
            assert((f.read+f.sent)[i]==f.read[i]);
            assert(f.read[i].bytes =~= seq![seen[i]]);
        } else {
            let j=i-f.read.len();assert((f.read+f.sent)[i]==f.sent[j]);
            assert(f.sent[j].bytes =~= seq![seen[j]]);
        }
    }
    assert(visible =~= model);
}
// Each grant selects the next released byte on one of the two links. Later
// bytes, frame tails and later grants never enter the reconstructed prefix.
pub open spec fn can_read(grants:Seq<Link>,outer:Seq<Fragment>,inner:Seq<Fragment>)->bool decreases grants.len() {
    grants.len()==0 || match grants[0] {
        Link::Outer=>outer.len()>0 && can_read(grants.skip(1),outer.skip(1),inner),
        Link::Inner=>inner.len()>0 && can_read(grants.skip(1),outer,inner.skip(1)),
    }
}
pub open spec fn merge(grants:Seq<Link>,outer:Seq<Fragment>,inner:Seq<Fragment>)->Seq<Fragment> decreases grants.len() {
    if grants.len()==0 {seq![]} else {match grants[0] {
        Link::Outer=>seq![outer[0]]+merge(grants.skip(1),outer.skip(1),inner),
        Link::Inner=>seq![inner[0]]+merge(grants.skip(1),outer,inner.skip(1)),
    }}
}
pub proof fn stopped(grants:Seq<Link>,outer:Seq<Fragment>,inner:Seq<Fragment>,cut:nat)
    requires cut<=grants.len(),can_read(grants,outer,inner),
    ensures merge(grants,outer,inner).len()==grants.len(),
        can_read(grants.take(cut as int),outer,inner),
        merge(grants,outer,inner).take(cut as int)==merge(grants.take(cut as int),outer,inner),
    decreases grants.len(),
{
    if grants.len()>0 {
        let k=if cut>0 {(cut-1) as nat} else {0nat};
        match grants[0] {
            Link::Outer=>stopped(grants.skip(1),outer.skip(1),inner,k),
            Link::Inner=>stopped(grants.skip(1),outer,inner.skip(1),k),
        }
        if cut>0 {
            assert(grants.take(cut as int)[0]==grants[0]);
            assert(grants.take(cut as int).skip(1) =~= grants.skip(1).take(k as int));
            assert(merge(grants,outer,inner).take(cut as int) =~= merge(grants.take(cut as int),outer,inner));
        } else {assert(grants.take(0) =~= Seq::<Link>::empty());}
    }
}
pub open spec fn observation(g:Seq<Link>,a:Seq<Fragment>,b:Seq<Fragment>,
    ready:Option<bool>,receive:Option<bool>,issued:bool)->Released<Tag> {
    Released{fragments:merge(g,a,b),ready,receive,issued}
}
}
