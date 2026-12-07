//! Endianness, selected provider prefixes, and the actual weighted trial selector.
use vstd::prelude::*;
use crate::{application as a,challenge_sampling as f,joint as g,linux,sampler,wide};
use confined_boundary::entropy_sampling as nsm;
verus! {
pub open spec fn rev(b:Seq<u8>)->Seq<u8> {
    Seq::new(b.len(),|i:int|b[b.len()-1-i])
}
pub open spec fn encoding(j:nat,width:nat)->Seq<u8>{rev(f::bytes(j,width))}
proof fn prepend(x:u8,b:Seq<u8>)
    ensures wide::value(seq![x]+b)==x as nat+256*wide::value(b),decreases b.len(),
{
    let t=seq![x]+b;
    if b.len()==0{assert(t.drop_last() =~= Seq::<u8>::empty());assert(t.last()==x);assert(wide::radix(0)==1);assert(wide::value(t)==x as nat); }
    else{
        let p=b.drop_last();prepend(x,p);
        assert(t.drop_last() =~= seq![x]+p);assert(t.last()==b.last());
        let d=wide::radix(p.len());let h=b.last() as nat;
        assert(wide::radix(b.len())==256*d);
        assert(wide::value(t)==wide::value(t.drop_last())+(256*d)*h);
        assert(wide::value(b)==wide::value(p)+d*h);
        assert(wide::value(t)==x as nat+256*wide::value(b)) by(nonlinear_arith)
            requires wide::value(t)==wide::value(t.drop_last())+(256*d)*h,
                wide::value(t.drop_last())==x as nat+256*wide::value(p),wide::value(b)==wide::value(p)+d*h;
    }
}
pub proof fn endian(b:Seq<u8>)
    ensures wide::value(rev(b))==f::rank(b),rev(rev(b))==b,
    decreases b.len(),
{
    assert(rev(rev(b)) =~= b);
    if b.len()>0 {
        let p=b.drop_last();endian(p);prepend(b.last(),rev(p));
        assert(rev(b) =~= seq![b.last()]+rev(p));
    }
}
pub proof fn permute(j:nat,width:nat)
    requires j<f::power(256,width),
    ensures encoding(j,width).len()==width,wide::value(encoding(j,width))==j,
{
    f::rank_roundtrip(j,width);endian(f::bytes(j,width));
}
pub proof fn invert(b:Seq<u8>)
    ensures wide::value(b)<f::power(256,b.len()),encoding(wide::value(b),b.len())==b,
{endian(rev(b));endian(b);f::byte_roundtrip(rev(b));}
pub open spec fn os_row<X>(l:a::Law<X>,log:Seq<linux::Call>,raw:Seq<u8>)->Option<X>{
    match linux::fill(32,log,raw){None=>None,Some((c,_))=>sampler::draw(l,wide::value(c))}
}
pub proof fn os_ticket<X>(l:a::Law<X>,log:Seq<linux::Call>,j:nat,left:Seq<u8>)
    requires j<f::space(),
    ensures ({
        let b=encoding(j,32);let raw=b+left;
        &&& linux::fill(32,log,raw)==(if linux::complete(32,log){Some((b,left))}else{None})
        &&& os_row(l,log,raw)==(if linux::complete(32,log){sampler::draw(l,j)}else{None})
    }),
{
    permute(j,32);let b=encoding(j,32);let raw=b+left;linux::exact_fill(32,log,raw);
    assert(raw.take(32) =~= b);assert(raw.skip(32) =~= left);
}
// Every rank contributes once. Excess ranks produce no row and retain their mass.
pub open spec fn accepted<X,Y>(l:a::Law<X>,log:Seq<linux::Call>,left:Seq<u8>,f0:spec_fn(X)->Y,n:nat)
    ->a::Law<Y> decreases n {
    if n==0 {seq![]}else{let j=(n-1) as nat;let earlier=accepted(l,log,left,f0,j);
        match os_row(l,log,encoding(j,32)+left) {Some(x)=>earlier.push((f0(x),1)),None=>earlier}}
}
pub proof fn prefix<X,Y>(l:a::Law<X>,log:Seq<linux::Call>,left:Seq<u8>,f0:spec_fn(X)->Y,n:nat)
    requires linux::complete(32,log),n<=f::space(),
    ensures accepted(l,log,left,f0,n)==sampler::emitted(l,f0,if n<sampler::mass(l){n}else{sampler::mass(l)}),
    decreases n,
{
    if n>0{let j=(n-1) as nat;prefix(l,log,left,f0,j);os_ticket(l,log,j,left);sampler::extent(l,j);}
}
pub proof fn os_law<X,Y>(l:a::Law<X>,log:Seq<linux::Call>,left:Seq<u8>,f0:spec_fn(X)->Y,test:spec_fn(Y)->bool)
    requires linux::complete(32,log),sampler::mass(l)<=f::space(),
    ensures g::shared_bit::passes(accepted(l,log,left,f0,f::space()),test)
            ==g::shared_bit::passes(g::pushforward(l,f0),test),
        sampler::refusals(l,f::space())==f::space()-sampler::mass(l),
{
    prefix(l,log,left,f0,f::space());sampler::tally(l,f0,test);sampler::refused(l,f::space());
}
// Retain every out-of-range ticket, with the same failure index as the
// exterior trial theorem. This equality is on entire weighted trial lists.
pub open spec fn attempts<X,Y>(l:a::Law<X>,log:Seq<linux::Call>,left:Seq<u8>,
    make:spec_fn(X)->Y,stop:spec_fn(nat)->Y,n:nat)->a::Law<Y> decreases n {
    if n==0 {seq![]}else{let j=(n-1) as nat;let previous=attempts(l,log,left,make,stop,j);
        let outcome=match os_row(l,log,encoding(j,32)+left){
            Some(x)=>make(x),None=>stop((j-sampler::mass(l)) as nat)};
        previous.push((outcome,1))}
}
pub proof fn attempt_law<X,Y>(l:a::Law<X>,log:Seq<linux::Call>,left:Seq<u8>,
    make:spec_fn(X)->Y,stop:spec_fn(nat)->Y,n:nat)
    requires linux::complete(32,log),n<=f::space(),
    ensures attempts(l,log,left,make,stop,n)==sampler::extend(
        sampler::emitted(l,make,if n<sampler::mass(l){n}else{sampler::mass(l)}),stop,
        if sampler::mass(l)<n{(n-sampler::mass(l)) as nat}else{0nat}),decreases n,
{
    if n>0{let j=(n-1) as nat;attempt_law(l,log,left,make,stop,j);sampler::extent(l,j);os_ticket(l,log,j,left);}
}
// Complete NSM chunk fibers from distinct calls, including all discarded suffixes.
pub proof fn device_forward(extra:Seq<nat>,j:nat,i:nat)
    requires j<f::power(256,32*extra.len()),i<f::power(256,nsm::surplus(extra)),
    ensures ({
        let b=encoding(j,32*extra.len());let tape=nsm::tape(extra,b,i);
        &&& tape.len()==nsm::size(extra) && wide::value(nsm::selected(extra,tape))==j
        &&& nsm::index(extra,tape)==i
    }),
{
    let n=32*extra.len();permute(j,n);nsm::fiber_forward(extra,encoding(j,n),i);
}
pub proof fn device_reverse(extra:Seq<nat>,tape:Seq<u8>)
    requires tape.len()==nsm::size(extra),
    ensures ({
        let b=nsm::selected(extra,tape);let j=wide::value(b);
        &&& j<f::power(256,32*extra.len()) && nsm::index(extra,tape)<f::power(256,nsm::surplus(extra))
        &&& nsm::tape(extra,encoding(j,32*extra.len()),nsm::index(extra,tape))==tape
    }),
{
    nsm::fiber_reverse(extra,tape);nsm::recover_tape(extra,tape);invert(nsm::selected(extra,tape));
}
// The client passes the returned challenge array unchanged into the comparison selector.
pub fn choose<X>(weights:&[Vec<u8>],challenge:&[u8;32],Ghost(l):Ghost<a::Law<X>>,
    Ghost(log):Ghost<Seq<linux::Call>>,Ghost(raw):Ghost<Seq<u8>>)->(out:Option<usize>)
    requires linux::fill(32,log,raw) matches Some((c,_)) && c==challenge@,
        weights.len()==l.len(),forall|j:int|0<=j<l.len() ==> {
            let row=#[trigger] weights@[j];row.len()==32 && wide::value(row@)==l[j].1},
    ensures match out {Some(i)=>i<l.len() && os_row(l,log,raw)==Some(l[i as int].0),
        None=>os_row(l,log,raw).is_none()},
{wide::select::<X>(weights,challenge,Ghost(l))}
}
