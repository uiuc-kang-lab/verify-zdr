//! Interpret the next sixteen fair bits at a frozen history as an actual sizing word.
use crate::interval_policy;
#[cfg(verus_keep_ghost)]
use crate::causal_coin_tree;
use committed_application as committed;
use confined_boundary::client::Primitives;
#[cfg(verus_keep_ghost)]
use confined_boundary::finite_oracle::{self,expectation,power,weight};
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub open spec fn value(bits:Seq<bool>)->nat
    decreases bits.len(),
{
    if bits.len()==0 {0} else {2*value(bits.drop_last())+if bits.last(){1nat}else{0nat}}
}

pub open spec fn digits(n:nat,w:nat)->Seq<bool>
    decreases n,
{
    if n==0 {Seq::empty()} else {digits((n-1) as nat,w/2).push(w%2==1)}
}

proof fn decode(n:nat,w:nat)
    requires w<power(2,n),
    ensures digits(n,w).len()==n,value(digits(n,w))==w,
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        decode(k,w/2);
        assert(digits(n,w).drop_last() =~= digits(k,w/2));
    }
}

proof fn encode(t:Seq<bool>)
    ensures value(t)<power(2,t.len()), digits(t.len(),value(t))==t,
    decreases t.len(),
{
    if t.len()>0 {
        let p=t.drop_last();
        encode(p);
        assert(p.push(t.last()) =~= t);
        if t.last() {} else {}
    } else {assert(t =~= Seq::<bool>::empty());}
}

proof fn sixteen()
    ensures power(2,16)==65536,
{assert(power(2,16)==65536) by(compute_only);}

pub open spec fn event(prefix:Seq<bool>,w:u16)->spec_fn(Seq<bool>)->nat {
    |raw:Seq<bool>|if raw.len()==prefix.len()+16
        && raw.take(prefix.len() as int)==prefix
        && value(raw.skip(prefix.len() as int))==w as nat {1nat}else{0nat}
}

/// Every candidate word has a single unit-weight extension of this exact
/// prefix. This is the fair law before publication or any later filtering.
pub proof fn extension(prefix:Seq<bool>,w:u16)
    ensures expectation(causal_coin_tree::fair(prefix.len()+16),event(prefix,w))==1,
        weight(causal_coin_tree::fair(16))==65536,
{
    sixteen();
    decode(16,w as nat);
    let suffix=digits(16,w as nat);
    let atom=finite_oracle::atom(prefix+suffix);
    let vote=event(prefix,w);
    assert forall|t:Seq<bool>| #[trigger] vote(t)==atom(t) by {
        if t==prefix+suffix {
            assert(t.take(prefix.len() as int) =~= prefix);
            assert(t.skip(prefix.len() as int) =~= suffix);
        } else if vote(t)==1 {
            let p=prefix.len() as int;
            encode(t.skip(p));
            assert(t.take(p)+t.skip(p) =~= t);
        }
    }
    finite_oracle::agree(causal_coin_tree::fair(prefix.len()+16),vote,atom);
    causal_coin_tree::fair_atom(prefix.len()+16,prefix+suffix);
    causal_coin_tree::fair_support(16);
}

pub open spec fn total(f:spec_fn(u16)->nat,n:nat)->nat
    decreases n,
{
    if n==0 {0} else {total(f,(n-1) as nat)+f((n-1) as u16)}
}

/// f can score the actual returned observation for each word, including an
/// empty return. The prefix is fixed before the extension is drawn.
pub open spec fn votes(prefix:Seq<bool>,f:spec_fn(u16)->nat,n:nat)->spec_fn(Seq<bool>)->nat {
    |raw:Seq<bool>|{
        let word=value(raw.skip(prefix.len() as int));
        if raw.len()==prefix.len()+16 && raw.take(prefix.len() as int)==prefix && word<n {
            f(word as u16)
        } else {0nat}
    }
}

proof fn add_atom(d:finite_oracle::Law<Seq<bool>>,old:spec_fn(Seq<bool>)->nat,
    full:spec_fn(Seq<bool>)->nat,indicator:spec_fn(Seq<bool>)->nat,v:nat)
    requires forall|t:Seq<bool>| #[trigger] full(t)==old(t)+v*indicator(t),
    ensures expectation(d,full)==expectation(d,old)+v*expectation(d,indicator),
    decreases d.len(),
{
    if d.len()>0 {
        let prev=d.drop_last();
        let (t,w)=d.last();
        add_atom(prev,old,full,indicator,v);
        assert(w*full(t)+v*expectation(prev,indicator)
            ==w*old(t)+v*(expectation(prev,indicator)+w*indicator(t))) by(nonlinear_arith)
            requires full(t)==old(t)+v*indicator(t);
    } else {assert(v*0nat==0);}
}

pub proof fn returned_votes(prefix:Seq<bool>,f:spec_fn(u16)->nat,n:nat)
    requires n<=65536,
    ensures expectation(causal_coin_tree::fair(prefix.len()+16),votes(prefix,f,n))==total(f,n),
    decreases n,
{
    let d=causal_coin_tree::fair(prefix.len()+16);
    let full=votes(prefix,f,n);
    if n>0 {
        let k=(n-1) as nat;
        let w=k as u16;
        let old=votes(prefix,f,k);
        let indicator=event(prefix,w);
        assert forall|t:Seq<bool>| #[trigger] full(t)==old(t)+f(w)*indicator(t) by {
            if indicator(t)==1 {} else {}
        }
        returned_votes(prefix,f,k);
        add_atom(d,old,full,indicator,f(w));
        extension(prefix,w);
    } else {
        assert forall|t:Seq<bool>| #[trigger] full(t)==0 by {}
        finite_oracle::constant(d,full,0);
    }
}

/// Pack a fresh block in the same order used in the finite game.
pub fn pack(bits:&[bool;16])->(word:u16)
    ensures word as nat==value(bits@),
{
    proof {encode(bits@);sixteen();}
    let mut acc=0u32;
    let mut i=0usize;
    while i<16
        invariant i<=16,value(bits@)<65536,acc as nat==value(bits@.take(i as int)),acc<=65535,
        decreases 16-i,
    {
        let ghost next=bits@.take(i as int+1);
        proof {
            assert(next.drop_last() =~= bits@.take(i as int));
            assert(next.last()==bits@[i as int]);
        }
        acc=2*acc+if bits[i]{1}else{0};
        proof {
            prefix_value(next,bits@);
        }
        i+=1;
    }
    assert(bits@.take(16) =~= bits@);
    acc as u16
}

proof fn prefix_value(p:Seq<bool>,t:Seq<bool>)
    requires p.is_prefix_of(t),
    ensures value(p)<=value(t),
    decreases t.len(),
{
    if p.len()<t.len() {
        assert(p.is_prefix_of(t.drop_last()));
        prefix_value(p,t.drop_last());
    } else {assert(p =~= t);}
}

/// Deliver the packed bits directly to the addressed application. The returned
/// receipt binds the block even when the caller suppresses publication.
pub fn committed_sample<'p,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,k:usize,upper:u32,cap:u32,bits:&[bool;16],
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<interval_policy::Chosen<K>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        0<k<=4,1<=upper<=256,cap<=61440,old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let t=out.3@;let rec=t.record();let c=rec.cut();
        &&& t.valid::<C>(socket,upper,cap,k) && t.word() as nat==value(bits@) && rec.result()==out.0
        &&& rec.order()==old(app).seats()[socket as int].account()->Active_0.order()
        &&& rec.before()==old(journal).rows() && final(journal).rows()==rec.before().push(c)
        &&& c.poll==poll && c.registered(committed::response_cut_observer::registration(old(app).seats(),poll))
        &&& out.1@==c.bytes && out.2==c.reply.is_some() && out.0.is_some()==enabled
        &&& !enabled ==> c.work.unwrap().prepared()==old(app).pending(socket)
    }),
{
    let word=pack(bits);
    interval_policy::committed_sample(app,journal,socket,enabled,poll,k,upper,cap,word)
}

}
