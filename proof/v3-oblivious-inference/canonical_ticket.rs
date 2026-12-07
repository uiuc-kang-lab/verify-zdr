//! Byte-level link between bounded canonical inputs and the stopped-game ticket.
use crate::{joint as j,prompt_ticket as t};
use vstd::prelude::*;
use vstd::utf8::*;

verus! {
pub open spec fn letter(cp:u32)->t::Letter {
    if cp<128 {(1,cp as nat)}
    else if cp<2048 {(2,(cp-128) as nat)}
    else if cp<65536 {(3,if cp<0xd800 {(cp-2048) as nat} else {(cp-4096) as nat})}
    else {(4,(cp-65536) as nat)}
}
pub open spec fn scalar(l:t::Letter)->u32 {
    let (w,i)=l;
    (if w==1 {i} else if w==2 {i+128} else if w==3 {
        if i<0xd800-2048 {i+2048} else {i+4096}
    } else {i+65536}) as u32
}
proof fn letter_width(c:char)
    ensures ({
        let cp=c as u32;let (w,i)=letter(cp);
        &&& 1<=w==encode_scalar(cp).len()
        &&& i<t::alphabet(w) && scalar(letter(cp))==cp
    }),
{char_is_scalar(c);}

pub open spec fn letters(chars:Seq<char>)->Seq<t::Letter> {
    chars.map(|_:int,c:char| letter(c as u32))
}
pub open spec fn chars(letters:Seq<t::Letter>)->Seq<char> {
    letters.map(|_:int,l:t::Letter| scalar(l) as char)
}
proof fn encode_letters(cs:Seq<char>,n:nat)
    requires encode_utf8(cs).len()<=n,
    ensures t::valid(n,letters(cs)), chars(letters(cs))==cs,
    decreases cs.len(),
{
    if cs.len()>0 {
        letter_width(cs[0]);let w=letter(cs[0] as u32).0;
        assert(letters(cs).drop_first() =~= letters(cs.drop_first()));
        encode_letters(cs.drop_first(),(n-w) as nat);
        assert(chars(letters(cs)).drop_first() =~= chars(letters(cs.drop_first())));
        assert(chars(letters(cs)) =~= cs);
    } else {assert(chars(letters(cs)) =~= cs);}
}

pub open spec fn class(raw:Seq<u8>)->Option<Seq<t::Letter>> {
    if valid_utf8(raw) {Some(letters(decode_utf8(raw)))} else {None}
}
pub open spec fn canonical(c:Option<Seq<t::Letter>>)->(Seq<u8>,nat,bool) {
    let b=match c {Some(ls)=>encode_utf8(chars(ls)),None=>Seq::empty()};
    (Seq::new(136,|j:int| if 17<=j<17+b.len() {b[j-17]} else {0u8}),b.len(),c.is_some())
}
pub proof fn actual(raw:Seq<u8>,n:nat)
    requires raw.len()<=n,
    ensures class(raw) matches Some(ls) ==> t::valid(n,ls),
        ({
            let decoded=canonical(t::record_choice(n,t::record_ticket(n,class(raw))));
            let ok=valid_utf8(raw);let b=if ok {raw} else {Seq::<u8>::empty()};
            &&& t::record_ticket(n,class(raw))<t::size(n)+1
            &&& decoded==(Seq::new(136,|j:int| if 17<=j<17+b.len() {b[j-17]} else {0u8}),b.len(),ok)
        }),
{
    if valid_utf8(raw) {
        decode_utf8_encode_utf8(raw);
        encode_letters(decode_utf8(raw),n);
    }
    t::record_match(n,class(raw),|c:Option<Seq<t::Letter>>| canonical(c));
}

// Guess from 0..V(64)+1 on public coins. On the matching ticket the
// simulator starts from precisely the ordinary preparation argument tuple.
pub proof fn app<S,C,F,M,K,T,X,A,O,U,V,D,L>(w:j::World<S,C,(O,V),U,A>,
    p:j::Propose<M,A,T,D>,fun:j::Functionality<F,U,A,D,K,L>,b:j::Publish<M,A,D,L,T,O>,
    e:j::Env<(O,V),U>,f:j::Host<(O,V),A>,s:S,fs:F,ms:M,init:spec_fn((Seq<u8>,nat,bool))->X,
    raw:Seq<u8>,step:t::Step<X,A,O,V>,lc:Seq<C>,rc:Seq<(K,T)>)
    requires raw.len()<=64,
        t::residual(w,j::ideal(p,fun,b),e,f,s,(fs,ms),init(canonical(class(raw))),step,Seq::empty(),lc,rc),
    ensures ({
        let ticket=t::record_ticket(64,class(raw));
        &&& ticket<t::size(64)+1
        &&& j::run(w,e,f,s,Seq::empty(),lc)==j::run(j::ideal(t::propose(p),fun,t::publish(b,step)),e,f,
            (fs,(ms,init(canonical(t::record_choice(64,ticket))))),Seq::empty(),rc)
    }),
{
    actual(raw,64);
    t::record_match(64,class(raw),|c:Option<Seq<t::Letter>>| canonical(c));
    t::replay(w,p,fun,b,e,f,s,fs,ms,init(canonical(class(raw))),step,Seq::empty(),lc,rc);
}
}
