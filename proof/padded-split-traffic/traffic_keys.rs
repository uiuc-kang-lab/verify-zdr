//! Feed the actual two split words into both numerical padded packet senders.
use vstd::prelude::*;
use crate::{blocks,duplex as d,traffic as t,finite};
verus! {
// All 64 octets are necessary: the provider returns a Rust array, while the
// numerical RFC 8439 model returns a sequence. This also fixes their order.
pub open spec fn array(b:Seq<u8>)->[u8;64] {
    [
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
        b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23],
        b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31],
        b[32], b[33], b[34], b[35], b[36], b[37], b[38], b[39],
        b[40], b[41], b[42], b[43], b[44], b[45], b[46], b[47],
        b[48], b[49], b[50], b[51], b[52], b[53], b[54], b[55],
        b[56], b[57], b[58], b[59], b[60], b[61], b[62], b[63],
    ]
}
pub proof fn octets(b:Seq<u8>)
    requires b.len()==64,
    ensures array(b)@==b,
{
    assert forall|i:int|0<=i<64 implies #[trigger] array(b)@[i]==b[i] by {
        if i<8 {} else if i<16 {} else if i<24 {} else if i<32 {}
        else if i<40 {} else if i<48 {} else if i<56 {}
    }
    assert(array(b)@ =~= b);
}
pub open spec fn table(key:Seq<u8>)->blocks::Table {
    |nonce:nat,counter:u32|array(blocks::real_block(key,nonce,counter))
}
pub proof fn numerical(key:Seq<u8>)
    ensures forall|counter:u32| (#[trigger] table(key)(0,counter))@==blocks::real_block(key,0,counter),
{
    assert forall|counter:u32| (#[trigger] table(key)(0,counter))@==blocks::real_block(key,0,counter) by {
        assert(blocks::real_block(key,0,counter).len()==64) by {reveal(blocks::real_block);}
        octets(blocks::real_block(key,0,counter));
    }
}
pub type Pair=(Seq<u8>,Seq<u8>);
pub open spec fn wire(m:Option<crate::selected::Send>,bit:bool,key:Seq<u8>)->d::Frame {
    match m {None=>None,Some(msg)=>Some(confined_boundary::packet_game::packet_frame(
        crate::wire_source::seal(key,msg.operand(bit))))}
}
pub open spec fn trial(x:d::Context,bit:bool,p:Pair)->bool {
    let first=wire(x.0,bit,p.0);
    (x.2)(first,wire((x.1)(first),bit,p.1))
}
pub proof fn issued(m:Option<crate::selected::Send>,key:Seq<u8>,bit:bool)
    requires d::valid(m),
    ensures d::frame(m,bit,table(key))==wire(m,bit,key),
{
    if let Some(msg)=m {numerical(key);d::issued_frame(msg,bit,table(key),key);}
}
pub proof fn joined(x:d::Context,bit:bool,p:Pair)
    requires d::legal(x),
    ensures t::vote(trial(x,bit,p))==d::leaf(x.0,x.1,x.2,bit,bit,table(p.0),table(p.1)),
{
    issued(x.0,p.0,bit);
    let f=wire(x.0,bit,p.0);
    assert(d::valid((x.1)(f)));
    issued((x.1)(f),p.1,bit);
}
pub open spec fn indexed(i:nat)->blocks::Table {table(finite::bytes(i,32))}
pub open spec fn keys(n:nat)->d::Keys {Seq::new(n,|i:int|(indexed(i as nat),1nat))}
pub proof fn indexed_sum(n:nat,f:spec_fn(blocks::Table)->nat)
    ensures t::sum(keys(n),f)==finite::sum(n,|i:nat|f(indexed(i))),
    decreases n,
{
    let g=|i:nat|f(indexed(i));
    reveal_with_fuel(finite::sum,2);reveal_with_fuel(t::sum,2);
    if n>0 {
        let k=(n-1) as nat;
        assert(keys(n).drop_last() =~= keys(k));
        assert(keys(n).last()==(indexed(k),1nat));
        indexed_sum(k,f);
        assert(finite::sum(n,g)==finite::sum(k,g)+g(k));
        let law=keys(n);
        assert(law.len()==n);
        assert(t::sum(law,f)==t::sum(law.drop_last(),f)+law.last().1*f(law.last().0));
        assert(law.last().0==indexed(k) && law.last().1==1);
        assert(law.drop_last()==keys(k));
        assert(t::sum(law.drop_last(),f)==t::sum(keys(k),f));
        assert(f(law.last().0)==f(indexed(k)));
        assert(law.last().1*f(law.last().0)==f(indexed(k))) by(nonlinear_arith)
            requires law.last().1==1, f(law.last().0)==f(indexed(k));
        assert(t::sum(law,f)==t::sum(keys(k),f)+f(indexed(k)));
    }
}
pub open spec fn product(x:d::Context,bit:bool,n:nat)->nat {
    finite::sum(n,|i:nat|finite::sum(n,|j:nat|t::vote(trial(x,bit,(finite::bytes(i,32),finite::bytes(j,32))))))
}
pub proof fn ideal_count(x:d::Context,bit:bool,n:nat)
    requires d::legal(x),
    ensures d::count(x.0,x.1,x.2,bit,bit,keys(n),keys(n))==t::units(d::horizon())*product(x,bit,n),
{
    hide(t::units);hide(t::sum);hide(finite::sum);hide(d::leaf);hide(trial);
    let votes=d::votes(x.0,x.1,x.2,bit,bit);
    let outer=|k:blocks::Table|t::sum(keys(n),|j:blocks::Table|votes(k,j));
    indexed_sum(n,outer);
    assert((|i:nat|outer(indexed(i))) =~= (|i:nat|finite::sum(n,|j:nat|t::vote(trial(x,bit,(finite::bytes(i,32),finite::bytes(j,32))))))) by {
        assert forall|i:nat|#[trigger] outer(indexed(i))==finite::sum(n,|j:nat|t::vote(trial(x,bit,(finite::bytes(i,32),finite::bytes(j,32))))) by {
            let inner=|j:blocks::Table|votes(indexed(i),j);
            indexed_sum(n,inner);
            assert(outer(indexed(i))==t::sum(keys(n),inner));
            assert((|j:nat|inner(indexed(j))) =~= (|j:nat|votes(indexed(i),indexed(j))));
            assert((|j:nat|votes(indexed(i),indexed(j))) =~=
                (|j:nat|t::vote(trial(x,bit,(finite::bytes(i,32),finite::bytes(j,32)))))) by {
                assert forall|j:nat|votes(indexed(i),indexed(j))==#[trigger] t::vote(trial(x,bit,(finite::bytes(i,32),finite::bytes(j,32)))) by {
                    joined(x,bit,(finite::bytes(i,32),finite::bytes(j,32)));
                }
            }
        }
    }
}
}
