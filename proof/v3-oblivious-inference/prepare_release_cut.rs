//! Enrolled client PCs after prepare returns, through the release sleep.
use crate::retired_epoch::{amount, authenticated as auth, client_rows, Capture, Registry};
use vstd::prelude::*;

verus! {

pub closed spec fn setup()->Seq<u64> {
    seq![0xa794f7u64, 0xa794fbu64]
}

pub closed spec fn ids()->Seq<u64> {
    seq![0xa79500u64, 0xa7950cu64, 0xa79518u64, 0xa79524u64, 0xa79528u64, 0xa7952fu64]
}

pub closed spec fn between()->Seq<u64> {
    seq![0xa79531u64, 0xa79533u64]
}

pub closed spec fn template()->Seq<u64> {
    seq![0xa79540u64, 0xa79545u64, 0xa7954au64, 0xa7954fu64, 0xa79554u64, 0xa79558u64, 0xa7955eu64]
}

pub closed spec fn tail()->Seq<u64> {
    seq![0xa79560u64, 0xa79568u64, 0xa7e190u64, 0xa7e193u64, 0xa7e197u64, 0xa7e19bu64, 0xa7e19fu64, 0xa7e1a3u64]+
        seq![0xa7e1a7u64, 0xa7e1abu64, 0xa7e1afu64, 0xa7e1b3u64, 0xa7e1b7u64, 0xa7e1bbu64, 0xa7e1bfu64, 0xa7e1c3u64]+
        seq![0xa7e1c7u64, 0xa7e1cbu64, 0xa7e1cfu64, 0xa7e1d3u64, 0xa7e1d7u64, 0xa7e1dbu64, 0xa7e1dfu64, 0xa7e1e3u64]+
        seq![0xa7e1e7u64, 0xa7e1ebu64, 0xa7e1efu64, 0xa7e1f3u64, 0xa7e1f7u64, 0xa7e1fbu64, 0xa7e1ffu64, 0xa7e203u64]+
        seq![0xa7e207u64, 0xa7e20bu64, 0xa7e20fu64, 0xa7e213u64, 0xa7e217u64, 0xa7e21bu64, 0xa7e21fu64, 0xa7e223u64]+
        seq![0xa7e227u64, 0xa7e22bu64, 0xa7e22fu64, 0xa7e233u64, 0xa7e237u64, 0xa7e23bu64, 0xa7e23fu64, 0xa7e243u64]+
        seq![0xa7e247u64, 0xa7e24bu64, 0xa7e24fu64, 0xa7e253u64, 0xa7e257u64, 0xa7e25bu64, 0xa7e25fu64, 0xa7e263u64]+
        seq![0xa7e267u64, 0xa7e26bu64, 0xa7e26fu64, 0xa7e273u64, 0xa7e277u64, 0xa7e27bu64, 0xa7e27fu64, 0xa7e283u64]+
        seq![0xa7e287u64, 0xa7e28bu64, 0xa7e28fu64, 0xa7e293u64, 0xa7956du64, 0xa79572u64, 0xa7ed70u64, 0xa7ed72u64]+
        seq![0xa7ed73u64, 0xa7ed74u64, 0xa7ed77u64, 0xa7ed7eu64]
}

pub closed spec fn retry()->Seq<u64> {
    seq![0xa7ed80u64, 0xa7ed85u64, 0xa7ed8au64, 0xa7ed8du64, 0xa7ed8fu64, 0xde5b70u64, 0xde5b73u64, 0xde5b75u64]+
        seq![0xde5b79u64, 0xde5b7eu64, 0xde5b81u64, 0xde5b84u64, 0xde5b87u64, 0xde5b8cu64, 0xde5b8fu64, 0xde5b92u64]+
        seq![0xde5b95u64, 0xdb4e60u64, 0xdb4e61u64, 0xdb4e64u64, 0xdb4e6du64, 0xdb4e73u64, 0xdb4e7au64, 0xdb4ec0u64]+
        seq![0xdb4ec5u64, 0xdb4ec7u64, 0xdb4ec8u64, 0xde5b9au64, 0xde5b9eu64, 0xde5ba0u64, 0xa7ed92u64, 0xa7ed95u64]
}

pub closed spec fn wait()->Seq<u64> {
    seq![0xa7ed80u64, 0xa7ed85u64, 0xa7ed8au64, 0xa7ed8du64, 0xa7ed8fu64, 0xde5b70u64, 0xde5b73u64, 0xde5b75u64]+
        seq![0xde5b79u64, 0xde5b7eu64, 0xde5b81u64, 0xde5b84u64, 0xde5b87u64, 0xde5b8cu64, 0xde5b8fu64, 0xde5b92u64]+
        seq![0xde5b95u64, 0xdb4e60u64, 0xdb4e61u64, 0xdb4e64u64, 0xdb4e6du64, 0xdb4e73u64, 0xdb4e7au64, 0xdb4ec0u64]
}

pub closed spec fn success()->Seq<u64> {
    seq![0xdb4ec5u64, 0xdb4ec7u64, 0xdb4ec8u64, 0xde5b9au64, 0xde5b9eu64, 0xde5ba0u64, 0xa7ed92u64, 0xa7ed95u64]+
        seq![0xa7ed97u64, 0xa7ed99u64, 0xa7ed9bu64, 0xa7ed9du64, 0xa7eda1u64, 0xa7eda2u64, 0xa7eda4u64]
}

pub open spec fn repeat(p:Seq<u64>,n:nat)->Seq<u64> decreases n {
    if n==0 {Seq::empty()} else {repeat(p,(n-1) as nat)+p}
}
proof fn repeats(p:Seq<u64>,n:nat)
    ensures repeat(p,n).len()==p.len()*n,
    decreases n,
{
    if n>0 {
        repeats(p,(n-1) as nat);
        assert(p.len()*n==p.len()*((n-1) as nat)+p.len()) by(nonlinear_arith)
            requires n>0;
        assert(repeat(p,n)==repeat(p,(n-1) as nat)+p);
    } else {
        assert(repeat(p,n)==Seq::<u64>::empty());
        assert(p.len()*n==0) by(nonlinear_arith) requires n==0;
    }
}
pub open spec fn schedule(interruptions:nat,returned:bool)->Seq<u64> {
    setup()+repeat(ids(),87)+between()+repeat(template(),34)+tail()
      +repeat(retry(),interruptions)+wait()+(if returned {success()} else {Seq::empty()})
}

pub proof fn physical(reg:Registry,cut:Capture,k:nat,returned:bool)
    requires cut.client.is_some(),reg(cut.client.unwrap().thread) is Client,
        client_rows(reg,cut.runs,cut.client.unwrap().thread,cut.client.unwrap().pcs),
        auth::raw(reg,cut)==schedule(k,returned),
    ensures amount(reg,cut.runs,None)==(if returned {879int} else {864int})+32*k
            +auth::outside(reg,cut.runs,cut.client.unwrap().thread,None),
{
    repeats(ids(),87); repeats(template(),34); repeats(retry(),k);
    auth::split(reg,cut.runs,cut.client.unwrap().thread,cut.client.unwrap().pcs);
}

// Bind architectural next-PC phase decoding to the same tables the native
// checker exports, including the 65 unrolled stores and their RET.
pub proof fn cleanup_tables()
    ensures
        forall|i:int| 0<=i<6 ==> super::cleanup::id_phase(#[trigger] ids()[i])==i,
        forall|i:int| 0<=i<7 ==> super::cleanup::template_phase(#[trigger] template()[i])==i,
        forall|i:int| 0<=i<=65 ==> #[trigger] tail()[i+2] as int==super::cleanup::input_pc(i as nat),
{}
}
