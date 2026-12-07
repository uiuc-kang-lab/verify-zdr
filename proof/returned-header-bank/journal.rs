// Relate a coarsened per-owner checkpoint row to bytes already returned on
// this writer. No extra Commit event is supplied to the fine-grained observer.
use vstd::prelude::*;
use crate::{bridge,composition::Handler,dispatch::{self,Action,Cell,Event,Phase},
    header::Monitor,header_source::{self as src,Call},header_lockstep as lock,
    effects::Io,nitro_client::Initiator,noise_nk::Primitives,stream::Raw};
use crate::endpoint::returned::{Lane,installed};
verus! {
pub open spec fn accepted(log:Seq<Call>)->Seq<u8> decreases log.len(){
    if log.len()==0{Seq::empty()}else{accepted(log.drop_last())+log.last().accepted}
}
pub proof fn accepted_prefix(word:Seq<u8>,base:nat,log:Seq<Call>,count:int)
    requires lock::legal(word,base,log),0<=count<=log.len(),
    ensures accepted(log.take(count))==word.take(lock::cursor(base,log.take(count))-base),
    decreases count,
{
    if count>0{
        accepted_prefix(word,base,log,count-1);
        let i=count-1;let current=log[i];let prior=log.take(i);let upto=log.take(count);
        assert(upto.drop_last() =~= prior);assert(upto.last()==current);
        if i>0{assert(prior.last()==log[i-1]);}
        assert(current.at==lock::cursor(base,prior));
        assert(src::writes(word,base,current));
        assert(word.take(current.at-base)+current.accepted =~= word.take(current.at+current.accepted.len()-base));
    }else{assert(log.take(count) =~= Seq::<Call>::empty());}
}

pub proof fn checkpoint_row<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(
    b:Lane<P,N,H,I,S,M>,a:Lane<P,N,H,I,S,M>,generation:usize,m:M,
    board:dispatch::Board,index:usize,raw:dispatch::Raw)
    requires b.valid(),a.valid(),installed(b,a,generation,Some(m)),
        board.contains_key((index,generation)),board[(index,generation)]==Cell::Fresh(b.owner()),
    ensures ({
        let s=b.active().unwrap();let c=a.cell().unwrap()->Held_1;let address=(index,generation);
        let result=dispatch::step(board,Action{address,phase:Phase::Checkpoint(c.k())},Event::<P,N,H>::Cut(c,raw));
        &&& result.0==board.insert(address,Cell::Held(b.owner(),c))
        &&& result.1.address==address && result.1.client==accepted(s.ticket().log())
        &&& result.1.server.len()==0 && result.2.len()==0
        &&& a.writer()==Some(s.writer()) && a.assets()==b.assets() && m==s.recorder()
    }),
{
    let s=b.active().unwrap();let h=s.ticket().head();let log=s.ticket().log();
    let c=a.cell().unwrap()->Held_1;
    accepted_prefix(h.wire(),h.base().len(),log,log.len() as int);
    assert(log.take(log.len() as int) =~= log);
    assert(lock::cursor(h.base().len(),log)==s.observed().len());
    assert(c.word().skip(h.base().len() as int) =~= h.wire().take(h.done() as int));
}
}
