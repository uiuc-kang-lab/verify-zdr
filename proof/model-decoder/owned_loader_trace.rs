// Finite ordinary Linux read histories for the two-machine-cut loader loop.
// A successful read changes exactly the returned prefix of the requested slice.
use vstd::prelude::*;
verus! {
pub enum Read {
    Bytes(Seq<u8>),
    Interrupted,
    Failed,
}
pub enum Phase { Fill, Probe, Hash, Reject }
pub struct State { pub memory:Seq<u8>, pub offset:nat, pub phase:Phase }

pub open spec fn initial(memory:Seq<u8>)->State {
    State { memory,offset:0,phase:Phase::Fill }
}

// The Linux read contract permits arbitrary short reads and interruptions. The
// probe can return at most one byte. No liveness assumption is made.
pub open spec fn admissible(s:State,r:Read)->bool {
    match s.phase {
        Phase::Fill => s.offset<s.memory.len() && match r {
            Read::Bytes(data)=>data.len()<=s.memory.len()-s.offset, _=>true,
        },
        Phase::Probe=>match r { Read::Bytes(data)=>data.len()<=1, _=>true },
        _=>false,
    }
}

pub open spec fn transfer(s:State,r:Read)->State {
    match r {
        Read::Interrupted=>s,
        Read::Failed=>State { phase:Phase::Reject,..s },
        Read::Bytes(data)=>match s.phase {
            Phase::Fill=>if data.len()==0 {State { phase:Phase::Reject,..s }} else {
                let next=s.offset+data.len();
                State { memory:s.memory.take(s.offset as int)+data+s.memory.skip(next as int),
                        offset:next,phase:if next==s.memory.len(){Phase::Probe}else{Phase::Fill} }
            },
            Phase::Probe=>State { phase:if data.len()==0 {Phase::Hash}else{Phase::Reject},..s },
            _=>s,
        }
    }
}

pub open spec fn completed(s:State,reads:Seq<Read>)->bool
    decreases reads.len()
{
    reads.len()==0 || (admissible(s,reads[0]) &&
        completed(transfer(s,reads[0]),reads.skip(1)))
}

pub open spec fn last(s:State,reads:Seq<Read>)->State
    decreases reads.len()
{
    if reads.len()==0 {s} else {last(transfer(s,reads[0]),reads.skip(1))}
}

// This projection contains all actual bytes delivered, including any trailing
// byte returned by a failing EOF probe. It is independent of the state's cursor.
pub open spec fn received(reads:Seq<Read>)->Seq<u8>
    decreases reads.len()
{
    if reads.len()==0 {Seq::empty()} else {
        (match reads[0] {Read::Bytes(x)=>x,_=>Seq::empty()})+received(reads.skip(1))
    }
}

pub proof fn prefix(s:State,reads:Seq<Read>,prior:Seq<u8>)
    requires completed(s,reads), s.phase is Fill || s.phase is Probe || s.phase is Hash,
        s.offset==prior.len(), s.offset<=s.memory.len(),
        s.memory.take(s.offset as int)==prior,
        (s.phase is Probe || s.phase is Hash) ==> s.offset==s.memory.len(),
        last(s,reads).phase is Hash,
    ensures last(s,reads).memory==prior+received(reads),
        last(s,reads).memory.len()==s.memory.len(),
    decreases reads.len(),
{
    reveal_with_fuel(completed,2);
    reveal_with_fuel(last,2);
    if reads.len()==0 {
        assert(s.memory.take(s.memory.len() as int) =~= s.memory);
    } else {
        let tail=reads.skip(1); let event=reads[0]; let n=transfer(s,event);
        if n.phase is Reject {
            assert(tail.len()==0) by {if tail.len()>0 {reveal(completed);}}
            assert(false);
        }
        match event {
            Read::Bytes(data)=>{
                let p=prior+data;
                if s.phase is Fill {
                    assert(n.memory.take(p.len() as int) =~= p);
                } else {
                    assert(data.len()==0);
                    assert(p =~= prior);
                }
                prefix(n,tail,p);
                assert(p+received(tail) =~= prior+received(reads));
            },
            Read::Interrupted=>{prefix(n,tail,prior);}
            Read::Failed=>{assert(false);}
        }
    }
}

pub proof fn exact_owned_bytes(initial_memory:Seq<u8>,reads:Seq<Read>)
    requires initial_memory.len()>0, completed(initial(initial_memory),reads),
        last(initial(initial_memory),reads).phase is Hash,
    ensures last(initial(initial_memory),reads).memory==received(reads),
            received(reads).len()==initial_memory.len(),
            reads.len()>0 && reads.last() is Bytes && reads.last()->Bytes_0.len()==0,
{
    let start=initial(initial_memory);
    assert(start.memory.take(0) =~= Seq::<u8>::empty());
    prefix(start,reads,Seq::empty());
    terminal_probe(start,reads);
}

pub proof fn terminal_probe(s:State,reads:Seq<Read>)
    requires (s.phase is Fill || s.phase is Probe), completed(s,reads),last(s,reads).phase is Hash,
    ensures reads.len()>0 && reads.last() is Bytes && reads.last()->Bytes_0.len()==0,
    decreases reads.len(),
{
    reveal_with_fuel(completed,2);
    reveal_with_fuel(last,2);
    if reads.len()>0 {
        let n=transfer(s,reads[0]); let tail=reads.skip(1);
        if tail.len()==0 {assert(reads.last()==reads[0]);}
        else {
            assert(n.phase is Fill || n.phase is Probe) by {reveal(completed);}
            terminal_probe(n,tail);
            assert(tail.last()==reads.last());
        }
    }
}
}
