use alloc::vec::Vec;
use vstd::prelude::*;
use confined_boundary::{bridge::{Live,Local},composition::Handler,effects::{Hash,Io},
    header::Header,issued_experiment::{self as ex,Dated,End},issued_worlds::{self as single,Path,Run},
    nitro_client::Initiator,noise_nk::Primitives,private_peer::PrivateWait};
use crate::dispatch::{Action,Cell,Phase,correct_return,cut_ok};
use crate::joint::Address;

verus! {

pub struct Waiting<P:Primitives,N:Initiator,H:Handler,I:Io,O:Io> {
    pub service:Local<Live<P,N>,I,H>, pub peer:PrivateWait<P>, pub packet:Vec<u8>, pub out:O,
}
impl<P:Primitives,N:Initiator,H:Handler,I:Io,O:Io> Waiting<P,N,H,I,O> {
    pub open spec fn ready(&self,id:usize)->bool {
        self.peer.valid() && self.peer.owner()==id && self.packet@==self.peer.cipher()
        && self.service.owner()==id && self.service.state().tied(id) && self.service.handler().ready()
    }
}
pub enum Cursor { Fresh(Header), Held(Dated) }
pub struct Entry<P:Primitives,N:Initiator,H:Handler,I:Io,O:Io> {
    generation:usize, owner:usize, inner:Option<(Cursor,Waiting<P,N,H,I,O>)>,
}
pub enum Return<P:Primitives,N:Initiator,H:Handler> {
    Quiet, Checkpoint(Ghost<Dated>), Failed, End(End<P,N,H>,Ghost<Option<Run<P,N,H>>>),
}
impl<P:Primitives,N:Initiator,H:Handler,I:Io,O:Io> Entry<P,N,H,I,O> {
    pub closed spec fn generation(&self)->usize {self.generation}
    pub closed spec fn id(&self)->usize {self.owner}
    pub closed spec fn cell(&self)->Option<Cell>{
        match self.inner {None=>None,Some((Cursor::Fresh(_),_))=>Some(Cell::Fresh(self.owner)),
            Some((Cursor::Held(c),_))=>Some(Cell::Held(self.owner,c))}
    }
    pub closed spec fn valid(&self)->bool {
        match self.inner {None=>true, Some((stage,w))=>w.ready(self.id()) && match stage {
            Cursor::Fresh(h)=>h.done()==0 && h.cursor(w.out.observed()) && h.packet()==w.peer.cipher()
                && h.owner()==self.id(),
            Cursor::Held(c)=>c.valid() && c.word()==w.out.observed() && c.header().packet()==w.peer.cipher()
                && c.header().owner()==self.id(),
        }}
    }
    pub fn enroll(generation:usize,id:usize,h:Header,w:Waiting<P,N,H,I,O>)->(e:Self)
        requires w.ready(id),h.done()==0,h.owner()==id,h.cursor(w.out.observed()),h.packet()==w.peer.cipher(),
        ensures e.generation()==generation,e.id()==id,e.valid(),e.cell()==Some(Cell::Fresh(id)),
    {Self{generation,owner:id,inner:Some((Cursor::Fresh(h),w))}}

    fn turn<D:Hash>(&mut self,generation:usize,phase:Phase)->(res:Return<P,N,H>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).id()==old(self).id(),final(self).generation()==old(self).generation(),
            summarizes::<P,N,H,D>(old(self).cell(),final(self).cell(),generation==old(self).generation(),phase,res),
            res is Quiet ==> *final(self)==*old(self),
    {
        if generation!=self.generation || self.inner.is_none(){return Return::Quiet;}
        let admissible=match (&self.inner.as_ref().unwrap().0,&phase){
            (Cursor::Fresh(_),Phase::Checkpoint(k))=>*k<=4,
            (Cursor::Held(_),Phase::Finish(_))=>true,_=>false,
        };
        if !admissible{return Return::Quiet;}
        let (cursor,mut w)=self.inner.take().unwrap();
        match (cursor,phase) {
            (Cursor::Fresh(h),Phase::Checkpoint(k))=>{
                match ex::checkpoint(h,&mut w.out,k) {
                    Some(c)=>{let ghost saved=c;self.inner=Some((Cursor::Held(c),w));Return::Checkpoint(Ghost(saved))},
                    None=>Return::Failed,
                }
            },
            (Cursor::Held(c),Phase::Finish(stop))=>{
                let ghost saved=c;
                let ghost submitted=w.peer;
                let end=ex::resume::<P,N,H,D,I,O>(c,stop,w.service,w.peer,w.packet,&mut w.out);
                let ghost trace=if end is Complete {
                    let done=end->Complete_0;
                    Some(Run{cut:saved,path:Path::Complete(single::Completed{
                        pair:submitted,publication:done.audit@,delivered:done.private,end:w.out.observed()})})
                } else if end is Stopped {
                    Some(Run{cut:saved,path:Path::Stopped})
                } else {None};
                Return::End(end,Ghost(trace))
            },
            _=>unreachable!(),
        }
    }
}
pub open spec fn summarizes<P:Primitives,N:Initiator,H:Handler,D:Hash>(before:Option<Cell>,after:Option<Cell>,
    addressed:bool,phase:Phase,result:Return<P,N,H>)->bool {
    if !addressed {result is Quiet && before==after}
    else {
        match (before,phase) {
            (Some(Cell::Fresh(id)),Phase::Checkpoint(k)) if k<=4=>match result {
                Return::Checkpoint(w)=>cut_ok(w@,id,k) && after==Some(Cell::Held(id,w@)),
                Return::Failed=>after.is_none(),_=>false,
            },
            (Some(Cell::Held(id,c)),Phase::Finish(stop))=>after.is_none() && match result {
                Return::End(e,w)=>match e {
                    End::Stopped=>stop && w@ is Some && single::reached::<P,N,H,D>(w@.unwrap()) && correct_return(w@.unwrap(),c,id,true),
                    End::Incomplete=>!stop && w@ is None,
                    End::Complete(s)=>!stop && w@ is Some && w@.unwrap().cut==c
                        && w@.unwrap().path is Complete && ({
                            let run=w@.unwrap();let done=run.path->Complete_0;
                            &&& done.publication==s.audit@ && done.delivered==s.private && done.pair.owner()==id
                            &&& ex::public_done::<P,N,H,D>(c,s.audit@,done.end)
                            &&& single::observation(run).private==Some((id,s.private.record()))
                            &&& correct_return(run,c,id,false)
                            &&& confined_boundary::issued_joint::peers(done.pair,s.audit@) ==> single::reached::<P,N,H,D>(run)
                        }),
                },
                _=>false,
            },
            _=>result is Quiet && before==after,
        }
    }
}
// The slot index is the logical owner and the generation is compared before
// any output, call or token consumption. No slot is reinstalled in this board.
pub fn turn<P:Primitives,N:Initiator,H:Handler,I:Io,O:Io,D:Hash>(
    bank:&mut [Entry<P,N,H,I,O>],action:Action)->(r:Return<P,N,H>)
    requires forall|i:int| 0<=i<old(bank).len() ==> #[trigger] old(bank)@[i].valid(),
    ensures final(bank).len()==old(bank).len(),
        forall|i:int| 0<=i<old(bank).len() && i!=action.address.0 ==> #[trigger] final(bank)@[i]==old(bank)@[i],
        action.address.0>=old(bank).len() ==> r is Quiet,
        action.address.0<old(bank).len() ==> ({
            let i=action.address.0 as int; let olde=old(bank)@[i]; let next=final(bank)@[i];
            &&& next.valid() && next.id()==olde.id() && next.generation()==olde.generation()
            &&& summarizes::<P,N,H,D>(olde.cell(),next.cell(),action.address.1==olde.generation(),action.phase,r)
            &&& r is Quiet ==> next==olde
        }),
{
    let (i,generation)=action.address;
    if i>=bank.len(){return Return::Quiet;}
    bank[i].turn::<D>(generation,action.phase)
}
pub open spec fn board<P:Primitives,N:Initiator,H:Handler,I:Io,O:Io>(
    bank:Seq<Entry<P,N,H,I,O>>)->crate::dispatch::Board
    decreases bank.len(),
{
    if bank.len()==0 {Map::empty()} else {
        let front=board(bank.drop_last());
        let last=bank.last();
        match last.cell(){Some(c)=>front.insert(((bank.len()-1) as usize,last.generation()),c),None=>front}
    }
}
proof fn lookup<P:Primitives,N:Initiator,H:Handler,I:Io,O:Io>(
    bank:Seq<Entry<P,N,H,I,O>>,a:Address)
    requires bank.len()<=usize::MAX,
    ensures board(bank).contains_key(a)==(a.0<bank.len() && a.1==bank[a.0 as int].generation()
            && bank[a.0 as int].cell().is_some()),
        board(bank).contains_key(a) ==> board(bank)[a]==bank[a.0 as int].cell().unwrap(),
    decreases bank.len(),
{
    if bank.len()>0 {
        lookup(bank.drop_last(),a);
        if a.0<bank.len()-1 {assert(bank.drop_last()[a.0 as int]==bank[a.0 as int]);}
        if a.0==bank.len()-1 {assert(bank.last()==bank[a.0 as int]);}
    }
}
pub open spec fn event<P:Primitives,N:Initiator,H:Handler,D:Hash>(r:Return<P,N,H>,raw:crate::dispatch::Raw)
    ->crate::dispatch::Event<P,N,H> {
    match r {
        Return::Checkpoint(c)=>crate::dispatch::Event::Cut(c@,raw),
        Return::End(_,w) if w@.is_some() && single::reached::<P,N,H,D>(w@.unwrap())=>crate::dispatch::Event::Return(w@.unwrap(),raw),
        _=>crate::dispatch::Event::Other(raw),
    }
}
// Executing the turn and recording the evidence therefore commute with the
// semantic board transition. Actual partial-call output enters through raw.
pub fn recorded_turn<P:Primitives,N:Initiator,H:Handler,I:Io,O:Io,D:Hash>(
    bank:&mut [Entry<P,N,H,I,O>],action:Action)->(r:Return<P,N,H>)
    requires forall|i:int| 0<=i<old(bank).len() ==> #[trigger] old(bank)@[i].valid(),
    ensures forall|raw:crate::dispatch::Raw| board(final(bank)@)==
        #[trigger] crate::dispatch::step(board(old(bank)@),action,event::<P,N,H,D>(r,raw)).0,
        forall|i:int| 0<=i<final(bank).len() ==> #[trigger] final(bank)@[i].valid(),
        forall|i:int| 0<=i<old(bank).len() && i!=action.address.0 ==> #[trigger] final(bank)@[i]==old(bank)@[i],
        action.address.0<old(bank).len() ==> ({
            let i=action.address.0 as int;let e=old(bank)@[i];
            summarizes::<P,N,H,D>(e.cell(),final(bank)@[i].cell(),action.address.1==e.generation(),action.phase,r)
        }),
{
    let ghost old_bank=bank@;
    let ghost before=board(old_bank);
    let ghost a=action;
    let r=turn::<P,N,H,I,O,D>(bank,action);
    proof {
        assert forall|raw:crate::dispatch::Raw| board(bank@)==
            #[trigger] crate::dispatch::step(before,a,event::<P,N,H,D>(r,raw)).0 by {
            let target=crate::dispatch::step(before,a,event::<P,N,H,D>(r,raw)).0;
            let now=board(bank@);
            lookup(old_bank,a.address);
            assert(now.dom() =~= target.dom()) by {
                assert forall|key:Address| #[trigger] now.dom().contains(key)==target.dom().contains(key) by {
                    lookup(old_bank,key);lookup(bank@,key);
                    if key.0<old_bank.len() && key.0!=a.address.0 {
                        assert(bank@[key.0 as int]==old_bank[key.0 as int]);
                    }
                    if key.0==a.address.0 && key.0<old_bank.len() {
                        let i=key.0 as int;assert(bank@[i].generation()==old_bank[i].generation());
                    }
                }
            }
            assert forall|key:Address| now.dom().contains(key) implies #[trigger] now[key]==target[key] by {
                lookup(old_bank,key);lookup(bank@,key);
                if key.0<old_bank.len() && key.0!=a.address.0 {assert(bank@[key.0 as int]==old_bank[key.0 as int]);}
            }
            assert(now =~= target);
        }
    }
    r
}

}
