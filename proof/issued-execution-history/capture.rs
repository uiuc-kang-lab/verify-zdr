use alloc::vec::Vec;
use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::{Hash,Io},header::Monitor,header_source::Call,
    header_lockstep as lock,issued_experiment::End,issued_worlds as single,nitro_client::Initiator,
    noise_nk::Primitives,stream::{Raw,Step}};
use crate::{dispatch::{self as d,Action,Cell,Phase,Event},endpoint::{returned::{self as bank,Lane,Progress},Return},
    joint::{self as j,Address},tape::{self,Move,Tape}};
verus! {

pub struct Fine {pub after_rows:nat,pub address:Address,pub owner:usize,pub offered:Seq<u8>,pub returned:Call}
pub enum Failure { Header(Address), Finish(Address) }
pub struct Book<P:Primitives,N:Initiator,H:Handler> {
    target:Address,status:u8,hit:bool,failed:Option<Failure>,
    initial:Ghost<d::Board>,moves:Ghost<Tape<P,N,H>>,raw:Ghost<Seq<Fine>>,
}
pub open spec fn lane_cell<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(l:Lane<P,N,H,I,S,M>)->Option<Cell>{
    if l.active().is_some(){Some(Cell::Fresh(l.owner()))}else{l.cell()}
}
pub open spec fn legal<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(b:Seq<Lane<P,N,H,I,S,M>>)->bool {
    forall|i:int| 0<=i<b.len() ==> #[trigger] b[i].valid() && (b[i].active().is_some() ==> b[i].cell().is_none())
}
pub open spec fn represents<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(b:Seq<Lane<P,N,H,I,S,M>>,s:d::Board)->bool{
    forall|a:Address| #[trigger] s.contains_key(a)==(a.0<b.len() && b[a.0 as int].generation()==a.1
        && lane_cell(b[a.0 as int]).is_some())
        && (s.contains_key(a) ==> s[a]==lane_cell(b[a.0 as int]).unwrap())
}
pub open spec fn local(log:Seq<Fine>,at:Address,id:usize)->Seq<Call>
    decreases log.len(),
{
    if log.len()==0{Seq::empty()}else{
        let f=log.last();let prefix=local(log.drop_last(),at,id);
        if f.address==at && f.owner==id {prefix.push(f.returned)}else{prefix}
    }
}
proof fn one_more(log:Seq<Fine>,f:Fine,at:Address,id:usize)
    ensures local(log.push(f),at,id)==if f.address==at && f.owner==id {local(log,at,id).push(f.returned)}
        else{local(log,at,id)},
{assert(log.push(f).drop_last() =~= log);}
pub open spec fn current<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(
    lanes:Seq<Lane<P,N,H,I,S,M>>,log:Seq<Fine>)->bool {
    forall|i:int| 0<=i<lanes.len() && (#[trigger] lanes[i].active()).is_some() ==>
        local(log,(i as usize,lanes[i].generation()),lanes[i].owner())==lanes[i].active().unwrap().ticket().log()
}
pub open spec fn setup<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(b:Seq<Lane<P,N,H,I,S,M>>)->d::Board
    decreases b.len(),
{
    if b.len()==0{Map::empty()}else{
        let prior=setup(b.drop_last());let last=b.last();
        match lane_cell(last){Some(c)=>prior.insert(((b.len()-1) as usize,last.generation()),c),None=>prior}
    }
}
proof fn initial_ok<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(b:Seq<Lane<P,N,H,I,S,M>>)
    requires b.len()<=usize::MAX, ensures represents(b,setup(b)), decreases b.len(),
{
    if b.len()>0 {initial_ok(b.drop_last());}
    assert forall|a:Address| #[trigger] setup(b).contains_key(a)==(a.0<b.len() && b[a.0 as int].generation()==a.1
        && lane_cell(b[a.0 as int]).is_some())
        && (setup(b).contains_key(a) ==> setup(b)[a]==lane_cell(b[a.0 as int]).unwrap()) by {
        if b.len()>0 {
            let prior=b.drop_last();let _=setup(prior).contains_key(a);
            if a.0<prior.len(){assert(prior[a.0 as int]==b[a.0 as int]);}
            if a.0==b.len()-1{assert(b.last()==b[a.0 as int]);}
        }
    }
}
impl<P:Primitives,N:Initiator,H:Handler> Book<P,N,H> {
    pub closed spec fn initial(&self)->d::Board{self.initial@}
    pub closed spec fn moves(&self)->Tape<P,N,H>{self.moves@}
    pub closed spec fn fine(&self)->Seq<Fine>{self.raw@}
    pub open spec fn state(&self)->d::Board{tape::final_state(self.initial(),self.moves())}
    pub open spec fn history(&self)->j::History<d::Public>{tape::emitted(self.initial(),self.moves())}
    pub closed spec fn failure(&self)->Option<Failure>{self.failed}
    pub closed spec fn target(&self)->Address{self.target}
    pub closed spec fn status(&self)->u8{self.status}
    pub closed spec fn valid(&self)->bool {self.hit==tape::vote(self.history(),self.target,self.status)}
    pub fn open<I:Io,S:Raw,M:Monitor>(lanes:&[Lane<P,N,H,I,S,M>],target:Address,status:u8)->(book:Self)
        requires current(lanes@,Seq::empty()),
        ensures current(lanes@,book.fine()),book.valid(),book.failure().is_none(),book.initial()==setup(lanes@),represents(lanes@,book.state()),
            book.history().len()==0,book.fine().len()==0,book.target()==target,book.status()==status,
    {
        let _=lanes.len();proof{initial_ok(lanes@);}
        Self{target,status,hit:false,failed:None,initial:Ghost(setup(lanes@)),moves:Ghost(Seq::empty()),raw:Ghost(Seq::empty())}
    }
    pub fn decide(&self)->(v:Option<bool>)
        requires self.valid(),
        ensures v==if self.failure().is_some(){None}else{Some(tape::vote(self.history(),self.target(),self.status()))},
    {if self.failed.is_some(){None}else{Some(self.hit)}}
}
pub enum Op { Raw, Install, Finish(bool) }
pub enum Out { Quiet, Header(Step), Installed, Stopped, Delivered(Vec<u8>), Incomplete }
pub open spec fn fallback(key:Address)->d::Raw {
    d::Raw{public:d::quiet(key),private:Seq::empty()}
}
proof fn extend<P:Primitives,N:Initiator,H:Handler>(s:d::Board,t:Tape<P,N,H>,m:Move<P,N,H>)
    ensures tape::final_state(s,t.push(m))==d::step(tape::final_state(s,t),m.action,m.evidence).0,
        tape::emitted(s,t.push(m))==tape::emitted(s,t).push(tape::row(tape::final_state(s,t),m)),
{assert(t.push(m).drop_last() =~= t);}
proof fn append_vote(h:j::History<d::Public>,r:j::Round<d::Public>,a:Address,status:u8)
    ensures tape::vote(h.push(r),a,status)==(tape::vote(h,a,status)||tape::row_hit(r,a,status)),
{assert(h.push(r).drop_last() =~= h);}
pub open spec fn names<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(
  lanes:Seq<Lane<P,N,H,I,S,M>>,at:Address)->bool{
    at.0<lanes.len() && lanes[at.0 as int].generation()==at.1
}
// Only the genuine activation may supply a returned call, cut, or completed
// publication. signals are explicit public bytes, never unlabelled test bits.
pub fn turn<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash>(
  lanes:&mut [Lane<P,N,H,I,S,M>],book:&mut Book<P,N,H>,at:Address,op:Op,signal:&[u8])->(out:Out)
    requires old(book).valid(),legal(old(lanes)@),current(old(lanes)@,old(book).fine()),
        old(book).failure().is_none() ==> represents(old(lanes)@,old(book).state()),
    ensures final(book).valid(),legal(final(lanes)@),current(final(lanes)@,final(book).fine()),
        old(book).failure().is_some() ==> out is Quiet && *final(book)==*old(book) && final(lanes)@==old(lanes)@,
        final(book).initial()==old(book).initial(),
        final(book).target()==old(book).target(),final(book).status()==old(book).status(),
        final(lanes).len()==old(lanes).len(),
        final(book).failure().is_none() ==> represents(final(lanes)@,final(book).state()),
        forall|i:int| 0<=i<old(lanes).len() && i!=at.0 ==> #[trigger] final(lanes)@[i]==old(lanes)@[i],
        final(book).failure().is_some() ==> final(book).moves()==old(book).moves(),
        matches!(out,Out::Quiet|Out::Header(_) | Out::Incomplete) ==> final(book).moves()==old(book).moves(),
        match out {
            Out::Header(k)=>final(book).fine().len()==old(book).fine().len()+1 &&
                final(book).fine().last().address==at && final(book).fine().last().returned.result==k
                && final(book).fine().drop_last()==old(book).fine() && at.0<old(lanes).len() && ({
                    let lane=old(lanes)@[at.0 as int];let h=lane.active().unwrap().ticket().head();
                    let f=final(book).fine().last();
                    &&& lane.generation()==at.1 && lane.active().is_some() && f.owner==lane.owner()
                    &&& f.after_rows==old(book).history().len() && f.offered==h.wire().skip(h.done() as int)
                    &&& f.returned==lock::issued(h,k) && f.returned.demand==f.offered.len()
                    &&& lock::live(k) ==> final(lanes)@[at.0 as int].active().is_some()
                        && final(lanes)@[at.0 as int].active().unwrap().ticket().log().len()>0
                    &&& !lock::live(k) ==> final(lanes)@[at.0 as int].active().is_none()
                }),
            Out::Incomplete=>final(book).failure().is_some(),
            _=>final(book).fine()==old(book).fine(),
        },
        out is Installed ==> at.0<old(lanes).len() && final(lanes)@[at.0 as int].active().is_none(),
        out is Quiet ==> final(lanes)@==old(lanes)@,
        matches!(out,Out::Stopped|Out::Delivered(_)|Out::Incomplete) ==> at.0<old(lanes).len()
            && final(lanes)@[at.0 as int].active()==old(lanes)@[at.0 as int].active(),
        matches!(out,Out::Installed|Out::Stopped|Out::Delivered(_)) ==> ({
            let h=final(book).history();let t=final(book).moves();
            &&& t.len()==old(book).moves().len()+1 && t.drop_last()==old(book).moves()
            &&& h.len()==old(book).history().len()+1 && h.drop_last()==old(book).history()
            &&& h.last().signal==signal@ && h.last().public.address==at
            &&& out is Installed ==> h.last().public.client==crate::returned_journal::accepted(
                local(old(book).fine(),at,old(lanes)@[at.0 as int].owner()))
            &&& out is Stopped ==> h.last().public.client.len()==0 && h.last().public.server.len()==0
            &&& match out {
                Out::Delivered(v)=>h.last().private==seq![j::PrivateReply{address:at,reply:j::Reply::Record(v@)}],
                _=>h.last().private.len()==0,
            }
        }),
{
    let ghost pre=lanes@;let ghost s=book.state();let ghost hist=book.history();
    let ghost oldmoves=book.moves();let ghost key=at;
    if book.failed.is_some(){return Out::Quiet;}
    if at.0>=lanes.len(){return Out::Quiet;}
    let ghost b=pre[at.0 as int];let ghost raw=fallback(at);
    assert(b.valid());assert(b.active().is_some() ==> b.cell().is_none());
    let result=match op{
        Op::Raw=>{
            let v=bank::advance_at(lanes,at);
            let step=match v{Progress::Quiet=>{proof{assert(lanes@ =~= pre);}return Out::Quiet}, Progress::Again(k)|Progress::Done(k)=>k,
                Progress::Failed(k,_,_)=>{book.failed=Some(Failure::Header(at));k}};
            proof{
                bank::active_guard(b);
                let h=b.active().unwrap().ticket().head();
                let record=lock::issued(h,step);
                let next=lanes@[at.0 as int];
                if next.active().is_some() {
                    bank::active_guard(next);
                    let log=next.active().unwrap().ticket().log();
                    assert(log==b.active().unwrap().ticket().log().push(record));
                    assert(log.len()>0 && log.last().result==step);
                    assert(lock::live(step));
                }
                assert(lock::live(step)==next.active().is_some());
                let f=Fine{after_rows:hist.len(),address:at,owner:b.owner(),offered:h.wire().skip(h.done() as int),returned:record};
                book.raw=Ghost(book.raw@.push(f));
                assert(h.wire().len()==4);
                assert forall|i:int| 0<=i<lanes.len() && (#[trigger] lanes@[i].active()).is_some() implies
                    local(book.raw@,(i as usize,lanes@[i].generation()),lanes@[i].owner())==lanes@[i].active().unwrap().ticket().log() by{
                    let z=lanes@[i];let addr=(i as usize,z.generation());
                    one_more(old(book).fine(),f,addr,z.owner());
                    if i!=at.0 {assert(z==pre[i]);}
                    if pre[i].active().is_some() {assert(local(old(book).fine(),(i as usize,pre[i].generation()),pre[i].owner())==pre[i].active().unwrap().ticket().log());}
                }
                assert(book.raw@.drop_last() =~= old(book).fine());
            }
            Out::Header(step)
        },
        Op::Install=>{
            let m=match bank::install_at(lanes,at){Some(m)=>m,None=>{proof{assert(lanes@ =~= pre);}return Out::Quiet}};
            proof {
                assert(s.contains_key(at));
                assert(b.active().is_some());
                assert(local(old(book).fine(),at,b.owner())==b.active().unwrap().ticket().log());
                let next=lanes@[at.0 as int];let cut=next.cell().unwrap()->Held_1;
                crate::returned_journal::checkpoint_row::<P,N,H,I,S,M>(b,next,at.1,m,s,at.0,raw);
                let movement=Move{signal:signal@,action:Action{address:at,phase:Phase::Checkpoint(cut.k())},evidence:Event::Cut(cut,raw)};
                extend(book.initial(),oldmoves,movement);
                let row=tape::row(s,movement);append_vote(hist,row,book.target,book.status);
                book.moves=Ghost(oldmoves.push(movement));
            }
            Out::Installed
        },
        Op::Finish(stop)=>{
            let ret=bank::finish_at::<P,N,H,I,S,M,D>(lanes,at,stop);
            proof{assert(crate::endpoint::summarizes::<P,N,H,D>(b.cell(),lanes@[at.0 as int].cell(),at.1==b.generation(),Phase::Finish(stop),ret));}
            match ret {
                Return::Quiet=>{proof{assert(lanes@ =~= pre);}return Out::Quiet},
                Return::End(end,w)=>{

                    match end {
                        End::Incomplete=>{book.failed=Some(Failure::Finish(at));Out::Incomplete},
                        End::Stopped=>{
                            let ghost trace=w@.unwrap();
                            proof{
                                assert(b.cell().is_some() && b.cell().unwrap() is Held && at.1==b.generation());
                                assert(b.active().is_none());
                                assert(s.contains_key(at));
                                let movement=Move{signal:signal@,action:Action{address:at,phase:Phase::Finish(stop)},evidence:Event::Return(trace,raw)};
                                extend(book.initial(),oldmoves,movement);
                                let row=tape::row(s,movement);append_vote(hist,row,book.target,book.status);
                                book.moves=Ghost(oldmoves.push(movement));
                            }
                            Out::Stopped
                        },
                        End::Complete(done)=>{
                            let ghost trace=w@.unwrap();
                            proof {
                                assert(b.cell().is_some() && b.cell().unwrap() is Held && at.1==b.generation());
                                assert(b.active().is_none());
                                assert(s.contains_key(at));assert(s[at]==b.cell().unwrap());
                                assert(d::correct_return(trace,b.cell().unwrap()->Held_1,b.cell().unwrap()->Held_0,stop));
                                assert(single::observation(trace).private==Some((b.owner(),done.private.record()))
                                    || single::observation(trace).private==Some((b.cell().unwrap()->Held_0,done.private.record())));
                            }
                            let record=done.private.into_private_record();
                            proof{
                                assert(s.contains_key(at));
                                let movement=Move{signal:signal@,action:Action{address:at,phase:Phase::Finish(stop)},evidence:Event::Return(trace,raw)};
                                extend(book.initial(),oldmoves,movement);
                                let row=tape::row(s,movement);append_vote(hist,row,book.target,book.status);
                                assert(row.private==seq![j::PrivateReply{address:at,reply:j::Reply::Record(record@)}]);
                                assert(tape::row_hit(row,book.target,book.status)==(key==book.target && record@.len()>9 && record@[9]==book.status)) by {
                                    if key==book.target && record@.len()>9 && record@[9]==book.status {assert(tape::private_hit(row.private[0],key,book.status));}
                                }
                                book.moves=Ghost(oldmoves.push(movement));
                            }
                            if at.0==book.target.0 && at.1==book.target.1 && record.len()>9 && record[9]==book.status{book.hit=true;}
                            Out::Delivered(record)
                        },
                    }
                },
                _=>unreachable!(),
            }
        },
    };
    proof {
        let new=lanes@;let n=book.state();
        assert forall|i:int| 0<=i<new.len() implies #[trigger] new[i].valid() && (new[i].active().is_some() ==> new[i].cell().is_none()) by {
            if i!=at.0 {assert(new[i]==pre[i]);assert(pre[i].valid());}
            else {assert(new[i].valid());}
        }
        assert forall|i:int| 0<=i<new.len() && (#[trigger] new[i].active()).is_some() implies
            local(book.fine(),(i as usize,new[i].generation()),new[i].owner())==new[i].active().unwrap().ticket().log() by {
            if i!=at.0 {assert(new[i]==pre[i]);}
            if pre[i].active().is_some(){assert(local(old(book).fine(),(i as usize,pre[i].generation()),pre[i].owner())==pre[i].active().unwrap().ticket().log());}
        }
        if book.failed.is_none(){
            assert forall|a:Address| #[trigger] n.contains_key(a)==(a.0<new.len() && new[a.0 as int].generation()==a.1
                && lane_cell(new[a.0 as int]).is_some())
                && (n.contains_key(a) ==> n[a]==lane_cell(new[a.0 as int]).unwrap()) by{
                let _=s.contains_key(a);
                if a.0<new.len() && a.0!=at.0 {assert(new[a.0 as int]==pre[a.0 as int]);}
            }
        }
        if book.moves()!=oldmoves {
            assert(book.history().drop_last() =~= hist);assert(book.moves().drop_last() =~= oldmoves);
        }
    }
    result
}
}

verus! {
// This is the trial identity expected by the outer common-prefix test. The
// history-dependent environment and host must actually fit the emitted moves.
pub open spec fn trial<P:Primitives,N:Initiator,H:Handler>(
    book:Book<P,N,H>,env:j::Env<d::Public,()>,host:j::Host<d::Public,Action>,test:j::Test<d::Public>)
    ->j::Trial<d::Board,Event<P,N,H>,d::Public,(),Action> {
    j::Trial{env,host,test,state:book.initial(),tape:tape::events(book.moves())}
}
pub proof fn observer<P:Primitives,N:Initiator,H:Handler>(book:Book<P,N,H>,env:j::Env<d::Public,()>,
    host:j::Host<d::Public,Action>,test:j::Test<d::Public>)
    requires book.failure().is_none(),tape::choices(env,host,book.initial(),Seq::empty(),book.moves()),
    ensures j::bit(d::world(),trial(book,env,host,test))==if test(book.history()){1nat}else{0nat},
{
    tape::replay(env,host,book.initial(),Seq::empty(),book.moves(),Seq::empty());
    assert(Seq::empty()+book.history() =~= book.history());
    assert(tape::events(book.moves())+Seq::empty() =~= tape::events(book.moves()));
}
pub fn tested<P:Primitives,N:Initiator,H:Handler>(book:&Book<P,N,H>)->(r:Option<bool>)
    requires book.valid(),
    ensures r==if book.failure().is_some(){None}else{Some(tape::vote(book.history(),book.target(),book.status()))},
        forall|env:j::Env<d::Public,()>,host:j::Host<d::Public,Action>|
            r.is_some() && #[trigger] tape::choices(env,host,book.initial(),Seq::empty(),book.moves())
              ==> r.unwrap()==(j::bit(d::world(),trial(*book,env,host,
                     |h:j::History<d::Public>|tape::vote(h,book.target(),book.status())))==1),
{
    let r=book.decide();
    proof {
        assert forall|env:j::Env<d::Public,()>,host:j::Host<d::Public,Action>|
            r.is_some() && #[trigger] tape::choices(env,host,book.initial(),Seq::empty(),book.moves())
              implies r.unwrap()==(j::bit(d::world(),trial(*book,env,host,
                     |h:j::History<d::Public>|tape::vote(h,book.target(),book.status())))==1) by {
            observer(*book,env,host,|h:j::History<d::Public>|tape::vote(h,book.target(),book.status()));
        }
    }
    r
}
}
