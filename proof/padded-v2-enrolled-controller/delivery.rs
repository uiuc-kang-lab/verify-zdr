//! Poll one enrolled source and deliver its authentic completion directly to the original seat.
use crate::{causal_request as request, common, enrolled_reader as reader, notice_count,
    prompt_gate as gate, public_history as public, reserved_serial_controller as integrated,
    serial_controller as control, serial_work as work, ordinary, emission, serial_dispatch as dispatch, wire::Status, wire_gate::WireGate};
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};

verus! {

pub enum Read { Data(usize), Eof, Wait, Failed }
pub enum Outcome { Data(Seq<u8>), Eof, Wait, Failed }

pub open spec fn outcome(result:Read, bytes:Seq<u8>) -> Outcome {
    match result {
        Read::Data(n)=>Outcome::Data(bytes.take(n as int)),
        Read::Eof=>Outcome::Eof, Read::Wait=>Outcome::Wait, Read::Failed=>Outcome::Failed,
    }
}

pub trait Source {
    spec fn calls(&self) -> nat;
    spec fn next(&self) -> Outcome;
    fn read(&mut self,buffer:&mut [u8;64])->(result:Read)
        ensures result matches Read::Data(n) ==> 0<n<=64,
            outcome(result,final(buffer)@)==old(self).next(),
            final(self).calls()==old(self).calls()+1;
}

pub enum Disposition { Foreign, Closed, Read(reader::PollStatus) }

pub open spec fn bytes(o:Outcome)->nat { match o {Outcome::Data(b)=>b.len(),_=>0} }
pub open spec fn observed_read(p:reader::Poll)->Outcome {match p {
    reader::Poll::Bytes(b)=>Outcome::Data(b@),reader::Poll::Eof=>Outcome::Eof,
    reader::Poll::Wait=>Outcome::Wait,reader::Poll::Failed=>Outcome::Failed,
}}

pub open spec fn status(s:WireGate,o:Outcome)->Status {
    match o {
        Outcome::Wait=>s.current(),Outcome::Failed=>Status::Stopped,
        Outcome::Eof=>if s.current() is Complete {s.current()} else {Status::Stopped},
        Outcome::Data(b)=>if s.live() {crate::wire::classify(s.address(),s.input()+b)} else {Status::Stopped},
    }
}

pub open spec fn ready_event(s:WireGate,o:Outcome) -> Option<gate::Notice> {
    match (s.current(),o,status(s,o)) {
        (Status::Pending,Outcome::Data(_),Status::Complete(bit))=>Some(gate::Notice{session:0,accepted:bit}),
        _=>None,
    }
}

pub struct Ingress { gate:WireGate, address:u64, open:bool, aborted:bool }

impl Ingress {
    pub closed spec fn stream(&self)->WireGate { self.gate }
    pub closed spec fn address(&self)->u64 { self.address }
    pub closed spec fn aborted(&self)->bool { self.aborted }
    pub closed spec fn open(&self)->bool { self.open }
    pub open spec fn wants(&self,a:u64)->bool { self.open() && self.address()==a }
    pub open spec fn valid(&self,seen:bool)->bool {
        &&& self.stream().valid() && reader::funded(self.stream()) && self.address()==self.stream().address()
        &&& self.aborted() ==> !self.open()
        &&& self.open() ==> self.stream().live() && !(self.stream().current() is Stopped)
              && seen==(self.stream().current() is Complete)
    }

    pub open spec fn disposition(&self,a:u64,o:Outcome)->Disposition {
        if self.address()!=a {Disposition::Foreign}
        else if !self.open() {Disposition::Closed}
        else { Disposition::Read(match o {
            Outcome::Wait=>reader::PollStatus::Open,
            Outcome::Failed=>reader::PollStatus::Failed,
            Outcome::Eof=>if fault(self.stream(),o) {reader::PollStatus::Invalid} else {reader::PollStatus::Closed},
            Outcome::Data(_)=>if fault(self.stream(),o) {reader::PollStatus::Invalid} else {reader::PollStatus::Open},
        }) }
    }

    pub fn start(address:u64)->(s:Self)
        ensures s.valid(false),s.open(),!s.aborted(),s.address()==address,s.stream().input().len()==0,
    {
        Ingress{gate:WireGate::start(address),address,open:true,aborted:false}
    }

    pub fn poll<'a,T:public::ApplicationRow,R:Source,G>(
        &mut self, source:&mut R,address:u64, seat:&mut integrated::Integrated<'a,T>,
        Ghost(fixed):Ghost<control::Installed<G>>,Ghost(prior):Ghost<request::Journal>,Ghost(s):Ghost<common::State<G>>,
    ) -> (out:(Disposition,Ghost<Option<gate::Notice>>))
        requires old(self).valid(old(seat).seen()),old(seat).at(fixed,prior,s),
        ensures final(self).valid(final(seat).seen()),final(self).address()==old(self).address(),
            final(source).calls()==old(source).calls()+(if old(self).wants(address) {1nat} else {0nat}),
            !old(self).wants(address) ==> *final(source)==*old(source) && *final(seat)==*old(seat) && *final(self)==*old(self),
            out.0==old(self).disposition(address,old(source).next()),
            out.1@==if old(self).wants(address) {ready_event(old(self).stream(),old(source).next())} else {None},
            final(seat).at(fixed,match out.1@ {Some(n)=>work::append_notice(prior,n),None=>prior},s),
            final(seat).own_cache()==old(seat).own_cache(),
            final(self).aborted()==(old(self).aborted() || matches!(out.0,Disposition::Read(reader::PollStatus::Invalid)|Disposition::Read(reader::PollStatus::Failed))),
            final(seat).fuel()==old(seat).fuel(),final(seat).capacity()==old(seat).capacity(),
            final(seat).projection()==old(seat).projection(),
            out.1@ matches Some(n) ==> final(seat).slots()[0]==gate::Gate::Ready(n.accepted),
            final(self).aborted()==(old(self).aborted() || (old(self).wants(address) && fault(old(self).stream(),old(source).next()))),
            (out.0 is Foreign)==(address!=old(self).address()),
            (out.0 is Closed)==(address==old(self).address() && !old(self).open()),
            out.0 matches Disposition::Read(result) ==> final(self).open()==(result is Open),
            reader::within(reader::allowance(old(self).stream(),old(self).open()),
                if old(self).wants(address) {reader::Amount{bytes:bytes(old(source).next()),
                    positives:if old(source).next() is Data {1} else {0},notices:notice_count::count(out.1@)}} else {reader::zero()},
                reader::allowance(final(self).stream(),final(self).open())),
    {
        if address!=self.address { return (Disposition::Foreign,Ghost(None)); }
        if !self.open { return (Disposition::Closed,Ghost(None)); }
        let ghost input=source.next();
        let mut buffer=[0u8;64];
        let result=source.read(&mut buffer);
        let poll=match result {
            Read::Data(n)=>reader::Poll::Bytes(vstd::slice::slice_subrange(&buffer,0,n)),
            Read::Eof=>reader::Poll::Eof, Read::Wait=>reader::Poll::Wait, Read::Failed=>reader::Poll::Failed,
        };
        assert(observed_read(poll)==input);
        let (status,event)=reader::apply(&mut self.gate,poll);
        self.aborted=matches!(status,reader::PollStatus::Invalid|reader::PollStatus::Failed);
        self.open=matches!(status,reader::PollStatus::Open);
        let ghost delivered=event;
        if let Some(n)=event {
            let kept=seat.notice::<G>(n,Ghost(fixed),Ghost(prior),Ghost(s));
            assert(kept);
        }
        (Disposition::Read(status),Ghost(delivered))
    }

    fn permits(&self,address:u64)->(allowed:bool)
        ensures allowed==(address==self.address() && !self.aborted()),
    {
        address==self.address && !self.aborted
    }

    // The host action was already selected on the original public prefix.
    // This path is called only on its registered stock request route.
    pub fn stock<'a,T:public::ApplicationRow,R:Source,A:integrated::RuntimeAction,
        U:integrated::Router<'a,T,A,G>,D:Hash,P:Primitives,G>(
        &mut self, source:&mut R,address:u64,seat:&mut integrated::Integrated<'a,T>,router:&mut U,
        action:&A,signal:&[u8],observation:Option<public::Row<'a,T>>,
        Ghost(fixed):Ghost<control::Installed<G>>,Ghost(prior):Ghost<request::Journal>,
        Ghost(p):Ghost<common::Source<P,G>>,Ghost(s):Ghost<common::State<G>>,Ghost(epochs):Ghost<emission::Epochs>,
    ) -> (out:(Disposition,Option<(dispatch::Decision<'a>,work::CutWork,Ghost<request::Journal>)>))
        requires ({
            let choice=ordinary::choice(p,s.app);
            let event=if old(self).wants(address) {ready_event(old(self).stream(),old(source).next())} else {None};
            let typed=after_notice(prior,event);
            let n=common::step::<_,D,_,_>(control::lower(fixed,typed),fixed.word,epochs,p,s);
            &&& old(self).valid(old(seat).seen()) && old(seat).at(fixed,prior,s) && old(seat).fuel()>0
            &&& choice matches Some((_,sig,crate::raw_history::Choice::Original(act))) && {
                &&& sig==signal@ && action.choice()==choice.unwrap().2
                &&& !(act is Halt) && !(act matches crate::timed::Action::Ordinary(crate::schedule::Action::NextLaunch))
                &&& (fixed.request)(request::projected(prior),sig,act)==Some(0)
            }
            &&& (address==old(self).address() && !old(self).aborted()
                && !(old(self).open() && fault(old(self).stream(),old(source).next()))) ==> {
                &&& old(router).ready(fixed,s.own,request::projected(typed),signal@,choice.unwrap().2)
                &&& observation.is_some()==(s.app.history!=n.app.history)
                &&& observation matches Some(r) ==> r.model()==public::row(n.app.history.last())
            }
        }),
        ensures ({
            let event=if old(self).wants(address) {ready_event(old(self).stream(),old(source).next())} else {None};
            let typed=after_notice(prior,event);
            let program=control::lower(fixed,typed);
            let n=common::step::<_,D,_,_>(program,fixed.word,epochs,p,s);
            &&& final(self).valid(final(seat).seen())
            &&& final(source).calls()==old(source).calls()+(if old(self).wants(address) {1nat} else {0nat})
            &&& out.0==old(self).disposition(address,old(source).next())
            &&& out.1.is_some()==(address==old(self).address() && !final(self).aborted())
            &&& final(self).aborted()==(old(self).aborted() || (old(self).wants(address) && fault(old(self).stream(),old(source).next())))
            &&& final(seat).capacity()==old(seat).capacity()
            &&& match out.1 {
                None=>final(seat).at(fixed,typed,s) && final(seat).fuel()==old(seat).fuel(),
                Some((d,_,j))=>final(seat).at(fixed,j@,n) && final(seat).fuel()+1==old(seat).fuel()
                      && dispatch::move_of(d)==dispatch::original_move(program,fixed.word,request::projected(typed),s.own,ordinary::choice(p,s.app))
                      && n.own==dispatch::append(s.own,d),
            }
        }),
    {
        let (disposition,event)=self.poll::<T,R,G>(source,address,seat,Ghost(fixed),Ghost(prior),Ghost(s));
        if !self.permits(address) { return (disposition,None); }
        let ghost typed=after_notice(prior,event@);
        let out=seat.advance::<A,U,D,P,G>(router,action,signal,observation,Ghost(fixed),Ghost(typed),Ghost(p),Ghost(s),Ghost(epochs));
        (disposition,Some(out))
    }
}

pub open spec fn after_notice(prior:request::Journal,event:Option<gate::Notice>)->request::Journal {
    match event {Some(n)=>work::append_notice(prior,n),None=>prior}
}
pub open spec fn fault(s:WireGate,o:Outcome)->bool {
    match o {
        Outcome::Failed=>true,Outcome::Wait=>false,
        Outcome::Data(_)=>status(s,o) is Stopped,
        Outcome::Eof=>s.current() is Pending && s.input().len()>0,
    }
}

} // verus!
