//! Returned private CLI reads at the addressed application's actual prompt operation.
use cli_input::{Cut, Reader, MAX_TOKENS};
use cli_input::prompt_read_cuts;
use client_stream::Endpoint;
use confined_boundary::{client::Primitives, prompt::{Source,ReadStep}};
use issued_outputs::RawPort;
use owned_application::{Checkpoint, Sessions, borrowed_ideal_receipt::late_private_port::{
    self as late, Deferred, PromptResult, PromptSource,
}};
#[cfg(verus_keep_ghost)]
use owned_application::borrowed_ideal_receipt::late_private_port::InputState;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub open spec fn admits(upper:u32,tokens:usize)->bool {
    1<=upper<=MAX_TOKENS && (1<=tokens<=MAX_TOKENS ==> tokens<=upper)
}

// Each returned stock read uses the same caller-owned input stream. The loan
// lets its existing Reader maintain an invocation-local erased journal.
struct Loan<'a,S:Source> { input:&'a mut S }
impl<'a,S:Source> Source for Loan<'a,S> {
    type Error=S::Error;
    closed spec fn received(&self)->Seq<u8> { self.input.received() }
    closed spec fn eof_count(&self)->nat { self.input.eof_count() }
    closed spec fn errors(&self)->Seq<S::Error> { self.input.errors() }
    fn read(&mut self,dst:&mut[u8])->(step:ReadStep<S::Error>) { self.input.read(dst) }
}

struct Journal<E,const U:u32> {
    tokens:usize,
    #[allow(dead_code)] events:Ghost<Seq<Cut>>,
    #[allow(dead_code)] traces:Ghost<Seq<Seq<prompt_read_cuts::Call<E>>>>,
}
impl<E,const U:u32> Journal<E,U> {
    #[verifier::type_invariant]
    spec fn wf(&self)->bool {
        &&& admits(U,self.tokens)
        &&& self.events@.len()==self.traces@.len()
        &&& forall|i:int| 0<=i<self.events@.len() ==> (#[trigger] self.events@[i]).tokens==self.tokens
        &&& forall|i:int| 0<=i<self.events@.len()
            ==> prompt_read_cuts::matches_cut(#[trigger] self.traces@[i],self.events@[i])
    }
}

pub struct BudgetReader<S:Source,const U:u32> { input:S, journal:Journal<S::Error,U> }
impl<S:Source,const U:u32> BudgetReader<S,U> {
    pub closed spec fn tokens(&self)->usize { self.journal.tokens }
    pub closed spec fn events(&self)->Seq<Cut> { self.journal.events@ }
    pub closed spec fn traces(&self)->Seq<Seq<prompt_read_cuts::Call<S::Error>>> { self.journal.traces@ }
    pub closed spec fn input(&self)->S { self.input }

    /// Valid budgets exceeding the experiment's fixed ceiling are outside its
    /// population. Invalid stock budgets still enter the normal CLI rejection path.
    pub fn new(input:S,tokens:usize)->(out:Option<Self>)
        ensures out.is_some()==admits(U,tokens), out matches Some(s) ==> ({
            &&& s.input()==input && s.tokens()==tokens
            &&& s.events().len()==0 && s.traces().len()==0
        }),
    {
        if U==0 || U>MAX_TOKENS as u32 || (tokens>=1 && tokens<=MAX_TOKENS && tokens>U as usize) {
            return None;
        }
        Some(Self{input,journal:Journal{tokens,events:Ghost(Seq::empty()),traces:Ghost(Seq::empty())}})
    }
}

impl<S:Source,const U:u32> PromptSource for BudgetReader<S,U> {
    open spec fn returns(&self)->Seq<Option<Seq<u8>>> {
        self.events().map(|_:int,c:Cut| c.record())
    }

    fn finish(&mut self)->(r:Option<Vec<u8>>) {
        proof {use_type_invariant(&self.journal);}
        let tokens=self.journal.tokens;
        let ghost past=self.events();
        let ghost earlier=self.traces();
        let mut reader=Reader::new(Loan{input:&mut self.input},tokens);
        let r=reader.read();
        let ghost cut=reader.events().last();
        let ghost calls=reader.traces().last();
        proof {
            reader.trace_for(0);
            assert forall|i:int| 0<=i<past.push(cut).len()
                implies (#[trigger] past.push(cut)[i]).tokens==tokens by {
                if i<past.len(){assert(past.push(cut)[i]==past[i]);}
            }
            assert forall|i:int| 0<=i<past.push(cut).len()
                implies prompt_read_cuts::matches_cut(#[trigger] earlier.push(calls)[i],past.push(cut)[i]) by {
                if i<past.len(){assert(earlier.push(calls)[i]==earlier[i] && past.push(cut)[i]==past[i]);}
            }
        }
        self.journal=Journal{tokens,events:Ghost(past.push(cut)),traces:Ghost(earlier.push(calls))};
        assert(self.returns() =~= old(self).returns().push(cut.record()));
        r
    }
}

/// A witness is kept on the private proof side. Its stored address refers to the
/// seat and approved endpoint at read time. Later use requires their continuity.
pub ghost struct ReturnedRead<const U:u32> {
    pub socket:usize, pub home:nat, pub endpoint:Endpoint, pub ordinal:nat, pub cut:Cut,
}

pub fn prompt<'p,'b,C:Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,S:Source,const U:u32>(
    app:&mut Sessions<'p,C,N,R,H,Deferred<'b>>,socket:usize,source:&mut BudgetReader<S,U>,
)->(out:(PromptResult,Ghost<Option<ReturnedRead<U>>>))
    requires old(app).valid(),
    ensures final(app).valid(),final(app).hub()==old(app).hub(), final(app).seats().len()==old(app).seats().len(),
        forall|i:int| 0<=i<old(app).seats().len() && i!=socket
            ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        (out.0==PromptResult::Waiting)==(socket>=old(app).seats().len()
            || old(app).hub().slots()[socket as int].view().phase!=client_stream_io::Phase::Connected),
        (out.0==PromptResult::Already)==(socket<old(app).seats().len()
            && old(app).hub().slots()[socket as int].view().phase==client_stream_io::Phase::Connected
            && old(app).seats()[socket as int].port().state()!=InputState::Waiting),
        out.1@.is_none()==(out.0==PromptResult::Waiting || out.0==PromptResult::Already),
        out.1@.is_none() ==> *final(source)==*old(source) && final(app).seats()==old(app).seats(),
        out.1@ matches Some(w) ==> ({
            let r=*final(source);let seat=final(app).seats()[socket as int];
            &&& w.socket==socket && w.home==seat.home() && w.home==old(app).seats()[socket as int].home()
            &&& w.home==seat.port().socket() && w.home==old(app).seats()[socket as int].port().socket()
            &&& late::authenticated(*old(app),socket,w.endpoint) && late::authenticated(*final(app),socket,w.endpoint)
            &&& w.ordinal==old(source).events().len() && r.events().len()==w.ordinal+1
            &&& w.cut==r.events().last() && w.cut.record()==seat.port().body()
            &&& admits(U,w.cut.tokens) && w.cut.tokens==r.tokens()
            &&& r.traces().len()==r.events().len() && prompt_read_cuts::matches_cut(r.traces().last(),w.cut)
            &&& final(source).returns()==old(source).returns().push(w.cut.record())
            &&& (out.0==PromptResult::Ready)==(seat.port().state()==InputState::Ready)
            &&& (out.0==PromptResult::Oversize)==(seat.port().state()==InputState::Oversize)
            &&& (out.0==PromptResult::Stopped)==(seat.port().state()==InputState::Stopped)
            &&& (out.0==PromptResult::Stopped)==w.cut.record().is_none()
            &&& w.cut.record() matches Some(b) ==> (
                (out.0==PromptResult::Ready)==(b.len()<=w.endpoint.request)
                && (out.0==PromptResult::Oversize)==(b.len()>w.endpoint.request)
                && confined_boundary::records::token_count(b)==w.cut.tokens && w.cut.tokens<=U)
        }),
{
    let r=late::prompt(app,socket,source);
    if matches!(r,PromptResult::Waiting|PromptResult::Already) {
        return (r,Ghost(None));
    }
    let ghost seat=app.seats()[socket as int];
    let ghost cut=source.events().last();
    let ghost ep=choose|e:Endpoint| late::authenticated(*old(app),socket,e)
        && (seat.port().body() matches Some(b) ==> (r==PromptResult::Ready)==(b.len()<=e.request));
    proof {
        use_type_invariant(&source.journal);
        assert(seat.valid::<C>(app.log()));
        assert(old(app).seats()[socket as int].valid::<C>(old(app).log()));
        assert(source.returns().len()==source.events().len());
        assert(source.returns().last()==cut.record());
        assert(cut==source.events()[source.events().len() as int-1]);
        assert(source.traces().last()==source.traces()[source.events().len() as int-1]);
        if let Some(b)=cut.record() {
            assert(1<=cut.tokens<=MAX_TOKENS);
            crate::client::returned_body(cut,b,U);
        }
    }
    (r,Ghost(Some(ReturnedRead{socket,home:seat.home(),endpoint:ep,ordinal:old(source).events().len(),cut})))
}
}
