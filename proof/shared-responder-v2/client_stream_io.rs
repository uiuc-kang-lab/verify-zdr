//! The ten I/O calls of effects::connect, including their unreturned prefixes.
use confined_boundary::offer;
use vstd::prelude::*;
use wire_origin::Flight;

verus! {
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Phase {ChallengeHeader,ChallengeBody,ChallengeFlush,OfferHeader,OfferBody,
    Approve,First,FirstHeader,FirstBody,FirstFlush,SecondHeader,SecondBody,Finish,Connected,Closed}
pub enum Query {Read(usize),Write(Vec<u8>),Flush}
pub enum Action {Enter,Read(Vec<u8>),Write(usize),Return(bool)}
pub enum Event {Enter(Query),Read(Vec<u8>),Write(Vec<u8>),Return(bool)}
pub enum Q {Read(usize),Write(Seq<u8>),Flush}
pub enum E {Enter(Q),Read(Seq<u8>),Write(Seq<u8>),Return(bool)}
pub open spec fn query_view(q:Query)->Q {
    match q {Query::Read(n)=>Q::Read(n),Query::Write(b)=>Q::Write(b@),Query::Flush=>Q::Flush}
}
pub open spec fn observed(e:Event)->E {
    match e {Event::Enter(q)=>E::Enter(query_view(q)),Event::Read(b)=>E::Read(b@),Event::Write(b)=>E::Write(b@),Event::Return(ok)=>E::Return(ok)}
}
pub struct StreamView {
    pub phase:Phase,pub nonce:[u8;32],pub capacity:usize,pub first:Flight,pub size:usize,
    pub failed_io:bool,pub active:bool,pub cursor:usize,pub input:Seq<u8>,
}
pub open spec fn query(v:StreamView)->Option<Q> {
    match v.phase {
        Phase::ChallengeHeader=>Some(Q::Write(offer::word_bytes(32))),
        Phase::FirstHeader=>Some(Q::Write(offer::word_bytes(48))),
        Phase::ChallengeBody=>Some(Q::Write(v.nonce@)),Phase::FirstBody=>Some(Q::Write(v.first@)),
        Phase::ChallengeFlush|Phase::FirstFlush=>Some(Q::Flush),
        Phase::OfferHeader|Phase::SecondHeader=>Some(Q::Read(4)),
        Phase::OfferBody|Phase::SecondBody=>Some(Q::Read(v.size)),_=>None,
    }
}
pub open spec fn valid(v:StreamView)->bool {
    &&& (v.failed_io ==> v.phase==Phase::Closed)
    &&& (!v.active ==> v.cursor==0)
    &&& (query(v) matches Some(Q::Write(b)) ==> v.cursor<=b.len())
    &&& (query(v) matches Some(Q::Read(n)) ==> v.cursor==0 && v.input.len()<=n && (!v.active ==> v.input.len()==0))
    &&& (query(v).is_none() ==> !v.active)
    &&& (v.phase==Phase::Approve ==> 0<v.size<=16560 && v.size<=v.capacity && v.size==v.input.len())
    &&& (v.phase==Phase::Finish ==> v.input.len()==48)
    &&& (v.phase==Phase::OfferBody ==> 0<v.size<=16560 && v.size<=v.capacity)
    &&& (v.phase==Phase::SecondBody ==> 0<v.size<=48)
}
pub open spec fn accepted(v:StreamView,a:Action)->Option<E> {
    let q=query(v);
    if q.is_none(){None} else {
        match (a,q.unwrap()){
            (Action::Enter,q) if !v.active=>Some(E::Enter(q)),
            (Action::Read(b),Q::Read(n)) if v.active && 0<b.len() && v.input.len()+b.len()<=n=>Some(E::Read(b@)),
            (Action::Write(n),Q::Write(b)) if v.active && 0<n && v.cursor+n<=b.len()=>
                Some(E::Write(b.subrange(v.cursor as int,v.cursor+n))),
            (Action::Return(ok),Q::Write(b)) if v.active && (!ok || v.cursor==b.len())=>Some(E::Return(ok)),
            (Action::Return(ok),Q::Read(n)) if v.active && (ok==(v.input.len()==n))=>Some(E::Return(ok)),
            (Action::Return(ok),Q::Flush) if v.active=>Some(E::Return(ok)),_=>None,
        }
    }
}
pub open spec fn header(v:StreamView)->bool {v.phase==Phase::OfferHeader || v.phase==Phase::SecondHeader}
pub open spec fn after_return(v:StreamView,ok:bool)->Phase {
    if !ok {Phase::Closed} else {match v.phase {
        Phase::ChallengeHeader=>Phase::ChallengeBody,Phase::ChallengeBody=>Phase::ChallengeFlush,Phase::ChallengeFlush=>Phase::OfferHeader,
        Phase::OfferHeader=>{let n=offer::word(v.input,0);if 0<n<=16560 && n<=v.capacity {Phase::OfferBody}else{Phase::Closed}},
        Phase::OfferBody=>Phase::Approve,Phase::FirstHeader=>Phase::FirstBody,Phase::FirstBody=>Phase::FirstFlush,Phase::FirstFlush=>Phase::SecondHeader,
        Phase::SecondHeader=>{let n=offer::word(v.input,0);if 0<n<=48 {Phase::SecondBody}else{Phase::Closed}},
        Phase::SecondBody=>if v.size==48 {Phase::Finish}else{Phase::Closed},_=>Phase::Closed,
    }}
}
pub open spec fn next(v:StreamView,event:Option<E>)->StreamView {
    match event {
        None=>v,Some(E::Enter(_))=>StreamView{active:true,..v},Some(E::Read(b))=>StreamView{input:v.input+b,..v},
        Some(E::Write(b))=>StreamView{cursor:(v.cursor+b.len()) as usize,..v},
        Some(E::Return(ok))=>{
            let phase=after_return(v,ok);
            StreamView{phase,failed_io:!ok,active:false,cursor:0,
                size:if header(v)&&ok {offer::word(v.input,0) as usize}else{v.size},
                input:if phase==Phase::Approve || phase==Phase::Finish {v.input}else{Seq::empty()},..v}
        },
    }
}
pub struct Stream {
    phase:Phase,nonce:[u8;32],capacity:usize,first:Flight,size:usize,
    failed_io:bool,active:bool,cursor:usize,input:Vec<u8>,
}
impl Stream {
    pub closed spec fn view(&self)->StreamView {StreamView{phase:self.phase,nonce:self.nonce,capacity:self.capacity,first:self.first,
        size:self.size,failed_io:self.failed_io,active:self.active,cursor:self.cursor,input:self.input@}}
    pub fn new(nonce:[u8;32],capacity:usize)->(s:Self)
        ensures valid(s.view()),s.view().phase==Phase::ChallengeHeader,s.view().nonce==nonce,s.view().capacity==capacity,!s.view().active,
    {Self{phase:Phase::ChallengeHeader,nonce,capacity,first:[0;48],size:0,failed_io:false,active:false,cursor:0,input:Vec::new()}}
    pub fn phase(&self)->(p:Phase) ensures p==self.view().phase,{self.phase}
    pub fn failed_io(&self)->(failed:bool) ensures failed==self.view().failed_io,{self.failed_io}
    pub fn offer(&self)->(v:(&[u8;32],&[u8])) requires self.view().phase==Phase::Approve,
        ensures *v.0==self.view().nonce,v.1@==self.view().input,
    {(&self.nonce,&self.input)}
    pub fn second(&self)->(v:Flight) requires valid(self.view()),self.view().phase==Phase::Finish,
        ensures v@==self.view().input,
    {let mut v=[0;48];v.copy_from_slice(&self.input);v}
    pub fn approved(&mut self,ok:bool) requires valid(old(self).view()),old(self).view().phase==Phase::Approve,
        ensures final(self).view()==(StreamView{phase:if ok {Phase::First}else{Phase::Closed},input:Seq::empty(),..old(self).view()}),valid(final(self).view()),
    {self.input=Vec::new();self.phase=if ok{Phase::First}else{Phase::Closed};}
    pub fn publish(&mut self,f:Option<Flight>) requires valid(old(self).view()),old(self).view().phase==Phase::First,
        ensures valid(final(self).view()),final(self).view()==match f {
            Some(first)=>StreamView{phase:Phase::FirstHeader,first,..old(self).view()},None=>StreamView{phase:Phase::Closed,..old(self).view()}},
    {match f{Some(first)=>{self.first=first;self.phase=Phase::FirstHeader;},None=>self.phase=Phase::Closed}}
    pub fn finish(&mut self,ok:bool) requires valid(old(self).view()),old(self).view().phase==Phase::Finish,
        ensures valid(final(self).view()),final(self).view()==(StreamView{phase:if ok{Phase::Connected}else{Phase::Closed},..old(self).view()}),
    {self.phase=if ok{Phase::Connected}else{Phase::Closed};}

    fn outgoing(&self)->(s:&[u8])
        ensures query(self.view()) matches Some(Q::Write(b)) ==> s@==b,
    {
        proof {
            assert([0u8,0,0,32]@ =~= offer::word_bytes(32)) by (compute);
            assert([0u8,0,0,48]@ =~= offer::word_bytes(48)) by (compute);
        }
        match self.phase {
            Phase::ChallengeHeader=>&[0,0,0,32],Phase::FirstHeader=>&[0,0,0,48],
            Phase::ChallengeBody=>&self.nonce,Phase::FirstBody=>&self.first,_=>&[],
        }
    }
    fn call(&self)->(q:Option<Query>)
        ensures q.is_some()==query(self.view()).is_some(),q matches Some(r) ==> Some(query_view(r))==query(self.view()),
    {
        match self.phase {
            Phase::ChallengeHeader|Phase::ChallengeBody|Phase::FirstHeader|Phase::FirstBody=>{
                let s=self.outgoing();let mut bytes=Vec::new();bytes.extend_from_slice(s);assert(bytes@ =~= s@);Some(Query::Write(bytes))
            },
            Phase::ChallengeFlush|Phase::FirstFlush=>Some(Query::Flush),
            Phase::OfferHeader|Phase::SecondHeader=>Some(Query::Read(4)),
            Phase::OfferBody|Phase::SecondBody=>Some(Query::Read(self.size)),_=>None,
        }
    }
    fn returned(&mut self,ok:bool)
        requires valid(old(self).view()),accepted(old(self).view(),Action::Return(ok)).is_some(),
        ensures final(self).view()==next(old(self).view(),Some(E::Return(ok))),valid(final(self).view()),
    {
        let ghost v=self.view();
        self.phase=if !ok{Phase::Closed}else{
            match self.phase{
                Phase::ChallengeHeader=>Phase::ChallengeBody,Phase::ChallengeBody=>Phase::ChallengeFlush,Phase::ChallengeFlush=>Phase::OfferHeader,
                Phase::FirstHeader=>Phase::FirstBody,Phase::FirstBody=>Phase::FirstFlush,Phase::FirstFlush=>Phase::SecondHeader,
                Phase::OfferHeader=>{
                    self.size=offer::read_word(&self.input,0) as usize;
                    assert(self.size as int==offer::word(v.input,0));
                    if self.size>0 && self.size<=16560 && self.size<=self.capacity {Phase::OfferBody}else{Phase::Closed}
                },
                Phase::SecondHeader=>{
                    self.size=offer::read_word(&self.input,0) as usize;
                    assert(self.size as int==offer::word(v.input,0));
                    if self.size>0 && self.size<=48 {Phase::SecondBody}else{Phase::Closed}
                },
                Phase::OfferBody=>Phase::Approve,Phase::SecondBody=>if self.size==48{Phase::Finish}else{Phase::Closed},_=>Phase::Closed,
            }
        };
        assert(self.phase==after_return(v,ok));
        assert(self.size==next(v,Some(E::Return(ok))).size);
        if !matches!(self.phase,Phase::Approve|Phase::Finish){self.input=Vec::new();}
        self.failed_io=!ok;self.active=false;self.cursor=0;
    }
    pub fn step(&mut self,a:Action)->(out:Option<Event>)
        requires valid(old(self).view()),
        ensures valid(final(self).view()),out.is_some()==accepted(old(self).view(),a).is_some(),
            out matches Some(e) ==> accepted(old(self).view(),a)==Some(observed(e)),
            final(self).view()==next(old(self).view(),accepted(old(self).view(),a)),
    {
        if let Action::Enter=a {
            if self.active{return None;}
            let q=self.call()?;self.active=true;return Some(Event::Enter(q));
        }
        if !self.active{return None;}
        match a{
            Action::Enter=>None,
            Action::Read(b)=>{
                let n=match self.phase{Phase::OfferHeader|Phase::SecondHeader=>4,Phase::OfferBody|Phase::SecondBody=>self.size,_=>return None};
                if b.len()==0 || b.len()>n-self.input.len(){return None;}
                self.input.extend_from_slice(&b);assert(self.input@ =~= old(self).input@+b@);Some(Event::Read(b))
            },
            Action::Write(n)=>{
                if !matches!(self.phase,Phase::ChallengeHeader|Phase::ChallengeBody|Phase::FirstHeader|Phase::FirstBody){return None;}
                let body=self.outgoing();
                if n==0 || n>body.len()-self.cursor{return None;}
                let mut bytes=Vec::new();bytes.extend_from_slice(&body[self.cursor..self.cursor+n]);
                assert(bytes@ =~= body@.subrange(self.cursor as int,self.cursor+n));
                self.cursor+=n;Some(Event::Write(bytes))
            },
            Action::Return(ok)=>{
                let legal=match self.phase {
                    Phase::OfferHeader|Phase::SecondHeader=>ok==(self.input.len()==4),
                    Phase::OfferBody|Phase::SecondBody=>ok==(self.input.len()==self.size),
                    Phase::ChallengeHeader|Phase::ChallengeBody|Phase::FirstHeader|Phase::FirstBody=>!ok||self.cursor==self.outgoing().len(),
                    Phase::ChallengeFlush|Phase::FirstFlush=>true,_=>false,
                };
                if !legal{return None;}
                self.returned(ok);Some(Event::Return(ok))
            },
        }
    }
}
}
