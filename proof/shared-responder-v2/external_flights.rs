//! The external second flight stays with its issuing run through socket returns.
//! Only the protected application takes the one-use peer after the flush.
use application_frame::{self as frame, Transfer, WriteStatus};
use run_custody::{ApplicationRoute, Exchange, Writing};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Phase { Header, Body, Flush, Flushed, Failed, Taken }

pub struct Flight<R:ApplicationRoute> {
    context:usize, cursor:usize, phase:Phase, pending:Option<Writing<R>>, birth:Ghost<Writing<R>>,
}
impl<R:ApplicationRoute> Flight<R> {
    pub closed spec fn id(&self)->usize {self.context}
    pub closed spec fn offset(&self)->usize {self.cursor}
    pub closed spec fn phase(&self)->Phase {self.phase}
    pub closed spec fn origin(&self)->Writing<R> {self.birth@}
    pub open spec fn wire(&self)->Seq<u8> {frame::frame(self.origin().material().second@)}
    pub open spec fn limit(&self)->int {
        match self.phase(){Phase::Header=>4,Phase::Body=>52,_=>self.offset() as int}
    }
    pub closed spec fn sound(&self)->bool {
        let o=self.origin();
        &&& o.valid() && o.provenance() && o.id()==self.id() && self.wire().len()==52
        &&& self.offset()<=52
        &&& (self.phase()==Phase::Header ==> self.offset()<=4)
        &&& (self.phase()==Phase::Body ==> self.offset()>=4)
        &&& (matches!(self.phase(),Phase::Flush|Phase::Flushed|Phase::Taken) ==> self.offset()==52)
        &&& self.pending.is_none()==matches!(self.phase(),Phase::Failed|Phase::Taken)
        &&& self.pending matches Some(w) ==> {
            &&& w.valid() && w.provenance() && w.source()==o.source() && w.epoch()==o.epoch() && w.route()==o.route()
            &&& w.material()==o.material() && w.id()==o.id() && w.first()==o.first()
            &&& w.writer().wire()==self.wire() && w.writer().cursor()==self.offset()
            &&& w.writer().state()==if self.offset()==52{WriteStatus::Complete}else{WriteStatus::Pending}
        }
    }
    pub proof fn facts(&self)
        requires self.sound(),
        ensures self.origin().provenance(),self.origin().id()==self.id(),
            self.phase()==Phase::Flushed ==> self.offset()==52,
    {}
    pub fn new(context:usize,w:Writing<R>)->(f:Self)
        requires w.valid(),w.provenance(),w.id()==context,w.writer().cursor()==0,w.writer().state()==WriteStatus::Pending,
        ensures f.sound(),f.id()==context,f.phase()==Phase::Header,f.offset()==0,f.origin()==w,
    {
        proof{w.frame_form();}
        Flight{context,cursor:0,phase:Phase::Header,birth:Ghost(w),pending:Some(w)}
    }
    pub fn context(&self)->(c:usize) ensures c==self.id(),{self.context}
    pub fn status(&self)->(p:Phase) ensures p==self.phase(),{self.phase}
    pub fn bytes(&mut self,n:usize)->(b:Vec<u8>)
        requires old(self).sound(),
        ensures final(self).sound(),final(self).origin()==old(self).origin(),final(self).id()==old(self).id(),
            final(self).phase()==old(self).phase(),final(self).offset() as int==old(self).offset() as int+b.len(),
            b.len()==if n<=old(self).limit()-old(self).offset(){n as int}else{0int},
            b@==old(self).wire().subrange(old(self).offset() as int,final(self).offset() as int),
    {
        let limit=match self.phase {Phase::Header=>4,Phase::Body=>52,_=>self.cursor};
        let mut out=Vec::new();
        if 0<n && n<=limit-self.cursor {
            let w=self.pending.as_mut().unwrap();
            let piece=w.advance(Transfer::Progress(n));
            out.extend_from_slice(piece);
            assert(out@ =~= piece@);
            proof{w.frame_form();}
            self.cursor+=n;
        } else {
            assert(out@ =~= self.wire().subrange(self.cursor as int,self.cursor as int));
        }
        out
    }
    pub fn returned(&mut self,ok:bool)->(applied:bool)
        requires old(self).sound(),
        ensures final(self).sound(),final(self).origin()==old(self).origin(),final(self).id()==old(self).id(),
            final(self).offset()==old(self).offset(),
            applied==(matches!(old(self).phase(),Phase::Header|Phase::Body|Phase::Flush)
                && (!ok || old(self).offset()==old(self).limit())),
            final(self).phase()==if !applied{old(self).phase()}else if !ok{Phase::Failed}else{
                match old(self).phase(){Phase::Header=>Phase::Body,Phase::Body=>Phase::Flush,_=>Phase::Flushed}},
    {
        if !matches!(self.phase,Phase::Header|Phase::Body|Phase::Flush){return false;}
        if !ok {self.pending=None;self.phase=Phase::Failed;return true;}
        match self.phase {
            Phase::Header if self.cursor==4=>self.phase=Phase::Body,
            Phase::Body if self.cursor==52=>self.phase=Phase::Flush,
            Phase::Flush=>self.phase=Phase::Flushed,
            _=>return false,
        }
        true
    }
    pub fn take(&mut self,choice:R::Selection)->(p:Option<R::Peer>)
        requires old(self).sound(),
        ensures final(self).sound(),final(self).id()==old(self).id(),final(self).origin()==old(self).origin(),
            final(self).offset()==old(self).offset(),
            final(self).phase()==if old(self).phase()==Phase::Flushed{Phase::Taken}else{old(self).phase()},
            p.is_some()==(old(self).phase()==Phase::Flushed && (old(self).origin().epoch() matches Some(e) && R::allowed(e,choice))),
            p matches Some(peer) ==> R::linked(old(self).origin().epoch().unwrap(),choice,old(self).origin().material(),peer),
    {
        if !matches!(self.phase,Phase::Flushed){return None;}
        self.phase=Phase::Taken;
        self.pending.take().unwrap().flush(true,choice)
    }
}

pub struct Flights<R:ApplicationRoute>{rows:Vec<Flight<R>>}
impl<R:ApplicationRoute> Flights<R> {
    pub closed spec fn all(&self)->Seq<Flight<R>>{self.rows@}
    pub open spec fn ids(&self)->Seq<usize>{self.all().map(|_:int,f:Flight<R>|f.id())}
    pub open spec fn valid(&self,raw:Seq<Exchange>)->bool {
        &&& self.ids().no_duplicates()
        &&& forall|i:int| 0<=i<self.all().len() ==> {
            let f=#[trigger] self.all()[i]; f.sound() && f.origin().source().is_prefix_of(raw)
        }
    }
    pub fn new()->(b:Self) ensures b.all().len()==0,b.valid(Seq::empty()),{Self{rows:Vec::new()}}
    pub proof fn extend(&self,a:Seq<Exchange>,b:Seq<Exchange>)
        requires self.valid(a),a.is_prefix_of(b),
        ensures self.valid(b),
    {
        assert forall|i:int| 0<=i<self.all().len() implies ({
            let f=#[trigger] self.all()[i]; f.sound() && f.origin().source().is_prefix_of(b)
        }) by {
            let s=self.all()[i].origin().source();
            assert forall|j:int| 0<=j<s.len() implies s[j]==b[j] by {assert(s[j]==a[j]);}
        }
    }
    pub open spec fn at(&self,c:usize)->Option<Flight<R>>{
        match self.ids().index_of_first(c){Some(i)=>Some(self.all()[i]),None=>None}
    }
    pub fn index(&self,c:usize)->(o:Option<usize>)
        ensures self.ids().index_of_first(c)==match o {Some(i)=>Some(i as int),None=>None},
            o matches Some(i) ==> i<self.all().len() && self.all()[i as int].id()==c,
            o.is_some()==self.ids().contains(c),
    {
        proof{self.ids().index_of_first_ensures(c);}
        let mut k=0;
        while k<self.rows.len()
            invariant k<=self.rows.len(), forall|i:int| 0<=i<k ==> #[trigger] self.ids()[i]!=c,
            decreases self.rows.len()-k,
        {
            if self.rows[k].context()==c {
                assert(self.ids()[k as int]==c);
                assert(self.ids().contains(c));
                proof {self.ids().index_of_first_ensures(c);}
                assert(self.ids().index_of_first(c).is_some());
                let ghost first=self.ids().index_of_first(c).unwrap();
                assert(first<=k) by {if first>k {assert(self.ids()[k as int]!=c);}}
                assert(k<=first) by {if k>first {assert(self.ids()[first]!=c);}}
                return Some(k);
            }
            k+=1;
        }
        proof{self.ids().index_of_first_ensures(c);}
        None
    }
    pub fn attach(&mut self,c:usize,w:Writing<R>,Ghost(raw):Ghost<Seq<Exchange>>)
        requires old(self).valid(raw),!old(self).ids().contains(c),w.source()==raw,w.valid(),w.provenance(),
            w.id()==c,w.writer().cursor()==0,w.writer().state()==WriteStatus::Pending,
        ensures final(self).valid(raw),final(self).all()==old(self).all().push(final(self).all().last()),
            final(self).at(c) matches Some(f) && f.origin()==w && f.phase()==Phase::Header && f.offset()==0,
    {
        self.rows.push(Flight::new(c,w));
        assert(self.ids() =~= old(self).ids().push(c));
        assert(self.ids().no_duplicates());
        proof{self.ids().index_of_first_ensures(c);}
        assert(self.ids()[old(self).all().len() as int]==c);
        assert(self.ids().contains(c));
        let ghost i=self.ids().index_of_first(c).unwrap();
        proof {if i<old(self).all().len(){assert(old(self).ids()[i]==c);assert(old(self).ids().contains(c));}}
    }
    pub fn get(&self,i:usize)->(f:&Flight<R>)
        requires i<self.all().len(),ensures *f==self.all()[i as int],{&self.rows[i]}
    pub fn edit(&mut self,i:usize)->(f:&mut Flight<R>)
        requires i<old(self).all().len(),
        ensures *f==old(self).all()[i as int],
            final(self).all()==old(self).all().update(i as int,*final(f)),
    {&mut self.rows[i]}
    pub proof fn kept(&self,prior:&Self,raw:Seq<Exchange>,i:usize)
        requires prior.valid(raw),i<prior.all().len(),self.all()==prior.all().update(i as int,self.all()[i as int]),
            self.all()[i as int].id()==prior.all()[i as int].id(),self.all()[i as int].sound(),
            self.all()[i as int].origin()==prior.all()[i as int].origin(),
        ensures self.valid(raw),self.ids()==prior.ids(),
    {assert(self.ids() =~= prior.ids());}
}
}
