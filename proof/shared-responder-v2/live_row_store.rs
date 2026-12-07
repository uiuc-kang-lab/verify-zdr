//! The live dispatcher lends one concrete row to each in-progress operation.
use super::*;
use vstd::prelude::*;

verus! {
pub(crate) enum Row<'run,S:measured_server::Primitives,K:nk::Primitives,F:Handler> {
    Closed,
    Offered(usize,ReservedSource<'run>,owned::SourceOffered<'run,S,F>),
    Prepared(usize,ReservedSource<'run>,owned::SourceSecond<'run,S,K,F>),
    Bound(usize,bool,BoundSource<'run,S,K,F>),
}
pub(crate) enum Next<'run>{Open,Prepare(ReservedSource<'run>),Bind(ReservedSource<'run>)}
pub(crate) struct Place<'a,'run,S:measured_server::Primitives,K:nk::Primitives,F:Handler>{
    row:&'a mut Row<'run,S,K,F>,slot:usize,ctx:usize,next:Next<'run>,
}
pub(crate) struct Rows<'run,S:measured_server::Primitives,K:nk::Primitives,F:Handler>{
    rows:Vec<Row<'run,S,K,F>>,
}
impl<'a,'run,S:measured_server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,F:Handler>
    Place<'a,'run,S,K,F>{
    pub(crate) closed spec fn state(&self)->Row<'run,S,K,F>{*self.row}
    #[verifier::prophetic]
    pub(crate) closed spec fn returned(self)->Row<'run,S,K,F>{*final(self.row)}
    pub(crate) closed spec fn address(&self)->(usize,usize){(self.slot,self.ctx)}
    pub(crate) closed spec fn next(&self)->Next<'run>{self.next}

    pub(crate) fn abandon(self) ensures self.returned()==self.state(), {}

    pub(crate) fn opened(self,r:ReservedSource<'run>,o:owned::SourceOffered<'run,S,F>)->(ok:bool)
        ensures ok==((self.next() is Open) && (self.state() is Closed) && r.address()==self.address()
                    && r.seat().address().0==self.address().1 && r.seat().address()==o.address()),
            self.returned()==if ok {Row::Offered(self.address().1,r,o)}else{self.state()},
    {
        if !matches!(self.next,Next::Open) || !matches!(self.row,Row::Closed)
            || r.slot!=self.slot || r.ctx!=self.ctx || !r.seat.for_context(self.ctx)
            || !r.seat.matches_opened(&o){return false;}
        *self.row=Row::Offered(self.ctx,r,o);true
    }

    pub(crate) fn prepared(self,p:owned::SourceSecond<'run,S,K,F>)->(ok:bool)
        ensures ok==(self.next() matches Next::Prepare(r) && (self.state() is Closed) && r.address()==self.address()
                    && r.seat().address().0==self.address().1 && r.seat().address()==(p.address().0,p.worker().who())),
            self.returned()==if ok {Row::Prepared(self.address().1,self.next()->Prepare_0,p)}else{self.state()},
    {
        let Next::Prepare(r)=self.next else{return false;};
        if !matches!(self.row,Row::Closed) || r.slot!=self.slot || r.ctx!=self.ctx || !r.seat.for_context(self.ctx)
            || !r.seat.matches_pending(&p){return false;}
        *self.row=Row::Prepared(self.ctx,r,p);true
    }

    pub(crate) fn bind<'b,A>(self,parts:&IssuerParts<'run,'b,A,S,K,F>,done:owned::SourceCompleted<'run,S,K,F>,pending:bool)->(ok:bool)
        requires owned::source_record::<S,K,F>(done.original(),done.worker(),done.first(),done.second()),
            done.original().producer().ready(),
        ensures ok==(self.next() matches Next::Bind(r) && (self.state() is Closed) && r.address()==self.address()
                && r.seat().address().0==self.address().1 && self.address().0<parts.rows().len()
                && parts.rows()[self.address().0 as int]==(self.address().1,Enrollment::<S,K,F>::Closed)
                && r.seat().address()==done.address() && owned::roster_authorizes(parts.roster(),done.worker().who())),
            ok ==> (self.returned() matches Row::Bound(ctx,p,b) && ctx==self.address().1 && p==pending
                    && b.address()==self.address() && b.certificate().valid() && b.certificate().finished()==done),
            !ok ==> self.returned()==self.state(),
    {
        let Next::Bind(r)=self.next else{return false;};
        if !matches!(self.row,Row::Closed) || r.slot!=self.slot || r.ctx!=self.ctx || !r.seat.for_context(self.ctx){return false;}
        let Some(b)=parts.certify_origin(r,done) else{return false;};
        *self.row=Row::Bound(self.ctx,pending,b);true
    }
}
impl<'run,S:measured_server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,F:Handler>
    Rows<'run,S,K,F>{
    pub(crate) closed spec fn records(&self)->Seq<Row<'run,S,K,F>>{self.rows@}
    pub(crate) fn new()->(r:Self) ensures r.records().len()==0,{Self{rows:Vec::new()}}

    pub(crate) fn begin(&mut self,slot:usize,ctx:usize)->(out:Option<Place<'_,'run,S,K,F>>)
        ensures out.is_some()==(slot==old(self).records().len()),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(p) ==> p.address()==(slot,ctx) && (p.next() is Open) && (p.state() is Closed)
                && final(self).records()==old(self).records().push(p.returned()),
    {
        if slot!=self.rows.len(){return None;}
        self.rows.push(Row::Closed);
        Some(Place{row:&mut self.rows[slot],slot,ctx,next:Next::Open})
    }

    pub(crate) fn offer(&mut self,slot:usize)
        ->(out:Option<(usize,owned::SourceOffered<'run,S,F>,Place<'_,'run,S,K,F>)>)
        ensures out.is_some()==(slot<old(self).records().len() && old(self).records()[slot as int] is Offered),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some((ctx,o,p)) ==> ({
                let oldrow=old(self).records()[slot as int];let r=oldrow->Offered_1;
                &&& oldrow==Row::Offered(ctx,r,o) && p.address()==(slot,ctx) && p.next()==Next::Prepare(r) && (p.state() is Closed)
                &&& final(self).records()==old(self).records().update(slot as int,p.returned())
            }),
    {
        if slot>=self.rows.len() || !matches!(&self.rows[slot],Row::Offered(..)){return None;}
        let row=&mut self.rows[slot];let mut old=Row::Closed;core::mem::swap(row,&mut old);
        let Row::Offered(ctx,seat,opened)=old else{unreachable!()};
        Some((ctx,opened,Place{row,slot,ctx,next:Next::Prepare(seat)}))
    }

    pub(crate) fn second(&mut self,slot:usize)
        ->(out:Option<(usize,owned::SourceSecond<'run,S,K,F>,Place<'_,'run,S,K,F>)>)
        ensures out.is_some()==(slot<old(self).records().len() && old(self).records()[slot as int] is Prepared),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some((ctx,w,p)) ==> ({
                let oldrow=old(self).records()[slot as int];let r=oldrow->Prepared_1;
                &&& oldrow==Row::Prepared(ctx,r,w) && p.address()==(slot,ctx) && p.next()==Next::Bind(r) && (p.state() is Closed)
                &&& final(self).records()==old(self).records().update(slot as int,p.returned())
            }),
    {
        if slot>=self.rows.len() || !matches!(&self.rows[slot],Row::Prepared(..)){return None;}
        let row=&mut self.rows[slot];let mut old=Row::Closed;core::mem::swap(row,&mut old);
        let Row::Prepared(ctx,seat,pending)=old else{unreachable!()};
        Some((ctx,pending,Place{row,slot,ctx,next:Next::Bind(seat)}))
    }

    pub(crate) fn awaiting(&self,slot:usize)->(out:Option<usize>)
        ensures out==if slot<self.records().len() && (self.records()[slot as int] matches Row::Bound(_,true,_)) {
                   Some(self.records()[slot as int]->Bound_0) }else{None},
    {
        if slot>=self.rows.len(){return None;}
        match &self.rows[slot]{Row::Bound(ctx,true,_)=>Some(*ctx),_=>None}
    }

    pub(crate) fn acknowledge(&mut self,slot:usize,ctx:usize)->(ok:bool)
        ensures ok==(slot<old(self).records().len() && (old(self).records()[slot as int] matches Row::Bound(c,true,_) && c==ctx)),
            if ok {final(self).records()==old(self).records().update(slot as int,
                Row::Bound(ctx,false,old(self).records()[slot as int]->Bound_2))}
            else {*final(self)==*old(self)},
    {
        let Some(expected)=self.awaiting(slot) else{return false;};
        if expected!=ctx{return false;}
        let Row::Bound(_,flag,_)=&mut self.rows[slot] else{unreachable!()};
        *flag=false;true
    }

    pub(crate) fn claim<'b,'p,'m,'w,C:client::Primitives,G:RawPort,V:measured_server::Primitives,D:ModelDigest,
        H:Checkpoint,P:PrivatePort<H>>(&mut self,slot:usize,
        parts:&mut IssuerParts<'run,'b,Sessions<'p,C,G,Profile<'m,'w,V,D>,H,P>,S,K,F>)
        ->(out:Option<CertifiedSocket<'run,S,K,F>>)
        requires old(parts).application().valid(), (slot<old(self).records().len() &&
            old(self).records()[slot as int] is Bound) ==> old(self).records()[slot as int]->Bound_2.certificate().valid(),
        ensures final(parts).application().valid(),final(parts).rows()==old(parts).rows(),final(parts).roster()==old(parts).roster(),
            out.is_some()==(slot<old(self).records().len() && (old(self).records()[slot as int] matches Row::Bound(_,false,b)
                && old(parts).matches_socket(b))),
            out.is_none() ==> final(self).records()==old(self).records() && final(parts).application()==old(parts).application(),
            out matches Some(x) ==> x.valid() && x.source==old(self).records()[slot as int]->Bound_2
                && final(self).records()==old(self).records().update(slot as int,Row::Closed),
    {
        if slot>=self.rows.len() || !matches!(&self.rows[slot],Row::Bound(_,false,_)){return None;}
        let ghost before=self.records();
        let mut old=Row::Closed;core::mem::swap(&mut self.rows[slot],&mut old);
        let Row::Bound(ctx,flag,b)=old else{unreachable!()};
        match parts.take_certified(b) {
            SourceClaim::Ready(socket)=>Some(socket),
            SourceClaim::Deferred(same)=>{self.rows.set(slot,Row::Bound(ctx,flag,same));assert(self.records() =~= before);None}
        }
    }
}
}
