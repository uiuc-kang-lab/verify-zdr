// Every new decision first consumes a real token from the observation inbox.
use vstd::prelude::*;
use super::{ExternalReady,ObservedEpoch};
use super::poll_observations::{Book,Factory,Inbox,Observation,Route,Seen,Stamp,State};
use core::marker::PhantomData;

verus! {
#[derive(Clone,Copy)]
pub struct Public { route:Route,ordinal:usize,bit:bool }
impl Public{
    pub closed spec fn reflects(&self,s:Stamp)->bool{self.route==s.route && self.ordinal==s.ordinal && self.bit==s.result.cancellation}
}
pub open spec fn logged(s:Stamp,log:Seq<Observation>)->bool{
    &&& s.valid() && s.began()<s.ended()<log.len()
    &&& log[s.began() as int]==(Observation{route:s.route,ordinal:s.ordinal,event:Seen::Enter})
    &&& log[s.ended() as int]==(Observation{route:s.route,ordinal:s.ordinal,event:Seen::Return(s.result)})
}
pub open spec fn waiting(rows:Seq<super::poll_observations::Row>,log:Seq<Observation>)->bool{
    forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).stage() is Inside ==> rows[i].entered()<log.len()
        && log[rows[i].entered() as int]==(Observation{route:rows[i].key(),ordinal:rows[i].ordinal() as usize,event:Seen::Enter})
}
pub open spec fn foreign(seq:Seq<Stamp>,r:Route)->Seq<Stamp>{ seq.filter(|s:Stamp| s.route!=r) }
pub proof fn preserve_foreign(s:Seq<Stamp>,j:int,r:Route)
    requires 0<=j<s.len(),s[j].route==r,
    ensures foreign(s.remove(j),r)==foreign(s,r),
    decreases s.len(),
{
    let n=s.len() as int-1;
    s.drop_last().lemma_filter_push(s.last(),|x:Stamp|x.route!=r);
    assert(s.drop_last().push(s.last()) =~= s);
    if j==n{assert(s.remove(j) =~= s.drop_last());}
    else{
        preserve_foreign(s.drop_last(),j,r);
        assert(s.remove(j).drop_last() =~= s.drop_last().remove(j));
        assert(s.remove(j).last()==s.last());
        s.remove(j).drop_last().lemma_filter_push(s.last(),|x:Stamp|x.route!=r);
        assert(s.remove(j).drop_last().push(s.last()) =~= s.remove(j));
    }
}

fn position(v:&[Public],r:Route)->(i:usize)
    requires exists|j:int| 0<=j<v.len() && (#[trigger] v@[j]).route==r,
    ensures i<v.len() && v@[i as int].route==r,forall|j:int| 0<=j<i ==> (#[trigger] v@[j]).route!=r,
{
    let mut i=0usize;
    while i<v.len()
        invariant i<=v.len(),forall|j:int| 0<=j<i ==> (#[trigger] v@[j]).route!=r,
        decreases v.len()-i,
    {if v[i].route.same(&r){return i;}i+=1;}
    assert(false);0
}

pub struct Operator<'a> {
    book:Book<'a>,inbox:Inbox<'a>,metadata:Vec<Public>,history:Ghost<Seq<Observation>>,
}
impl<'a> Operator<'a>{
    pub closed spec fn book(&self)->Book<'a>{self.book}
    pub closed spec fn history(&self)->Seq<Observation>{self.history@}
    pub closed spec fn pending(&self)->Seq<Stamp>{self.inbox.pending().map(|i:int,t:super::poll_observations::Token<'a>|t.view())}
    pub closed spec fn valid(&self)->bool{
        &&& self.book.valid() && self.history().len()==self.book.clock() && waiting(self.book.rows(),self.history())
        &&& self.metadata@.len()==self.pending().len()
        &&& forall|i:int| 0<=i<self.pending().len() ==> #[trigger] self.metadata@[i].reflects(self.pending()[i])
            && logged(self.pending()[i],self.history())
    }
    pub fn new(f:Factory<'a>)->(h:Self) ensures h.valid(),h.pending().len()==0,h.history().len()==0,h.book().rows().len()==0,
    {Self{book:f.book(),inbox:Inbox::new(),metadata:Vec::new(),history:Ghost(Seq::empty())}}

    pub fn register(&mut self,ready:ExternalReady,worker:usize)->(owner:Owner<'a>)
        requires old(self).valid(),ready.valid(),
        ensures final(self).valid(),final(self).history()==old(self).history(),final(self).pending()==old(self).pending(),
            owner.valid(final(self).history()),owner.word().len()==0,owner.epoch().ready()==ready,
            owner.key()==(Route{row:old(self).book().rows().len() as usize,context:ready.assignment().context,worker}),
    {
        let epoch=ready.register_poll_worker(&mut self.book,worker);
        assert(waiting(self.book.rows(),self.history())) by {
            assert forall|i:int| 0<=i<self.book.rows().len() && (#[trigger] self.book.rows()[i]).stage() is Inside implies
                self.book.rows()[i].entered()<self.history().len() && self.history()[self.book.rows()[i].entered() as int]==
                    (Observation{route:self.book.rows()[i].key(),ordinal:self.book.rows()[i].ordinal() as usize,event:Seen::Enter}) by {
                if i<old(self).book.rows().len(){assert(self.book.rows()[i]==old(self).book.rows()[i]);}
            }
        }
        Owner{epoch,word:Vec::new(),origin:Ghost(Seq::empty())}
    }

    pub fn observe(&mut self,e:Observation)->(deposited:bool)
        requires old(self).valid(),
        ensures final(self).valid(),old(self).history().is_prefix_of(final(self).history()),
            final(self).history()==if old(self).book().clock()<usize::MAX{old(self).history().push(e)}else{old(self).history()},
            deposited==(old(self).book().admitted(e) && e.event is Return),
            !deposited ==> final(self).pending()==old(self).pending(),
            deposited ==> {let s=final(self).pending().last();
                &&& final(self).pending()==old(self).pending().push(s) && logged(s,final(self).history())
                &&& s.route==e.route && s.ordinal==e.ordinal && e.event==Seen::Return(s.result) && s.ended()==old(self).book().clock()
            },
    {
        let ghost prior=*self;
        let token=self.book.observe(e);
        proof {
            if prior.book().clock()<usize::MAX{self.history=Ghost(prior.history().push(e));}
            assert(prior.history() =~= self.history().take(prior.history().len() as int));
            assert forall|i:int| 0<=i<self.book.rows().len() && (#[trigger] self.book.rows()[i]).stage() is Inside implies
                self.book.rows()[i].entered()<self.history().len() && self.history()[self.book.rows()[i].entered() as int]==
                (Observation{route:self.book.rows()[i].key(),ordinal:self.book.rows()[i].ordinal() as usize,event:Seen::Enter}) by {
                if !prior.book().admitted(e) || i!=e.route.row{
                    assert(prior.book().rows()[i]==self.book.rows()[i]);
                    assert(prior.book().rows()[i].entered()<prior.history().len());
                }
            }
        }
        match (token,e.event){
            (Some(t),Seen::Return(v))=>{
                let ghost stamp=t.view();let ghost row=prior.book().rows()[e.route.row as int];
                assert(logged(stamp,self.history())) by {assert(row.stage() is Inside);assert(stamp.began()==row.entered());}
                self.inbox.deposit(t);self.metadata.push(Public{route:e.route,ordinal:e.ordinal,bit:v.cancellation});
                assert(self.pending() =~= prior.pending().push(stamp));
                assert forall|i:int| 0<=i<self.pending().len() implies #[trigger] self.metadata@[i].reflects(self.pending()[i])
                    && logged(self.pending()[i],self.history()) by {if i<prior.pending().len(){assert(self.pending()[i]==prior.pending()[i]);}}
                true
            },
            _=>false,
        }
    }

    fn claim(&mut self,r:Route,n:usize)->(value:(Option<bool>,Ghost<Option<Stamp>>))
        requires old(self).valid(),
        ensures final(self).valid(),final(self).history()==old(self).history(),
            foreign(final(self).pending(),r)==foreign(old(self).pending(),r),
            match value {
                (Some(b),g)=>{let t=g@.unwrap();g@.is_some() && logged(t,old(self).history()) && t.route==r
                    && t.ordinal==n && b==t.result.cancellation && exists|j:int| 0<=j<old(self).pending().len()
                    && old(self).pending()[j]==t && final(self).pending()==old(self).pending().remove(j)},
                (None,g)=>g@.is_none() && final(self).pending()==old(self).pending()
                    && !(exists|j:int| 0<=j<old(self).pending().len() && #[trigger] old(self).pending()[j].route==r
                        && old(self).pending()[j].ordinal==n && forall|k:int| 0<=k<j ==> #[trigger] old(self).pending()[k].route!=r),
            },
    {
        let ghost prior=*self;
        let t=self.inbox.claim(r,n);
        if let Some(t)=t{
            let ghost j=choose|j:int| 0<=j<prior.inbox.pending().len() && prior.inbox.pending()[j]==t &&
                self.inbox.pending()==prior.inbox.pending().remove(j) && forall|k:int| 0<=k<j ==> #[trigger] prior.inbox.pending()[k].view().route!=r;
            assert(prior.pending()[j]==prior.inbox.pending()[j].view());
            assert(prior.metadata@[j].reflects(prior.pending()[j]));
            assert forall|k:int| 0<=k<j implies #[trigger] prior.metadata@[k].route!=r by {
                assert(prior.pending()[k]==prior.inbox.pending()[k].view());
                assert(prior.metadata@[k].reflects(prior.pending()[k]));
            }
            let i=position(&self.metadata,r);
            assert(i==j) by {if i<j{assert(prior.metadata@[i as int].route!=r);}else if j<i{assert(self.metadata@[j].route!=r);}}
            let item=self.metadata.remove(i);
            assert(self.pending() =~= prior.pending().remove(j));
            proof{preserve_foreign(prior.pending(),j,r);}
            assert forall|k:int| 0<=k<self.pending().len() implies #[trigger] self.metadata@[k].reflects(self.pending()[k])
                && logged(self.pending()[k],self.history()) by {if k<j{assert(self.pending()[k]==prior.pending()[k]);assert(self.metadata@[k]==prior.metadata@[k]);assert(prior.metadata@[k].reflects(prior.pending()[k]));}else{assert(self.pending()[k]==prior.pending()[k+1]);assert(self.metadata@[k]==prior.metadata@[k+1]);assert(prior.metadata@[k+1].reflects(prior.pending()[k+1]));}}
            (Some(item.bit),Ghost(Some(t.view())))
        }else{
            assert forall|j:int| 0<=j<prior.pending().len() && #[trigger] prior.pending()[j].route==r && prior.pending()[j].ordinal==n
                implies !(forall|k:int| 0<=k<j ==> #[trigger] prior.pending()[k].route!=r) by {
                if forall|k:int| 0<=k<j ==> #[trigger] prior.pending()[k].route!=r {
                    assert forall|k:int| 0<=k<j implies #[trigger] prior.inbox.pending()[k].view().route!=r by {assert(prior.pending()[k]==prior.inbox.pending()[k].view());}
                    assert(prior.inbox.pending()[j].view().ordinal!=n);
                }
            }
            (None,Ghost(None))
        }
    }
}

pub struct Owner<'a>{epoch:ObservedEpoch<'a>,word:Vec<bool>,origin:Ghost<Seq<Stamp>>}
impl<'a> Owner<'a>{
    pub closed spec fn epoch(&self)->ObservedEpoch<'a>{self.epoch}
    pub open spec fn key(&self)->Route{self.epoch().key()}
    pub closed spec fn word(&self)->Seq<bool>{self.word@}
    pub closed spec fn stamps(&self)->Seq<Stamp>{self.origin@}
    pub open spec fn valid(&self,log:Seq<Observation>)->bool{
        &&& self.epoch().ready().valid() && self.word().len()==self.stamps().len()
        &&& forall|i:int| 0<=i<self.word().len() ==> {let t=#[trigger] self.stamps()[i]; logged(t,log) && t.route==self.key()
            && t.ordinal==i && t.result.cancellation==self.word()[i]}
    }
    pub proof fn extend(&self,oldlog:Seq<Observation>,newlog:Seq<Observation>)
        requires self.valid(oldlog),oldlog.is_prefix_of(newlog),
        ensures self.valid(newlog),
    {assert forall|i:int| 0<=i<self.word().len() implies {let t=#[trigger] self.stamps()[i];logged(t,newlog) && t.route==self.key()
        && t.ordinal==i && t.result.cancellation==self.word()[i]} by {assert(logged(self.stamps()[i],oldlog));}}
    pub fn route(&self)->(r:Route) ensures r==self.key(),{self.epoch.route()}
}
}

verus! {
type Brand<'a>=PhantomData<&'a mut &'a ()>;
pub struct Reader<'a>{key:Route,index:usize,bits:Ghost<Seq<bool>>,closed:bool,missing:bool,brand:Brand<'a>}
impl<'a> Reader<'a>{
    pub closed spec fn key(&self)->Route{self.key}
    pub closed spec fn bits(&self)->Seq<bool>{self.bits@}
    pub closed spec fn closed(&self)->bool{self.closed}
    pub closed spec fn missing(&self)->bool{self.missing}
    pub closed spec fn valid(&self,o:&Owner<'a>)->bool{
        self.key()==o.key() && self.index==self.bits().len() && self.bits().is_prefix_of(o.word())
        && (self.missing() ==> self.closed()) && (!self.closed() ==> forall|i:int| 0<=i<self.bits().len() ==> !#[trigger] self.bits()[i])
    }
    pub fn new(o:&Owner<'a>)->(r:Self)
        ensures r.valid(o),!r.closed(),!r.missing(),r.bits().len()==0,r.key()==o.key(),
    {Self{key:o.route(),index:0,bits:Ghost(Seq::empty()),closed:false,missing:false,brand:PhantomData}}
    pub proof fn extend(&self,a:&Owner<'a>,b:&Owner<'a>)
        requires self.valid(a),a.key()==b.key(),a.word().is_prefix_of(b.word()),
        ensures self.valid(b),
    {assert(self.bits() =~= b.word().take(self.bits().len() as int));}
    pub fn poll(&mut self,h:&mut Operator<'a>,o:&mut Owner<'a>)->(bit:Option<bool>)
        requires old(h).valid(),old(o).valid(old(h).history()),old(self).valid(old(o)),!old(self).closed(),
        ensures final(h).valid(),final(o).valid(final(h).history()),final(self).valid(final(o)),
            final(h).history()==old(h).history(),final(o).epoch()==old(o).epoch(),final(self).key()==old(self).key(),
            old(o).word().is_prefix_of(final(o).word()),old(o).stamps().is_prefix_of(final(o).stamps()),
            foreign(final(h).pending(),old(self).key())==foreign(old(h).pending(),old(self).key()),
            final(self).missing()==bit.is_none(),final(self).closed()==(bit!=Some(false)),
            match bit {
                None=>final(o).word()==old(o).word() && final(self).bits()==old(self).bits() && final(h).pending()==old(h).pending(),
                Some(b)=>{let i=old(self).bits().len();let t=final(o).stamps()[i as int];
                    &&& final(self).bits()==old(self).bits().push(b) && t.result.cancellation==b && logged(t,old(h).history())
                    &&& t.route==old(self).key() && t.ordinal==i
                    &&& if i<old(o).word().len(){final(o).word()==old(o).word() && final(h).pending()==old(h).pending()}
                        else{final(o).word()==old(o).word().push(b) && exists|j:int| 0<=j<old(h).pending().len() && old(h).pending()[j]==t
                            && final(h).pending()==old(h).pending().remove(j)}
                },
            },
    {
        let ghost oldword=o.word();let ghost prior=*self;
        let i=self.index;
        if i==usize::MAX {self.closed=true;self.missing=true;return None;}
        let b=if i<o.word.len(){o.word[i]}else{
            let (answer,Ghost(stamp))=h.claim(self.key,i);
            match answer{None=>{self.closed=true;self.missing=true;return None;},Some(b)=>{
                o.word.push(b);proof{o.origin=Ghost(o.stamps().push(stamp.unwrap()));}
                assert forall|j:int| 0<=j<o.word().len() implies {
                    let t=#[trigger] o.stamps()[j];logged(t,h.history()) && t.route==o.key() && t.ordinal==j && t.result.cancellation==o.word()[j]
                } by {if j<i{assert(o.stamps()[j]==old(o).stamps()[j]);assert(o.word()[j]==oldword[j]);}}
                b
            }}
        };
        self.index+=1;self.closed=b;
        proof{
            self.bits=Ghost(prior.bits().push(b));
            assert(self.bits() =~= o.word().take(self.index as int));
            assert forall|j:int| 0<=j<self.bits().len() && !b implies !#[trigger] self.bits()[j] by {if j<i{assert(self.bits()[j]==prior.bits()[j]);}}
        }
        Some(b)
    }
}
}

use confined_inference::scheduled_external_polls::NextPoll;
use confined_producer::enrolled_callback_port as prior;
verus! {
pub trait Available{
    // The environment supplies only the public observations visible at this poll.
    fn available(&mut self,route:Route,ordinal:usize)->Vec<Observation>;
}
pub struct Live<'a,P:Available>{operator:Operator<'a>,owner:Owner<'a>,reader:Reader<'a>,public:P,heard:Ghost<Seq<Option<bool>>>}
impl<'a,P:Available> Live<'a,P>{
    pub closed spec fn operator(&self)->Operator<'a>{self.operator}
    pub closed spec fn owner(&self)->Owner<'a>{self.owner}
    pub closed spec fn subscriber(&self)->Reader<'a>{self.reader}
    pub fn new(h:Operator<'a>,o:Owner<'a>,r:Reader<'a>,public:P)->(p:Self)
        requires h.valid(),o.valid(h.history()),r.valid(&o),!r.closed(),r.bits().len()==0,
        ensures p.ready(),p.plan().is_none(),p.events().len()==0,p.operator()==h,p.owner()==o,p.subscriber()==r,
    {Self{operator:h,owner:o,reader:r,public,heard:Ghost(Seq::empty())}}
    pub fn split(self)->(v:(Operator<'a>,Owner<'a>,Reader<'a>,P))
        ensures v.0==self.operator(),v.1==self.owner(),v.2==self.subscriber(),
    {(self.operator,self.owner,self.reader,self.public)}
    pub proof fn describe(&self) requires self.ready(),
        ensures self.operator().valid(),self.owner().valid(self.operator().history()),self.subscriber().valid(&self.owner()),
            self.lane()==Some((self.owner().key().row,self.owner().key().context,self.owner().key().worker)),
    {}
    pub proof fn qualified(&self)
        requires self.ready(),forall|i:int| 0<=i<self.events().len() ==> (#[trigger] self.events()[i]).is_some(),
        ensures self.owner().valid(self.operator().history()),self.subscriber().valid(&self.owner()),
            self.subscriber().bits().is_prefix_of(self.owner().word()),self.subscriber().bits()==prior::booleans(self.events()),prior::locally_authorized(self.owner().word(),prior::booleans(self.events())),
            self.lane()==Some((self.owner().key().row,self.owner().key().context,self.owner().key().worker)),
    {
        let n=self.subscriber().bits().len();if n<self.events().len(){assert(self.events()[n as int].is_none());}
        assert(self.subscriber().bits() =~= prior::booleans(self.events()));
        assert forall|i:int| 0<=i<n implies #[trigger] prior::booleans(self.events())[i]==(confined_inference::generation_verified::at(self.owner().word(),i as nat)!=Some(false)) by {
            assert(self.subscriber().bits()[i]==self.owner().word()[i]);
        }
    }
}
impl<'a,P:Available> NextPoll for Live<'a,P>{
    closed spec fn ready(&self)->bool{
        let n=self.reader.bits().len();
        &&& self.operator.valid() && self.owner.valid(self.operator.history()) && self.reader.valid(&self.owner)
        &&& n<=self.heard@.len() && (!self.reader.closed() ==> n==self.heard@.len())
        &&& forall|i:int| 0<=i<self.heard@.len() ==> #[trigger] self.heard@[i]==if i<n{Some(self.reader.bits()[i])}else{None}
    }
    open spec fn public_word(&self)->Seq<bool>{self.owner().word()}
    closed spec fn plan(&self)->Option<Seq<bool>>{None}
    closed spec fn lane(&self)->Option<(usize,usize,usize)>{Some((self.owner.key().row,self.owner.key().context,self.owner.key().worker))}
    closed spec fn events(&self)->Seq<Option<bool>>{self.heard@}
    fn next(&mut self)->(v:Option<bool>){
        let ghost prev=*self;
        if self.reader.closed {proof{self.heard=Ghost(self.heard@.push(None));}return None;}
        let batch=self.public.available(self.owner.route(),self.reader.index);
        let mut i=0usize;
        while i<batch.len()
            invariant i<=batch.len(),self.owner==prev.owner,self.reader==prev.reader,self.heard==prev.heard,
                self.operator.valid(),self.owner.valid(self.operator.history()),prev.ready(),
            decreases batch.len()-i,
        {
            let ghost before=self.operator.history();
            self.operator.observe(batch[i]);proof{self.owner.extend(before,self.operator.history());}i+=1;
        }
        let v=self.reader.poll(&mut self.operator,&mut self.owner);
        proof{self.heard=Ghost(self.heard@.push(v));
            assert forall|i:int| 0<=i<self.heard@.len() implies #[trigger] self.heard@[i]==
                if i<self.reader.bits().len(){Some(self.reader.bits()[i])}else{None} by {
                if i<prev.heard@.len(){assert(self.reader.bits()[i]==prev.reader.bits()[i]);}
            }
        }
        v
    }
}
}
