//! Run two public transcripts up to the first registered handoff or an out-of-scope operation.
use crate::{Checkpoint,PrivatePort,Sessions,first_use_writer};
use confined_boundary::{client,server,effects::measured_prelude::owned::Label};
use issued_outputs::{RawPort,public_second_writer::{self as public,Action,Cursor,Observation,Phase,View as Answer}};
use public_external::application_lane::Digest;
use run_custody::{Destination,Profile};
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy)]
pub enum Command { At(usize,Action), Pause, Stop, Other(usize) }
#[derive(Clone,Copy)]
pub enum Boundary { Budget, Pause, Stop, Route(usize), Outside(usize,Action), Other(usize) }

pub enum Record { Flight { context:usize,asked:Action,answer:Observation }, Pause }
pub enum Seen { Flight(usize,Action,Answer), Pause }
pub open spec fn seen(r:Record)->Seen {
    match r {Record::Flight{context,asked,answer}=>Seen::Flight(context,asked,answer.view()),Record::Pause=>Seen::Pause}
}
pub type PublicHistory=Seq<Seen>;
pub open spec fn view(t:Seq<Record>)->PublicHistory {
    t.map(|_:int,r:Record| seen(r))
}

pub trait Observer {
    spec fn choose(&self,h:PublicHistory)->Command;
    fn next(&self,h:&[Record])->(c:Command)
        ensures c==self.choose(view(h@));
}

pub open spec fn same(a:Cursor,b:Cursor)->bool {
    a.address()==b.address() && a.wire()==b.wire() && a.phase()==b.phase() && a.offset()==b.offset()
}
pub open spec fn covers<'m,'w,C:client::Primitives,G:RawPort,S:server::Primitives,D:Digest,H:Checkpoint,P:PrivatePort<H>>(
    app:&Sessions<'_,C,G,Profile<'m,'w,S,D>,H,P>,a:Seq<Cursor>,b:Seq<Cursor>)->bool {
    &&& app.valid() && a.len()==b.len() && a.len()==app.flights().ids().len() && app.flights().ids().no_duplicates()
    &&& forall|j:int| 0<=j<a.len() ==> ({
        let c=#[trigger] a[j];
        &&& c.address()==app.flights().ids()[j] && first_use_writer::linked(app,&c)
        &&& same(c,b[j]) && b[j].valid()
    })
}

fn find(a:&[Cursor],ctx:usize)->(o:Option<usize>)
    ensures o matches Some(j) ==> j<a.len() && a[j as int].address()==ctx,
        o.is_none() ==> forall|j:int| 0<=j<a.len() ==> (#[trigger] a[j]).address()!=ctx,
{
    let mut i=0;
    while i<a.len()
        invariant i<=a.len(),forall|j:int| 0<=j<i ==> (#[trigger] a[j]).address()!=ctx,
        decreases a.len()-i,
    {
        if a[i].context()==ctx {return Some(i);} i+=1;
    }
    None
}

pub open spec fn accepted(c:Command,s:Seen)->bool {
    match s {
        Seen::Pause=>c==Command::Pause,
        Seen::Flight(ctx,act,obs)=>c==Command::At(ctx,act) && (act is Claim ==> obs==Answer::Claim(false)),
    }
}
pub open spec fn safe(policy:spec_fn(PublicHistory)->Command,h:PublicHistory,start:int)->bool {
    forall|i:int| start<=i<h.len() ==> accepted(policy(h.take(i)),#[trigger] h[i])
}
pub open spec fn halted(a:Seq<Cursor>,result:Boundary,c:Command)->bool {
    match result {
        Boundary::Budget=>true,
        Boundary::Pause=>true,Boundary::Stop=>c==Command::Stop,
        Boundary::Other(id)=>c==Command::Other(id),
        Boundary::Route(ctx)=>c==Command::At(ctx,Action::Claim)
            && exists|i:int| 0<=i<a.len() && (#[trigger] a[i]).address()==ctx && a[i].phase()==Phase::Flushed,
        Boundary::Outside(ctx,act)=>c==Command::At(ctx,act) && !(act is Claim)
            && forall|i:int| 0<=i<a.len() ==> (#[trigger] a[i]).address()!=ctx,
    }
}

proof fn appended(h:Seq<Record>,item:Record)
    ensures view(h.push(item))==view(h).push(seen(item)),
{
    assert(view(h.push(item)) =~= view(h).push(seen(item)));
}
proof fn extend(policy:spec_fn(PublicHistory)->Command,h:PublicHistory,start:int,item:Seen)
    requires 0<=start<=h.len(),safe(policy,h,start),accepted(policy(h),item),
    ensures safe(policy,h.push(item),start),
{
    let next=h.push(item);
    assert forall|i:int| start<=i<next.len() implies accepted(policy(next.take(i)),#[trigger] next[i]) by {
        if i<h.len() {assert(next.take(i) =~= h.take(i));assert(next[i]==h[i]);}
        else {assert(next.take(i) =~= h);}
    }
}

// No registered label is read in this prefix: the real take returns None or execution stops
// before the first Flushed claim. A writer for an unrepresented context can instead be protected.
pub fn compare<'m,'w,C:client::Primitives,G:RawPort,S:server::Primitives,D:Digest,H:Checkpoint,P:PrivatePort<H>,O:Observer>(
    app:&mut Sessions<'_,C,G,Profile<'m,'w,S,D>,H,P>,actual:&mut Vec<Cursor>,public:&mut Vec<Cursor>,
    left:&mut Vec<Record>,right:&mut Vec<Record>,observer:&O,budget:usize,
)->(end:Boundary)
    requires covers(old(app),old(actual)@,old(public)@),view(old(left)@)==view(old(right)@),
        old(left).len()+budget<=usize::MAX,old(right).len()+budget<=usize::MAX,
    ensures covers(final(app),final(actual)@,final(public)@),view(final(left)@)==view(final(right)@),
        old(left)@.is_prefix_of(final(left)@),old(right)@.is_prefix_of(final(right)@),
        old(left).len()<=final(left).len()<=old(left).len()+budget,
        end is Budget ==> final(left).len()==old(left).len()+budget,
        !(end is Budget) && !(end is Pause) ==> final(left).len()<old(left).len()+budget,
        end is Pause ==> final(left).len()>old(left).len() && view(final(left)@).last()==Seen::Pause,
        safe(|h:PublicHistory| observer.choose(h),view(final(left)@),old(left).len() as int),
        halted(final(actual)@,end,observer.choose(view(final(left)@))),
        final(app).log()==old(app).log(),final(app).seats()==old(app).seats(),
{
    let mut remaining=budget;
    while remaining!=0
        invariant remaining<=budget,covers(app,actual@,public@),view(left@)==view(right@),
            old(left)@.is_prefix_of(left@),old(right)@.is_prefix_of(right@),
            left.len()+remaining==old(left).len()+budget,right.len()+remaining==old(right).len()+budget,
            old(left).len()+budget<=usize::MAX,old(right).len()+budget<=usize::MAX,
            app.log()==old(app).log(),app.seats()==old(app).seats(),
            safe(|h:PublicHistory| observer.choose(h),view(left@),old(left).len() as int),
        decreases remaining,
    {
        let l=observer.next(left.as_slice());
        let r=observer.next(right.as_slice());
        assert(l==r);
        let (ctx,act)=match l {
            Command::At(ctx,act)=>(ctx,act),
            Command::Pause=>{
                proof {
                    appended(left@,Record::Pause);appended(right@,Record::Pause);
                    extend(|h:PublicHistory|observer.choose(h),view(left@),old(left).len() as int,Seen::Pause);
                }
                left.push(Record::Pause);right.push(Record::Pause);
                return Boundary::Pause;
            }
            Command::Stop=>return Boundary::Stop,Command::Other(i)=>return Boundary::Other(i),
        };
        let (peer_ctx,peer_action)=match r {Command::At(id,command)=>(id,command),_=>unreachable!()};
        let ghost orig=*app;let ghost aa=actual@;
        let i=find(actual.as_slice(),ctx);
        let j=find(public.as_slice(),peer_ctx);
        assert(i==j) by {
            if let Some(k)=i {
                assert(public@[k as int].address()==ctx);assert(j.is_some());
                let m=j.unwrap();
                assert(actual@[m as int].address()==ctx);
                if k!=m {
                    assert(app.flights().ids()[k as int]==ctx && app.flights().ids()[m as int]==ctx);
                }
            } else if let Some(m)=j {assert(actual@[m as int].address()==ctx);}
        }
        let (a,b)=if let Some(index)=i {
            let first=matches!(act,Action::Claim) && matches!(actual[index].status(),Phase::Flushed);
            let second=matches!(peer_action,Action::Claim) && matches!(public[j.unwrap()].status(),Phase::Flushed);
            assert(first==second);
            if first || second {
                return Boundary::Route(ctx);
            }
            let (x,peer)=first_use_writer::step(app,&mut actual[index],act,Label{client:0,attempt:0});
            let y=public[j.unwrap()].step(peer_action);
            assert(peer.is_none());
            assert(x.view()==y.view());
            assert forall|k:int| 0<=k<actual.len() implies ({
                let c=#[trigger] actual@[k];
                &&& c.address()==app.flights().ids()[k] && first_use_writer::linked(app,&c)
                &&& same(c,public@[k]) && public@[k].valid()
            }) by {
                if k!=index {
                    assert(aa[k].address()!=ctx);
                    assert(app.flights().all()[k]==orig.flights().all()[k]);
                    assert(app.flights().ids().index_of_first(aa[k].address())==Some(k)) by {
                        orig.flights().ids().index_of_first_ensures(aa[k].address());
                    }
                    assert(app.flights().at(aa[k].address())==orig.flights().at(aa[k].address()));
                }
            }
            (x,y)
        } else {
            if !matches!(act,Action::Claim) {return Boundary::Outside(ctx,act);}
            assert(!app.flights().ids().contains(ctx)) by {
                if app.flights().ids().contains(ctx) {
                    let k=app.flights().ids().index_of(ctx);assert(aa[k].address()==ctx);
                }
            }
            proof {app.flights().ids().index_of_first_ensures(ctx);}
            let peer=app.take_external(ctx,Destination::Registered(Label{client:0,attempt:0}));
            assert(peer.is_none());
            assert(app.flights().all() =~= orig.flights().all());
            (Observation::Claim(false),Observation::Claim(false))
        };
        assert(covers(app,actual@,public@));
        assert(a.view()==b.view());
        let one=Record::Flight{context:ctx,asked:act,answer:a};let two=Record::Flight{context:peer_ctx,asked:peer_action,answer:b};
        proof {
            appended(left@,one);appended(right@,two);
            extend(|h:PublicHistory|observer.choose(h),view(left@),old(left).len() as int,seen(one));
        }
        left.push(one);right.push(two);
        remaining-=1;
    }
    Boundary::Budget
}
}
