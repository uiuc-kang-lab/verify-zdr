use crate::stream::{Checked,Raw,Step};

verus! {
/// A completed source return has a count. A prospective issue has only a
/// demand. This monitor receives no private packet, application result or cut.
pub trait Monitor {
    spec fn events(&self)->Seq<TransferEvent>;
    fn issue(&mut self,owner:usize,requested:usize)
        ensures final(self).events()==old(self).events().push(TransferEvent::Issue(owner,requested));
    fn returned(&mut self,owner:usize,result:Step)
        ensures final(self).events()==old(self).events().push(TransferEvent::Return(owner,result));
}
pub enum TransferEvent { Issue(usize,usize),Return(usize,Step) }
pub enum WriteResult {Continue(Header),Complete(Header),Failed}
pub open spec fn count(s:Step)->nat {
    match s {Step::Progress(n)=>n as nat,_=>0}
}
pub open spec fn same_header(a:Header,b:Header)->bool {
    a.owner()==b.owner() && a.packet()==b.packet() && a.base()==b.base()
        && a.wire()==b.wire() && a.size()==b.size()
}
/// Exactly one call of the production Raw contract, using the full remaining
/// header. The receiver of the call chooses its return after seeing the demand.
pub fn write_return<S:Raw,M:Monitor>(mut h:Header,io:&mut Checked<S>,monitor:&mut M)
    ->(out:(WriteResult,Step))
    requires h.cursor(old(io).observed()),h.done()<4,
    ensures ({
        let step=out.1;let end=h.done()+count(step);
        &&& count(step)<=4-h.done()
        &&& final(monitor).events()==old(monitor).events().push(TransferEvent::Issue(h.owner(),(4-h.done()) as usize))
                .push(TransferEvent::Return(h.owner(),step))
        &&& final(io).received()==old(io).received()
        &&& final(io).observed()==h.base()+h.wire().take(end as int)
        &&& match out.0 {
            WriteResult::Continue(n)=>n.cursor(final(io).observed()) && same_header(h,n)
                && n.done()==end && n.done()<4 && (step==Step::Interrupted || (step matches Step::Progress(k) && k>0)),
            WriteResult::Complete(n)=>n.cursor(final(io).observed()) && same_header(h,n)
                && n.done()==end && n.done()==4 && (step matches Step::Progress(k) && k>0),
            WriteResult::Failed=>(step==Step::Failed || step==Step::Progress(0)) && end==h.done(),
        }
    }),
{
    let ghost initial=h;
    let start=h.done;
    let full=&h.wire[start..];
    monitor.issue(h.owner,full.len());
    let step=io.write_return(full);
    monitor.returned(h.owner,step);
    proof {
        let n=count(step);
        assert(full@ =~= h.wire().skip(start as int));
        assert(n<=full.len());
        assert(io.observed()==(h.base()+h.wire().take(start as int))+full@.take(n as int)) by {
            assert(full@.take(0) =~= Seq::<u8>::empty());
        }
        assert(h.wire().take(start as int)+full@.take(n as int) =~= h.wire().take(start as int+n));
        assert(io.observed() =~= h.base()+h.wire().take(start as int+n));
    }
    match step {
        Step::Failed|Step::Progress(0)=>(WriteResult::Failed,step),
        Step::Interrupted=>(WriteResult::Continue(h),step),
        Step::Progress(n)=>{
            h.done+=n;
            assert(h.cursor(io.observed()));assert(same_header(initial,h));
            if h.done==4 {(WriteResult::Complete(h),step)}else{(WriteResult::Continue(h),step)}
        },
    }
}
}
verus! {
impl Header {
    pub(super) fn returned_count(&self)->(n:usize) ensures n==self.done(),{self.done}
}
}
