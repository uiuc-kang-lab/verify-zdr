pub mod cancellation_prefix {
use super::*;
use lifetime_observer::{cleanup_interval, refined,
                        terminal_witness, Milestone, Public, Record};
use stopped_public_observer::{Cut, Rule};
verus! {

pub enum Report<E> { Annotation(E), ProcessStatus { identity:u64, status:i32 } }
pub enum Route { Returned, Pending, LastThread }
pub open spec fn close_returned(path:Route) -> bool { path is Returned }

// These are the private control landmarks proved in the source/ELF certificate.
// Any genuinely observed status, timing or I/O belongs in a separate Observed record.
pub open spec fn private<E>(path:Route) -> Seq<Record<Report<E>>> {
    let prefix=seq![Record::Local(Milestone::DecoderReset), Record::Local(Milestone::WorkspaceDrop),
                    Record::Local(Milestone::CloseAttempt)];
    match path {
        Route::Returned => prefix+seq![Record::Local(Milestone::CloseReturn),
                                       Record::Local(Milestone::WorkerReturn)],
        Route::Pending => prefix+seq![Record::Local(Milestone::OwnerAction)],
        Route::LastThread => prefix+seq![Record::Local(Milestone::OwnerAction),
            Record::Local(Milestone::OwnerAction),Record::Local(Milestone::OwnerAction)],
    }
}
pub proof fn classification<E>(p:Route,i:int)
    requires 0<=i<private::<E>(p).len(),
    ensures private::<E>(p)[i] is Local,
{
    match p { Route::Returned=>{}, Route::Pending=>{}, Route::LastThread=>{} }
}

// Arbitrary holes in a private trace may contain observed events. This removes
// only a private interval, even when the process is suspended at an interior cut.
pub proof fn finite_interval<K,E>(cookie:u64,key:K,r:Rule<K,Public<Report<E>>>,
    before:Seq<Record<Report<E>>>,after:Seq<Record<Report<E>>>,path:Route,n:int)
    requires 0<=n<=private::<E>(path).len(),
    ensures refined(cookie,key,r,before+private(path).take(n)+after)==refined(cookie,key,r,before+after),
{
    let p=private::<E>(path);
    assert forall|i:int| 0<=i<n implies (#[trigger] p.take(n)[i]) is Local by {classification::<E>(path,i);}
    cleanup_interval(cookie,key,r,before,p.take(n),after);
}

pub open spec fn status<E>(id:u64,rc:i32)->Record<Report<E>>{
    Record::Observed(Public::Other(Report::ProcessStatus{identity:id,status:rc}))
}
pub open spec fn with_status_report<K,E>(cookie:u64,key:K,r:Rule<K,Public<Report<E>>>,
    before:Seq<Record<Report<E>>>,after:Seq<Record<Report<E>>>,path:Route,id:u64,observed:i32)
    -> Cut<Public<Report<E>>> {
    refined(cookie,key,r,before+private(path)+(seq![status(id,observed)]+after))
}

// The two qualified native routes request the same numeric process status.
// Conditional on the same reported events, no rule or classifier can use that
// status to distinguish an ordinary connected close return from cancellation.
pub proof fn shared_zero_status<K,E>(cookie:u64,key:K,r:Rule<K,Public<Report<E>>>,
    before:Seq<Record<Report<E>>>,after:Seq<Record<Report<E>>>,id:u64,
    classifier:spec_fn(Cut<Public<Report<E>>>)->bool)
    ensures with_status_report(cookie,key,r,before,after,Route::Returned,id,NORMAL_STATUS)
                == with_status_report(cookie,key,r,before,after,Route::LastThread,id,CANCEL_STATUS),
            !(classifier(with_status_report(cookie,key,r,before,after,Route::Returned,id,NORMAL_STATUS))==close_returned(Route::Returned)
              && classifier(with_status_report(cookie,key,r,before,after,Route::LastThread,id,CANCEL_STATUS))==close_returned(Route::LastThread)),
{
    assert(NORMAL_STATUS==CANCEL_STATUS);
    let tail=seq![status(id,NORMAL_STATUS)]+after;
    finite_interval(cookie,key,r,before,tail,Route::Returned,private::<E>(Route::Returned).len() as int);
    finite_interval(cookie,key,r,before,tail,Route::LastThread,private::<E>(Route::LastThread).len() as int);
    assert(private::<E>(Route::Returned).take(private::<E>(Route::Returned).len() as int) =~= private::<E>(Route::Returned));
    assert(private::<E>(Route::LastThread).take(private::<E>(Route::LastThread).len() as int) =~= private::<E>(Route::LastThread));
}

pub proof fn status_only<K,E>(cookie:u64,key:K,r:Rule<K,Public<Report<E>>>,id:u64,rc:i32)
    ensures !refined(cookie,key,r,seq![status::<E>(id,rc)]).terminal,
{
    let t=seq![status::<E>(id,rc)];
    if refined(cookie,key,r,t).terminal {
        terminal_witness(cookie,key,r,t);
        assert forall|j:int| 0<=j<t.len() implies (#[trigger] t[j])==status::<E>(id,rc) by{}
    }
}
}
}
