//! User-instruction counts across the service, client, recipient, and application
//! adapter, with thread identity scoped to a process lifetime and execution domain.
use crate::{fixed_read_count as reads, aead_instruction_count as crypto, generate_instruction_count as gen, instruction_count_game as game, joint as j, isolated_qwen as qwen,
    native_stage_count as stage, receipt_time_profile as receipt, sidecar_instruction_count as gate, worker_instruction_count as worker};
#[path="checkpoint_window.rs"]
pub mod checkpoint;
#[path="prepare_join.rs"]
pub mod prepare;
#[path="auth_first_read_interval.rs"]
pub mod first_read;
#[path="auth_interval.rs"]
pub mod authenticated;
#[path="entry_copy_window.rs"]
pub mod copies;
use vstd::prelude::*;
verus! {
pub struct Task {pub domain:nat,pub tid:nat,pub birth:nat}
pub enum Role { Service, Client, Recipient, Adapter, External }
pub enum Component { AuthenticatedEntry, GenuineRequest, RecipientCallback, FixedReads, ServiceAead, ClientAead, Worker, Generate, Step, Reset, Tokenizer, Writer, Gate, NativeStage, Residual }
pub struct Run {pub task:Task,pub helper_return:Option<u64>,pub worker_invocation:Option<nat>,pub user_mode:bool,pub component:Component,pub n:nat}
pub type Registry=spec_fn(Task)->Role;
pub open spec fn included(reg:Registry,x:Run)->bool {x.user_mode && !(reg(x.task) is External)}
pub open spec fn owns(r:Role,c:Component)->bool {
    match c {
        Component::ServiceAead|Component::Worker|Component::Generate|Component::Step|Component::Reset=>r is Service,
        Component::AuthenticatedEntry|Component::GenuineRequest|Component::ClientAead|Component::Tokenizer|Component::Writer=>r is Client,Component::Gate|Component::RecipientCallback=>r is Recipient,
        Component::FixedReads|Component::NativeStage=>r is Adapter,Component::Residual=>!(r is External),
    }
}
pub open spec fn classified(reg:Registry,r:Seq<Run>)->bool {
    &&& forall|i:int| 0<=i<r.len() && included(reg,#[trigger] r[i]) ==> owns(reg(r[i].task),r[i].component)
    &&& forall|i:int| 0<=i<r.len() && #[trigger] r[i].component is RecipientCallback && r[i].user_mode
        ==> reg(r[i].task) is Recipient
}
pub open spec fn amount(reg:Registry,r:Seq<Run>,part:Option<Component>)->nat decreases r.len() {
    if r.len()==0 {0} else {
        let x=r.last();
        amount(reg,r.drop_last(),part)+if included(reg,x) && (part.is_none() || part==Some(x.component)) {x.n} else {0}
    }
}
pub proof fn partition(reg:Registry,r:Seq<Run>)
    ensures amount(reg,r,None)==amount(reg,r,Some(Component::AuthenticatedEntry))+amount(reg,r,Some(Component::GenuineRequest))+amount(reg,r,Some(Component::RecipientCallback))+amount(reg,r,Some(Component::FixedReads))+amount(reg,r,Some(Component::ServiceAead))+amount(reg,r,Some(Component::ClientAead))+amount(reg,r,Some(Component::Worker))+amount(reg,r,Some(Component::Generate))
        +amount(reg,r,Some(Component::Step))+amount(reg,r,Some(Component::Reset))+amount(reg,r,Some(Component::Writer))
        +amount(reg,r,Some(Component::Tokenizer))+amount(reg,r,Some(Component::Gate))+amount(reg,r,Some(Component::NativeStage))+amount(reg,r,Some(Component::Residual)),
    decreases r.len(),
{
    if r.len()>0 {
        let pre=r.drop_last();
        partition(reg,pre);
        if !included(reg,r.last()) {
            assert forall|part:Option<Component>| #[trigger] amount(reg,r,part)==amount(reg,pre,part) by {}
            return;
        }
        match r.last().component {
            Component::AuthenticatedEntry => {},
            Component::GenuineRequest => {},
            Component::ServiceAead => {},
            Component::ClientAead => {},
            Component::Worker => {},
            Component::Generate => {},
            Component::Step => {},
            Component::Reset => {},
            Component::Writer => {},
            Component::Tokenizer => {},
            Component::Gate => {},
            Component::RecipientCallback => {},
            Component::FixedReads => {},
            Component::NativeStage => {},
            Component::Residual => {},
        }
    }
}
pub proof fn joined(reg:Registry,a:Seq<Run>,b:Seq<Run>,part:Option<Component>)
    ensures amount(reg,a+b,part)==amount(reg,a,part)+amount(reg,b,part),
    decreases b.len(),
{
    if b.len()>0 {
        joined(reg,a,b.drop_last(),part);
        assert((a+b).drop_last() =~= a+b.drop_last());
    } else {assert(a+b =~= a);}
}
// A capture may certify one matched worker entry/return using a per-task
// invocation number, including the generation callee while it is on that
// stack. Independent, mixed or unscoped captures retain the general count.
pub struct Invocation {pub task:Task,pub number:nat}
// Each sampled client user run carries its retired PCs, normalized to the enrolled
// ELF mapping. Split a run at component boundaries. Other roles need no PCs here.
pub struct ClientTrace {pub thread:Task,pub pcs:Seq<Seq<u64>>}
pub struct Capture {pub client:Option<ClientTrace>,pub cut:game::KernelCut,pub runs:Seq<Run>,pub worker_scope:Option<Invocation>}
pub open spec fn in_worker(c:Component)->bool {
    c is Worker || c is Generate || c is Step || c is Reset
}
pub open spec fn ordered_worker(reg:Registry,v:Capture)->bool {
    match v.worker_scope {
        None=>true,
        Some(inv)=> {
            &&& reg(inv.task) is Service
            &&& forall|i:int| 0<=i<v.runs.len() && included(reg,#[trigger] v.runs[i])
                && in_worker(v.runs[i].component) ==> v.runs[i].task==inv.task
                    && v.runs[i].worker_invocation==Some(inv.number)
            &&& worker::ordered(v.cut.worker,v.cut.service,v.cut.step)
        }
    }
}
// Replay assigns every otherwise unclassified in-boundary user instruction
// to the residual. The cut's incoming residual value is never trusted.
pub open spec fn measured(reg:Registry,v:Capture)->game::KernelCut {
    game::KernelCut{other:amount(reg,v.runs,Some(Component::Residual)),..v.cut}
}
pub open spec fn client_rows(reg:Registry,r:Seq<Run>,t:Task,pcs:Seq<Seq<u64>>)->bool {
    &&& pcs.len()==r.len()
    &&& forall|i:int| 0<=i<r.len() ==> {
        let x=#[trigger] r[i];
        let row=pcs[i];
        &&& x.user_mode && reg(x.task) is Client ==> {
            &&& row.len()==x.n
            &&& forall|j:int| 0<=j<row.len() ==> {
                let pc=#[trigger] row[j];
                &&& game::genuine::drop_pc(pc) || game::genuine::mask_pc(pc) ==> x.helper_return.is_some()
                &&& game::entry::address(pc)==(x.component is AuthenticatedEntry)
                &&& game::genuine::address(pc,x.helper_return)==(x.component is GenuineRequest)
                &&& game::genuine::reader_drop(pc,x.helper_return) ==> x.component is Tokenizer
            }
        }
        &&& included(reg,x) && (x.component is GenuineRequest || x.component is AuthenticatedEntry) ==> x.task==t && reg(x.task) is Client
    }
}
pub open spec fn client_pcs(reg:Registry,r:Seq<Run>,pcs:Seq<Seq<u64>>,part:Component)->Seq<u64> decreases r.len() {
    if r.len()==0 {Seq::empty()} else {
        let x=r.last();
        let pre=client_pcs(reg,r.drop_last(),pcs.drop_last(),part);
        if included(reg,x) && x.component==part {pre+pcs.last()} else {pre}
    }
}
pub open spec fn caller_pcs(reg:Registry,r:Seq<Run>,pcs:Seq<Seq<u64>>)->Seq<u64> {
    client_pcs(reg,r,pcs,Component::GenuineRequest)
}
proof fn counted_pcs(reg:Registry,r:Seq<Run>,t:Task,pcs:Seq<Seq<u64>>)
    requires client_rows(reg,r,t,pcs),
    ensures caller_pcs(reg,r,pcs).len()==amount(reg,r,Some(Component::GenuineRequest)),
        client_pcs(reg,r,pcs,Component::AuthenticatedEntry).len()==amount(reg,r,Some(Component::AuthenticatedEntry)),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();let b=pcs.drop_last();
        assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i])==r[i] && b[i]==pcs[i] by {}
        counted_pcs(reg,a,t,b);
        assert(r[r.len()-1]==r.last() && pcs[r.len()-1]==pcs.last());
    }
}
pub open spec fn caller_window(reg:Registry,v:Capture)->bool {
    match (v.client,v.cut.genuine) {
        (Some(t),Some(w))=> game::genuine::valid(w) && reg(t.thread) is Client
            && client_rows(reg,v.runs,t.thread,t.pcs)
            && caller_pcs(reg,v.runs,t.pcs)==game::genuine::expected(w),
        (_,None)=>amount(reg,v.runs,Some(Component::GenuineRequest))==0,
        _=>false,
    }
}
pub proof fn caller_retirement(reg:Registry,v:Capture)
    requires caller_window(reg,v),
    ensures game::genuine::cost(v.cut.genuine)==amount(reg,v.runs,Some(Component::GenuineRequest)),
{
    if v.cut.genuine.is_some() { let t=v.client.unwrap(); counted_pcs(reg,v.runs,t.thread,t.pcs); }
}
pub proof fn client_site(reg:Registry,v:Capture,t:ClientTrace,i:int,j:int)
    requires caller_window(reg,v),v.cut.genuine.is_some(),v.client==Some(t),0<=i<v.runs.len(),
        v.runs[i].user_mode,reg(v.runs[i].task) is Client,0<=j<v.runs[i].n,
    ensures j<t.pcs[i].len(),
        game::genuine::address(t.pcs[i][j],v.runs[i].helper_return)==(v.runs[i].component is GenuineRequest),
        game::genuine::address(t.pcs[i][j],v.runs[i].helper_return) ==> v.runs[i].task==t.thread,
{}
pub proof fn incomplete_record_wipe(reg:Registry,v:Capture,t:ClientTrace,i:int,j:int)
    requires caller_window(reg,v),v.cut.genuine.is_some(),v.client==Some(t),0<=i<v.runs.len(),reg(v.runs[i].task) is Client,
        v.runs[i].user_mode,0<=j<v.runs[i].n,
        game::genuine::drop_pc(t.pcs[i][j]),v.runs[i].helper_return==Some(0xa77b77),
    ensures v.runs[i].component is Tokenizer,!(v.runs[i].component is GenuineRequest),
{}
// An opaque callee or another task may run between two caller PCs.
pub proof fn same_caller_prefix(reg1:Registry,a:Capture,reg2:Registry,b:Capture,w:game::genuine::Window)
    requires caller_window(reg1,a),caller_window(reg2,b),a.cut.genuine==Some(w),b.cut.genuine==Some(w),
    ensures caller_pcs(reg1,a.runs,a.client.unwrap().pcs)==caller_pcs(reg2,b.runs,b.client.unwrap().pcs),
        amount(reg1,a.runs,Some(Component::GenuineRequest))==amount(reg2,b.runs,Some(Component::GenuineRequest)),
{
    caller_retirement(reg1,a);
    caller_retirement(reg2,b);
}
pub proof fn caller_at_observed_site(reg:Registry,v:Capture,w:game::genuine::Window,site:u64)
    requires caller_window(reg,v),v.cut.genuine==Some(w),w.begin==0,
        game::genuine::after_call(w.route,site).is_some(),
        caller_pcs(reg,v.runs,v.client.unwrap().pcs).len()>0,
        caller_pcs(reg,v.runs,v.client.unwrap().pcs).last()==site,
    ensures amount(reg,v.runs,Some(Component::GenuineRequest))==game::genuine::after_call(w.route,site).unwrap(),
{
    game::genuine::known_call(w,site);
    caller_retirement(reg,v);
}
// The PC is the final retired audited instruction. The register is its
// pre-instruction value, sampled from that task, when available.
pub proof fn stopped_at_wipe(reg:Registry,v:Capture,w:game::genuine::Window,
    second:bool,phase:int,register:Option<u64>)
    requires caller_window(reg,v),v.cut.genuine==Some(w),w.route is Complete,w.begin==0,
        0<=phase<7,caller_pcs(reg,v.runs,v.client.unwrap().pcs).len()>0,
        caller_pcs(reg,v.runs,v.client.unwrap().pcs).last()==game::genuine::table::wipe_pc(second,phase),
        register matches Some(value) ==> value==game::genuine::byte_counter(
            (w.end-1-game::genuine::table::wipe_head(second)) as nat),
    ensures ({
        let n=amount(reg,v.runs,Some(Component::GenuineRequest));
        let first=1+game::genuine::table::wipe_head(second)+phase;
        &&& first<=n<=first+1834 && (n-first)%7==0
        &&& register matches Some(value) ==> n==first+7*((value as int-if phase>=5 {4int} else {0int})/4)
    }),
{
    game::genuine::at_wipe(w,second,phase);
    caller_retirement(reg,v);
    if let Some(value)=register {game::genuine::at_sampled_wipe(w,second,phase,value);}
}
// A pre-instruction stop has not retired the instruction at RIP.
pub proof fn before_wipe_instruction(reg:Registry,v:Capture,w:game::genuine::Window,
    second:bool,phase:int,register:u64)
    requires caller_window(reg,v),v.cut.genuine==Some(w),w.route is Complete,w.begin==0,
        w.end<game::genuine::table::TOTAL,0<=phase<7,
        game::genuine::pc(w.route,w.end as int)==game::genuine::table::wipe_pc(second,phase),
        register==game::genuine::byte_counter((w.end-game::genuine::table::wipe_head(second)) as nat),
    ensures amount(reg,v.runs,Some(Component::GenuineRequest))
        ==game::genuine::table::wipe_head(second)+phase+7*((register as int-if phase>=5 {4int} else {0int})/4),
{
    let next=game::genuine::Window{end:w.end+1,..w};
    let pcs=game::genuine::expected(next);
    assert(pcs.last()==pcs[w.end as int]);
    game::genuine::at_sampled_wipe(next,second,phase,register);
    caller_retirement(reg,v);
}
pub open spec fn entry_window(reg:Registry,v:Capture)->bool {
    match (v.client,v.cut.entry) {
        (Some(t),Some(w))=>game::entry::valid(w) && reg(t.thread) is Client
            && client_rows(reg,v.runs,t.thread,t.pcs)
            && client_pcs(reg,v.runs,t.pcs,Component::AuthenticatedEntry)==game::entry::expected(w),
        (_,None)=>amount(reg,v.runs,Some(Component::AuthenticatedEntry))==0,
        _=>false,
    }
}
pub proof fn entry_retirement(reg:Registry,v:Capture)
    requires entry_window(reg,v),
    ensures game::entry::cost(v.cut.entry)==amount(reg,v.runs,Some(Component::AuthenticatedEntry)),
{
    if let Some(w)=v.cut.entry {
        game::entry::extent(w.input);
        let t=v.client.unwrap();
        counted_pcs(reg,v.runs,t.thread,t.pcs);
    }
}
// One captured interval may cross the CALL into genuine_request. Other
// tasks may interleave, and ordinary external callees keep their own labels.
pub open spec fn ordered_runs(reg:Registry,r:Seq<Run>)->bool {
    forall|i:int,j:int| 0<=i<j<r.len() && included(reg,#[trigger] r[i]) && included(reg,#[trigger] r[j])
        && r[i].component is GenuineRequest && r[i].n>0 && r[j].n>0 ==> !(r[j].component is AuthenticatedEntry)
}
pub open spec fn dispatch_pcs(reg:Registry,r:Seq<Run>,pcs:Seq<Seq<u64>>)->Seq<u64> decreases r.len() {
    if r.len()==0 {Seq::empty()} else {
        let x=r.last();let pre=dispatch_pcs(reg,r.drop_last(),pcs.drop_last());
        if included(reg,x) && (x.component is AuthenticatedEntry || x.component is GenuineRequest)
            {pre+pcs.last()} else {pre}
    }
}
proof fn idle_caller(reg:Registry,r:Seq<Run>)
    requires forall|i:int| 0<=i<r.len() && included(reg,#[trigger] r[i]) && r[i].component is GenuineRequest ==> r[i].n==0,
    ensures amount(reg,r,Some(Component::GenuineRequest))==0,
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();
        assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i])==r[i] by {}
        idle_caller(reg,a);
        assert(r[r.len()-1]==r.last());
    }
}
proof fn concatenated(reg:Registry,r:Seq<Run>,t:Task,pcs:Seq<Seq<u64>>)
    requires client_rows(reg,r,t,pcs),ordered_runs(reg,r),
    ensures dispatch_pcs(reg,r,pcs)==client_pcs(reg,r,pcs,Component::AuthenticatedEntry)+caller_pcs(reg,r,pcs),
    decreases r.len(),
{
    if r.len()>0 {
        let a=r.drop_last();let b=pcs.drop_last();let x=r.last();
        assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i])==r[i] && b[i]==pcs[i] by {}
        concatenated(reg,a,t,b);
        assert(r[r.len()-1]==x && pcs[r.len()-1]==pcs.last());
        if included(reg,x) && x.component is AuthenticatedEntry {
            if x.n>0 {
                idle_caller(reg,a);
                counted_pcs(reg,a,t,b);
                assert(caller_pcs(reg,a,b) =~= Seq::<u64>::empty());
            } else {assert(pcs.last() =~= Seq::<u64>::empty());}
        }
        assert(dispatch_pcs(reg,r,pcs) =~= client_pcs(reg,r,pcs,Component::AuthenticatedEntry)+caller_pcs(reg,r,pcs));
    }
}
pub open spec fn ordered_dispatch(reg:Registry,v:Capture)->bool {
    match (v.cut.entry,v.cut.genuine) {
        (Some(e),Some(w))=> {
            &&& e.begin<e.end && w.begin<w.end ==> e.end==game::entry::total(e.input) && w.begin==0
            &&& ordered_runs(reg,v.runs)
        },
        _=>true,
    }
}
pub open spec fn matches_windows(profile:gate::Profile,reg:Registry,v:Capture)->bool {
    let c=v.cut;let r=v.runs;
    &&& crypto::windows(crypto::Machine::Service,c.service_aead)==amount(reg,r,Some(Component::ServiceAead))
    &&& crypto::windows(crypto::Machine::Client,c.client_aead)==amount(reg,r,Some(Component::ClientAead))
    &&& worker::clock_supported(c.worker.control) && ordered_worker(reg,v)
    &&& ordered_dispatch(reg,v) && entry_window(reg,v) && caller_window(reg,v) && classified(reg,r) && gen::step_window(c.service,c.step) && stage::supported(c.native_stage)
    &&& c.fixed_reads matches Some(w) ==> reads::valid_slots(w)
    &&& game::callback::cost(c.callback)==amount(reg,r,Some(Component::RecipientCallback))
    &&& reads::cost(c.fixed_reads)==amount(reg,r,Some(Component::FixedReads))
    &&& stage::raw(c.native_stage)==amount(reg,r,Some(Component::NativeStage))
    &&& worker::count(c.worker)==amount(reg,r,Some(Component::Worker))
    &&& gen::count(c.service)==amount(reg,r,Some(Component::Generate))
    &&& gen::decoder_steps(c.service,c.step)==amount(reg,r,Some(Component::Step))
    &&& gen::resets(c.service,c.step)==amount(reg,r,Some(Component::Reset))
    &&& game::tokenizer_supported(c.tokenizer)
    &&& game::tokenizer_count(c.tokenizer)==amount(reg,r,Some(Component::Tokenizer))
    &&& game::writer_count(c.writer_frame@,c.writer)==amount(reg,r,Some(Component::Writer))
    &&& gate::raw_window(profile,c.decoder_frame@,c.decoder)==amount(reg,r,Some(Component::Gate))
}
// Input syscall submitted, or first positive read returned, before canonical preparation.
// All preceding caller CALL instructions are included; other opaque callees keep their own budgets.
pub open spec fn in_input_reader(reg:Registry,v:Capture,w:game::genuine::Window,read:game::preload::Trace)->bool {
    let projection=caller_pcs(reg,v.runs,v.client.unwrap().pcs);
    let tw=v.cut.tokenizer;
    &&& v.cut.genuine==Some(w) && w.begin==0
    &&& projection.len()>0 && projection.last()==0xa79388u64
    &&& tw.input==Some(game::preload::Preparation{read,enters_prepare:false})
    &&& tw.begin==0 && tw.end>=game::preload::count(read)
}
pub proof fn reader_subtotal(profile:gate::Profile,reg:Registry,v:Capture,w:game::genuine::Window,read:game::preload::Trace)
    requires matches_windows(profile,reg,v),in_input_reader(reg,v,w,read),
    ensures amount(reg,v.runs,Some(Component::GenuineRequest))+amount(reg,v.runs,Some(Component::Tokenizer))
        ==35+game::preload::count(read),
{caller_at_observed_site(reg,v,w,0xa79388u64);}
pub open spec fn at_input_read(reg:Registry,v:Capture,w:game::genuine::Window,
    mode:game::preload::Mode,returned:bool)->bool {
    in_input_reader(reg,v,w,if returned {game::preload::prepublished(mode)} else {
        seq![game::preload::Attempt{mode,result:game::preload::Result::Submitted}]})
}
pub proof fn input_read_boundary(profile:gate::Profile,reg:Registry,v:Capture,w:game::genuine::Window,
    mode:game::preload::Mode,returned:bool)
    requires matches_windows(profile,reg,v),at_input_read(reg,v,w,mode,returned),
    ensures amount(reg,v.runs,Some(Component::GenuineRequest))+amount(reg,v.runs,Some(Component::Tokenizer))
        ==35+if returned {game::preload::fees(mode).0} else {game::preload::fees(mode).5},
{
    caller_at_observed_site(reg,v,w,0xa79388u64);
    if returned {game::preload::prepublished_fee(mode);} else {
        let t=seq![game::preload::Attempt{mode,result:game::preload::Result::Submitted}];
        reveal_with_fuel(game::preload::count,2);
        assert(t.first()==t[0] && t.skip(1).len()==0);
    }
}
pub proof fn ordinary_input_boundary(profile:gate::Profile,reg:Registry,v:Capture,w:game::genuine::Window,returned:bool)
    requires matches_windows(profile,reg,v),at_input_read(reg,v,w,game::preload::Mode::Single,returned),
    ensures amount(reg,v.runs,Some(Component::GenuineRequest))+amount(reg,v.runs,Some(Component::Tokenizer))
        ==if returned {152nat} else {92nat},
{
    input_read_boundary(profile,reg,v,w,game::preload::Mode::Single,returned);
}
pub proof fn dispatch_to_caller(profile:gate::Profile,reg:Registry,v:Capture,e:game::entry::Window,w:game::genuine::Window)
    requires matches_windows(profile,reg,v),v.cut.entry==Some(e),v.cut.genuine==Some(w),
    ensures dispatch_pcs(reg,v.runs,v.client.unwrap().pcs)==game::entry::expected(e)+game::genuine::expected(w),
        e.begin<e.end && w.begin<w.end ==> e.end==game::entry::total(e.input) && w.begin==0,
{
    let t=v.client.unwrap();
    concatenated(reg,v.runs,t.thread,t.pcs);
}
pub proof fn authenticated_input_boundary(profile:gate::Profile,reg:Registry,v:Capture,w:game::genuine::Window,
    e:game::entry::Window,returned:bool)
    requires matches_windows(profile,reg,v),v.cut.entry==Some(e),e.begin==0,e.end==game::entry::total(e.input),
        at_input_read(reg,v,w,game::preload::Mode::Single,returned),
    ensures amount(reg,v.runs,Some(Component::AuthenticatedEntry))+amount(reg,v.runs,Some(Component::GenuineRequest))
        +amount(reg,v.runs,Some(Component::Tokenizer))==game::entry::total(e.input)+if returned {152nat} else {92nat},
{
    entry_retirement(reg,v);
    ordinary_input_boundary(profile,reg,v,w,returned);
}
// Both failure shapes include the shared 66-instruction wipe inside read_preloaded.
pub proof fn first_read_failure(profile:gate::Profile,reg:Registry,v:Capture,w:game::genuine::Window,
    eof:bool,install:bool)
    requires matches_windows(profile,reg,v),
        in_input_reader(reg,v,w,seq![game::preload::Attempt{mode:game::preload::Mode::Single,
            result:if eof {game::preload::Result::Eof} else {game::preload::Result::Error(install)}}]),
    ensures amount(reg,v.runs,Some(Component::GenuineRequest))+amount(reg,v.runs,Some(Component::Tokenizer))
        ==if eof {204nat} else if install {247nat} else {239nat},
{
    let t=seq![game::preload::Attempt{mode:game::preload::Mode::Single,
        result:if eof {game::preload::Result::Eof} else {game::preload::Result::Error(install)}}];
    reader_subtotal(profile,reg,v,w,t);
    reveal_with_fuel(game::preload::count,2);
    assert(t.first()==t[0] && t.skip(1).len()==0);
}
// At returned EOF both native windows are consumed in full. The reader owns
// its error-path destructor, while each caller table contains only caller PCs.
pub proof fn completed_eof(profile:gate::Profile,reg:Registry,v:Capture,w:game::genuine::Window,
    wait_error:bool,read:game::preload::Trace)
    requires matches_windows(profile,reg,v),v.cut.genuine==Some(w),
        w.route==game::genuine::Route::PrematureEof(wait_error),w.begin==0,w.end==game::genuine::total(w.route),
        game::preload::short_then_eof(read,65),
        v.cut.tokenizer.input==Some(game::preload::Preparation{read,enters_prepare:false}),
        v.cut.tokenizer.begin==0,v.cut.tokenizer.end>=game::preload::count(read),
    ensures ({
        let n=amount(reg,v.runs,Some(Component::GenuineRequest))+amount(reg,v.runs,Some(Component::Tokenizer));
        &&& n==(if wait_error {2096nat} else {2085nat})+(read.len()-1)*61
        &&& read.len()-1<=64
    }),
{
    game::genuine::complete(w.route);
    caller_retirement(reg,v);
    game::preload::short_eof_fee(read,65);
}
pub proof fn callback_is_included(reg:Registry,r:Seq<Run>,i:int)
    requires classified(reg,r),0<=i<r.len(),r[i].component is RecipientCallback,r[i].user_mode,
    ensures reg(r[i].task) is Recipient,included(reg,r[i]),
{}
pub proof fn completed_callback(profile:gate::Profile,reg:Registry,v:Capture,w:game::callback::Window)
    requires matches_windows(profile,reg,v),v.cut.callback==Some(w),
        w.begin==0,w.end>=game::callback::total(w.fixture),
    ensures amount(reg,v.runs,Some(Component::RecipientCallback))==game::callback::VALIDATOR as nat+
        match w.fixture {
            game::callback::Fixture::Arithmetic=>game::callback::ARITHMETIC_OUTER as nat,
            game::callback::Fixture::Overlength=>game::callback::OVERLENGTH_OUTER as nat,
        },
{
    game::callback::complete(w.fixture,w.end);
}
pub proof fn same_invocation(reg:Registry,v:Capture,i:int)
    requires ordered_worker(reg,v),v.worker_scope.is_some(),0<=i<v.runs.len(),
        included(reg,v.runs[i]),in_worker(v.runs[i].component),
    ensures v.runs[i].task==v.worker_scope.unwrap().task,
        v.runs[i].worker_invocation==Some(v.worker_scope.unwrap().number),
{}
pub proof fn scoped_worker(profile:gate::Profile,reg:Registry,v:Capture)
    requires matches_windows(profile,reg,v),v.worker_scope.is_some(),
    ensures ({
        let w=v.cut.worker;let g=v.cut.service;let s=v.cut.step;
        let parent=amount(reg,v.runs,Some(Component::Worker));
        let child=amount(reg,v.runs,Some(Component::Generate))+amount(reg,v.runs,Some(Component::Step))
            +amount(reg,v.runs,Some(Component::Reset));
        let call=worker::call_position(w.control);
        let a=worker::offset(w.control,w.begin);
        let b=worker::offset(w.control,w.end);
        &&& b+worker::child_position(g.end,s.end)-a-worker::child_position(g.begin,s.begin)==parent+child
        &&& (b<call || a>call || !worker::calls_generate(w.control)) ==> child==0
        &&& worker::calls_generate(w.control) && a<call<b ==> child==2_015_148_178_841
        &&& 0<worker::child_position(g.begin,s.begin)
            && worker::child_position(g.end,s.end)<worker::child_full() ==> parent==0
    }),
{
    worker::projected_window(v.cut.worker,v.cut.service,v.cut.step);
    worker::child_extents();
    gen::split_children(v.cut.service,v.cut.step);
}
pub type Source<M,R,A,T>=spec_fn(game::State<M,R>,game::Request,A,(bool,T),game::Charge)->Capture;
pub open spec fn model<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>)->game::Model<M,R,A,T> {
    game::audited(z,|s,u,a,c,p|measured(reg,src(s,u,a,c,p)))
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,s:game::State<M,R>,
    u:game::Request,a:A,c:(bool,T))
    ensures ({
        let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let v=src(s,u,a,c,p);
        let x=game::native(model(z,reg,src))(s,u,a,c);
        matches_windows(z.profile,reg,v) ==> x.1.0.0==s.0.core.machine.1+amount(reg,v.runs,None)
    }),
{
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    let v=src(s,u,a,c,p);
    if matches_windows(z.profile,reg,v) {
        entry_retirement(reg,v);
        caller_retirement(reg,v);
        partition(reg,v.runs);
        gen::split_children(v.cut.service,v.cut.step);
        game::observed_count(z,|s,u,a,c,p|measured(reg,src(s,u,a,c,p)),s,u,a,c);
    }
}

// The observable total can agree even when different runnable tasks consume
// the instruction budget. This alternative to component-by-component equality
// permits that redistribution at each reached stop.
pub open spec fn common<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,c:(bool,T))->bool {
    let p=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    let v=src(s,u,a,c,p);
    matches_windows(z.profile,reg,v) && amount(reg,v.runs,None)==game::public_cost(z.profile,p)
}
pub proof fn physical_round<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,c:(bool,T))
    requires receipt::valid(s.0),common(z,reg,src,s,u,a,c),
    ensures ({
        let x=game::native(model(z,reg,src))(s,u,a,c);
        let y=game::ideal(z)((receipt::corresponding(s.0),s.1),u,a,c);
        &&& receipt::valid(x.0.0) && y==((receipt::corresponding(x.0.0),x.0.1),x.1,x.2)
    }),
{
    observed(z,reg,src,s,u,a,c);
    receipt::one_step(game::metered(z.plan,|p|game::public_cost(z.profile,p)),game::receiver(z.arrival),
        qwen::evaluator(z.weights),z.done,z.address,s.0,u.0,a,c);
}
pub open spec fn reached<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,s:game::State<M,R>,
    env:j::Env<game::Public,game::Request>,host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)
    ->bool decreases t.len() {
    if t.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();
        let x=j::advance(game::native(model(z,reg,src)),host,s,h,cmd,t[0]);
        common(z,reg,src,s,cmd.0,host(j::host_history(h),cmd.1),t[0]) &&
            reached(z,reg,src,x.0,env,host,h.push(x.1),t.skip(1))
    }
}
pub proof fn stopped<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:Source<M,R,A,T>,s:game::State<M,R>,
    env:j::Env<game::Public,game::Request>,host:j::Host<game::Public,A>,h:j::History<game::Public>,t:Seq<(bool,T)>)
    requires receipt::valid(s.0), reached(z,reg,src,s,env,host,h,t),
    ensures j::run(game::native(model(z,reg,src)),env,host,s,h,t)==
        j::run(game::ideal(z),env,host,(receipt::corresponding(s.0),s.1),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        physical_round(z,reg,src,s,cmd.0,host(j::host_history(h),cmd.1),t[0]);
        let x=j::advance(game::native(model(z,reg,src)),host,s,h,cmd,t[0]);
        stopped(z,reg,src,x.0,env,host,h.push(x.1),t.skip(1));
    }
}
}
