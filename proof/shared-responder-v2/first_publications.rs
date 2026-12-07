//! Successful first-flight outputs of this game instance. A returned game
//! output can precede every byte written to its socket.
use super::issuer_submission::ResponderCall;
use super::prior_membership::{FirstFlight, PublicProjection};
#[cfg(verus_keep_ghost)] use super::prior_membership::member;
use issued_inputs::{Event, Submission};
use query_driver::{Address, Call, Input};
use wire_origin::{Answer, Flight};
use vstd::prelude::*;

verus! {
pub open spec fn point(f:Flight)->[u8;32] { choose|p:[u8;32]| p@==f@.take(32) }
pub open spec fn tag(f:Flight)->[u8;16] { choose|t:[u8;16]| t@==f@.skip(32) }
pub open spec fn unpack(f:Flight)->FirstFlight {FirstFlight{key:point(f),tag:tag(f)}}

fn split(f:&Flight)->(out:FirstFlight)
    ensures out==unpack(*f),out.key@==f@.take(32),out.tag@==f@.skip(32),
{
    let mut key=[0;32];let mut tag_bytes=[0;16];
    key.copy_from_slice(&f[..32]);tag_bytes.copy_from_slice(&f[32..]);
    proof {
        assert(key@ =~= f@.take(32));assert(tag_bytes@ =~= f@.skip(32));
        assert(exists|p:[u8;32]|p@==f@.take(32));
        assert(exists|t:[u8;16]|t@==f@.skip(32));
        assert(point(*f) =~= key);assert(tag(*f) =~= tag_bytes);
    }
    FirstFlight {key,tag:tag_bytes}
}

pub open spec fn extracted(events:Seq<(Event,Answer)>)->Seq<(Call,FirstFlight)> decreases events.len() {
    if events.len()==0 {Seq::empty()} else {
        let (event,answer)=events.last();let prev=extracted(events.drop_last());
        match (event.port,answer) {
            (Input::InitiatorFirst,Answer::First(f))=>prev.push((event.origin.0,unpack(f))),
            _=>prev,
        }
    }
}

pub struct History {
    keys:Vec<(usize,[u8;32])>,
    tape:Ghost<Seq<(Event,Answer)>>,
}

pub struct ScanCost { pub visited:nat,pub projections:nat }
pub open spec fn same_context(entries:Seq<(Call,FirstFlight)>,ctx:usize,n:nat)->nat
    decreases n,
{
    if n==0 {0} else {same_context(entries,ctx,(n-1) as nat)+if entries[n-1].0.context==ctx {1nat}else{0nat}}
}
pub open spec fn counted(entries:Seq<(Call,FirstFlight)>,ctx:usize,w:ScanCost)->bool{
    &&& w.visited<=entries.len()
    &&& w.projections==1+same_context(entries,ctx,w.visited)
    &&& w.projections<=1+w.visited
}
// Charge each call into the concrete projection provider.
fn project_once<P:PublicProjection>(key:[u8;32])->(out:([u8;32],Ghost<nat>))
    ensures out.0==P::class(key),out.1@==1,
{
    (P::project(key),Ghost(1nat))
}

pub struct Classification<P:PublicProjection> {
    context:usize,peer:Flight,matched:bool,cost:Ghost<ScanCost>,
    prior:Ghost<Seq<(Event,Answer)>>, origin:Ghost<Event>, brand:core::marker::PhantomData<P>,
}
impl<P:PublicProjection> Classification<P> {
    pub closed spec fn events(&self)->Seq<(Event,Answer)> {self.prior@}
    pub closed spec fn cost(&self)->ScanCost {self.cost@}
    pub closed spec fn issued(&self)->Event {self.origin@}
    pub closed spec fn result(&self)->(usize,Flight,bool){(self.context,self.peer,self.matched)}
    pub open spec fn valid(&self)->bool {
        let (ctx,f,hit)=self.result();
        &&& self.issued().address==Address::Session((ctx as int+1) as u128,1)
        &&& self.issued().value==issued_inputs::Value::Peer(f@.take(32),f@.skip(32))
        &&& self.issued().port==Input::ResponderFlight
        &&& counted(extracted(self.events()),ctx,self.cost())
        &&& !hit ==> self.cost().visited==extracted(self.events()).len()
        &&& hit==member::<P>(extracted(self.events()),ctx,point(f))
    }
    pub fn parts(&self)->(out:(usize,Flight,bool)) ensures out==self.result(),
    {(self.context,self.peer,self.matched)}
}

// Sum the direct projection calls in retained classifications. The caller
// supplies the reached lookup and prior-publication caps of the same run.
pub open spec fn projections<P:PublicProjection>(calls:Seq<Classification<P>>)->nat decreases calls.len(){
    if calls.len()==0 {0} else {projections(calls.drop_last())+calls.last().cost().projections}
}
pub proof fn scan_budget<P:PublicProjection>(calls:Seq<Classification<P>>,publications:nat,lookups:nat)
    requires calls.len()<=lookups,
        forall|i:int| 0<=i<calls.len() ==> (#[trigger] calls[i]).valid()
            && extracted(calls[i].events()).len()<=publications,
    ensures projections(calls)<=lookups*(publications+1),
    decreases calls.len(),
{
    if calls.len()>0{
        let earlier=calls.drop_last();
        assert forall|i:int| 0<=i<earlier.len() implies (#[trigger] earlier[i]).valid()
            && extracted(earlier[i].events()).len()<=publications by { assert(earlier[i]==calls[i]); }
        scan_budget(earlier,publications,(lookups-1) as nat);
        assert(calls.last()==calls[calls.len()-1]);
        assert(calls.last().cost().projections<=publications+1);
        assert(((lookups-1) as nat)*(publications+1)+(publications+1)==lookups*(publications+1)) by(nonlinear_arith)
            requires lookups>0;
    }
}

impl History {
    pub closed spec fn events(&self)->Seq<(Event,Answer)>{self.tape@}
    pub closed spec fn valid(&self)->bool {
        let outputs=extracted(self.events());
        &&& self.keys.len()==outputs.len()
        &&& forall|i:int| 0<=i<outputs.len() ==> {
            let r=#[trigger] self.keys@[i];
            &&& r.0==outputs[i].0.context && r.1==outputs[i].1.key
        }
    }
    pub(crate) fn new()->(h:Self) ensures h.valid(),h.events().len()==0,
    {Self{keys:Vec::new(),tape:Ghost(Seq::empty())}}

    pub(crate) fn record(&mut self,input:&Submission<'_>,answer:&Answer)
        requires old(self).valid(),issued_inputs::faithful(input.event()),
        ensures final(self).valid(),final(self).events()==old(self).events().push((input.event(),*answer)),
    {
        proof { input.describes(); }
        let ghost before=extracted(old(self).events());
        proof { self.tape=Ghost(self.tape@.push((input.event(),*answer)));
                assert(self.events().drop_last() =~= old(self).events()); }
        if let (Input::InitiatorFirst,Answer::First(f))=(input.port,answer) {
            let Address::Session(i,_)=input.address else {unreachable!()};
            assert(i==input.event().origin.0.context as int+1);
            let ctx=(i-1) as usize;
            let packet=split(f);
            self.keys.push((ctx,packet.key));
            assert forall|k:int| 0<=k<self.keys.len() implies {
                let r=#[trigger] self.keys@[k];let out=extracted(self.events())[k];
                &&& r.0==out.0.context && r.1==out.1.key
            } by {
                if k<before.len(){assert(old(self).keys@[k]==self.keys@[k]);}
            }
        }
    }

    fn contains<P:PublicProjection>(&self,ctx:usize,key:[u8;32])->(out:(bool,Ghost<ScanCost>))
        requires self.valid(),
        ensures out.0==member::<P>(extracted(self.events()),ctx,key),
            counted(extracted(self.events()),ctx,out.1@),
            !out.0 ==> out.1@.visited==extracted(self.events()).len(),
    {
        let (class,initial)=project_once::<P>(key);
        let ghost mut projections=initial@;
        let ghost outputs=extracted(self.events());
        let mut i=0;
        while i<self.keys.len()
            invariant i<=self.keys.len(),self.valid(),outputs==extracted(self.events()),
                class==P::class(key),projections<=1+i,
                projections==1+same_context(outputs,ctx,i as nat),
                forall|j:int| 0<=j<i && #[trigger] outputs[j].0.context==ctx ==>
                    P::class(outputs[j].1.key)@!=class@,
            decreases self.keys.len()-i,
        {
            let r=&self.keys[i];
            assert(r.0==outputs[i as int].0.context && r.1==outputs[i as int].1.key);
            assert(same_context(outputs,ctx,(i+1) as nat)==same_context(outputs,ctx,i as nat)+if r.0==ctx{1nat}else{0nat});
            if r.0==ctx {
                let (earlier,charge)=project_once::<P>(r.1);
                proof {projections=projections+charge@;}
                if confined_boundary::policy::same_bytes(&earlier,&class){
                    assert(outputs[i as int].0.context==ctx);
                    assert(P::class(outputs[i as int].1.key)@==P::class(key)@);
                    assert(member::<P>(outputs,ctx,key));
                    return (true,Ghost(ScanCost{visited:(i+1) as nat,projections}));
                }
            }
            i+=1;
        }
        (false,Ghost(ScanCost{visited:i as nat,projections}))
    }

    pub fn classify<P:PublicProjection>(&self,call:&ResponderCall)->(out:Classification<P>)
        requires self.valid(),call.valid(),
        ensures out.valid(),out.issued()==call.event(),out.events()==self.events(),
            out.result().0==call.id(),out.result().1==call.first(),
    {
        let (ctx,peer)=call.parts();
        let (hit,cost)=self.contains::<P>(ctx,split(&peer).key);
        Classification{context:ctx,peer,matched:hit,cost,origin:Ghost(call.event()),prior:Ghost(self.events()),
                       brand:core::marker::PhantomData}
    }
}
}
