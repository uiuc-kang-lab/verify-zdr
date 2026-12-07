use vstd::prelude::*;
use super::addressed_callback::{self as board,Available,Live};
use super::poll_observations::{Observation,Route,Stamp};
use confined_boundary::{Gate,Completion,composition,records};
use confined_inference::{generation_verified as gv,scheduled_external_polls::{NextPoll,Phase,Polls},text};
use confined_producer::{self as model,ScheduledProducer,enrolled_callback_port as policy};

verus! {
// Private ghost evidence, held alongside the model return.
pub struct Evidence {
    pub route:Route,pub history:Seq<Observation>,pub stamps:Seq<Stamp>,pub word:Seq<bool>,pub raw:Seq<Option<bool>>,
    pub request:Seq<u8>,pub weights:Seq<f32>,pub shape:text::Shape,pub capacity:usize,pub output:Seq<u8>,
    pub completion:Completion,pub missing:bool,
}
pub struct Receipt{value:Option<Vec<u8>>,evidence:Ghost<Evidence>}
impl Receipt {
    pub closed spec fn evidence(&self)->Evidence{self.evidence@}
    pub closed spec fn record(&self)->Option<Seq<u8>>{match self.value{Some(v)=>Some(v@),None=>None}}
    pub fn into_record(self)->(r:Option<Vec<u8>>)
        ensures (match r {Some(v)=>Some(v@),None=>None})==self.record(),
    {self.value}
    pub open spec fn valid(&self)->bool{
        let e=self.evidence();let bits=policy::booleans(e.raw);let b=e.request.skip(9);
        &&& self.record().is_none()==e.missing
        &&& e.missing ==> e.raw.len()>0 && e.raw.last().is_none()
        &&& e.output.len()==e.capacity && model::allowed(e.weights,e.shape,b,e.output,e.completion)
        &&& model::actual_status(e.completion)==model::ordinary_status(e.weights,e.shape,b,e.capacity as nat,bits)
        &&& gv::stopped_prefix(policy::baseline(e.weights,e.shape,b,e.capacity as nat).1,bits)
        &&& self.record() matches Some(r) ==> {
            &&& forall|i:int| 0<=i<e.raw.len() ==> (#[trigger] e.raw[i]).is_some()
            &&& policy::locally_authorized(e.word,bits) && bits.is_prefix_of(e.word)
            &&& e.stamps.len()==e.word.len()
            &&& forall|i:int| 0<=i<e.raw.len() ==> {let s=#[trigger] e.stamps[i];
                board::logged(s,e.history) && s.route==e.route && s.ordinal==i && e.raw[i]==Some(s.result.cancellation)}
            &&& model::permitted_response(e.weights,e.shape,e.request,e.output,e.completion,r,e.capacity)
        }
    }
}

// Check the actual poll source before exposing any encoded record.
pub fn record<'a,S:Available>(m:&mut ScheduledProducer<Live<'a,S>>,gate:&mut Gate,request:&[u8],capacity:usize)->(r:Receipt)
    requires old(m).ready(),old(m).polls().valid(),old(m).polls().state()==Phase::Active,
        old(m).polls().start().len()==0,old(m).polls().seen().len()==0,
        old(gate).valid(),old(gate).running(),records::request_valid(request@,61440),capacity<=61440,
    ensures r.valid(),final(m).ready(),final(m).polls().follows(old(m).polls()),final(gate).valid(),final(gate).terminal(),
        r.record().is_none() ==> final(gate).releases()==old(gate).releases(),
        ({let e=r.evidence();let q=final(m).polls();let source=q.issuer();
            &&& e.route==source.owner().key() && e.history==source.operator().history() && e.stamps==source.owner().stamps()
            &&& e.word==source.owner().word() && e.raw==q.seen() && e.missing==(q.state()==Phase::Missing)
            &&& e.weights==old(m).weights() && e.shape==old(m).shape() && e.request==request@ && e.capacity==capacity
            &&& final(m).calls()==old(m).calls().push((request@.skip(9),e.output,e.completion))
        }),
{
    let ghost init=*m;let body=&request[9..];assert(body@ =~= request@.skip(9));
    let mut output=vec![0u8;capacity];
    let c=m.invoke_live(body,output.as_mut_slice());
    let ghost q=m.polls();let ghost src=q.issuer();
    proof{q.issuer_law();q.describe();assert(q.seen() =~= q.issued());assert(gv::effective(q.seen()) =~= policy::booleans(q.seen()));}
    let missing=m.exhausted();
    let ghost e=Evidence{route:src.owner().key(),history:src.operator().history(),stamps:src.owner().stamps(),
        word:src.owner().word(),raw:q.seen(),request:request@,weights:init.weights(),shape:init.shape(),capacity,
        output:output@,completion:c,missing};
    if missing {gate.fail();return Receipt{value:None,evidence:Ghost(e)};}
    proof {
        assert forall|i:int| 0<=i<q.seen().len() implies (#[trigger] q.seen()[i]).is_some() by {
            if i+1==q.seen().len() && q.state()==Phase::Cancelled{assert(q.seen()[i]==q.seen().last());}
        }
        src.qualified();
        assert forall|i:int| 0<=i<e.raw.len() implies {let s=#[trigger] e.stamps[i];board::logged(s,e.history)
            && s.route==e.route && s.ordinal==i && e.raw[i]==Some(s.result.cancellation)} by {
            assert(i<src.owner().word().len());assert(src.owner().stamps()[i].result.cancellation==src.owner().word()[i]);
            assert(policy::booleans(e.raw)[i]==src.owner().word()[i]);
        }
    }
    let mut bytes=vec![0u8;10];bytes.extend_from_slice(&output);
    assert(bytes@.skip(10) =~= output@);
    let n=composition::encode_response(gate,bytes.as_mut_slice(),request,c);
    let mut record=Vec::new();record.extend_from_slice(&bytes[..n]);assert(record@ =~= bytes@.take(n as int));
    assert(model::permitted_response(init.weights(),init.shape(),request@,output@,e.completion,record@,capacity));
    Receipt{value:Some(record),evidence:Ghost(e)}
}

pub proof fn retained(word:Seq<bool>,later:Seq<bool>,bits:Seq<bool>)
    requires bits.is_prefix_of(word),word.is_prefix_of(later),
    ensures bits.is_prefix_of(later),policy::locally_authorized(later,bits),
{
    assert(bits =~= later.take(bits.len() as int));
    assert forall|i:int| 0<=i<bits.len() implies #[trigger] bits[i]==(gv::at(later,i as nat)!=Some(false)) by {assert(bits[i]==later[i]);}
}

pub proof fn compare(a:&Receipt,b:&Receipt)
    requires a.valid(),b.valid(),a.record().is_some(),b.record().is_some(),a.evidence().route==b.evidence().route,
        a.evidence().word.is_prefix_of(b.evidence().word),a.evidence().weights==b.evidence().weights,
        a.evidence().shape==b.evidence().shape,a.evidence().request==b.evidence().request,a.evidence().capacity==b.evidence().capacity,
    ensures a.record()==b.record(),a.evidence().completion==b.evidence().completion,a.evidence().raw==b.evidence().raw,
        policy::locally_authorized(b.evidence().word,policy::booleans(a.evidence().raw)),
        policy::locally_authorized(b.evidence().word,policy::booleans(b.evidence().raw)),
{
    let x=a.evidence();let y=b.evidence();let xb=policy::booleans(x.raw);let yb=policy::booleans(y.raw);
    let base=policy::baseline(x.weights,x.shape,x.request.skip(9),x.capacity as nat);
    retained(x.word,y.word,xb);policy::unique(y.word,base,xb);policy::unique(y.word,base,yb);
    assert(xb==yb);
    assert forall|i:int| 0<=i<x.raw.len() implies #[trigger] x.raw[i]==y.raw[i] by {
        assert(x.raw[i].is_some() && y.raw[i].is_some());
        assert(xb[i]==yb[i]);match(x.raw[i],y.raw[i]){(Some(l),Some(r))=>{assert(l==r);},_=>{}}
    }
    assert(x.raw =~= y.raw);
    assert(model::actual_status(x.completion)==model::actual_status(y.completion));
    match(x.completion,y.completion){(Completion::Complete(n),Completion::Complete(m))=>{assert(n==m);},_=>{}}
    assert(x.completion==y.completion);
    let left=a.record().unwrap();let right=b.record().unwrap();
    model::checkpoint_port::registered_checkpoint::model_answer_agreement::emitted_status(x.weights,x.shape,x.request,x.output,x.completion,left,x.capacity);
    model::checkpoint_port::registered_checkpoint::model_answer_agreement::emitted_status(y.weights,y.shape,y.request,y.output,y.completion,right,y.capacity);
    if left[9]==0{
        model::response_independent_of_history(x.weights,x.shape,x.request,x.output,x.completion,left,y.output,y.completion,right,x.capacity);
    }else{
        model::checkpoint_port::registered_checkpoint::model_answer_agreement::error_records(x.request.subrange(1,9),left,right,x.capacity,y.capacity);
    }
}
}

verus! {
pub fn run_one<'a,'m,S:Available>(h:board::Operator<'a>,o:board::Owner<'a>,public:S,
    weights:&'m[u8],cache:&'m mut[u32],buffers:text::Buffers<'m>,gate:&mut Gate,request:&[u8],capacity:usize)
    ->(v:Option<(Receipt,board::Operator<'a>,board::Owner<'a>)>)
    requires h.valid(),o.valid(h.history()),confined_inference::native_float::native_model(),old(gate).valid(),old(gate).running(),
        records::request_valid(request@,61440),capacity<=61440,
    ensures v matches Some((r,after,owner)) ==> {
        let e=r.evidence();
        &&& r.valid() && after.valid() && owner.valid(after.history()) && owner.key()==o.key() && o.word().is_prefix_of(owner.word())
        &&& e.word==owner.word() && e.stamps==owner.stamps() && e.history==after.history() && e.route==o.key()
        &&& e.request==request@ && e.capacity==capacity && e.shape==buffers.shape() && e.weights==confined_inference::decoder::bf16_weights(weights@)
    },
{
    let ghost original=o;let reader=board::Reader::new(&o);
    let live=Live::new(h,o,reader,public);
    proof{live.describe();}
    let q=Polls::new(live);proof{q.issuer_law();}
    let mut producer=ScheduledProducer::new(weights,cache,buffers,q).ok()?;
    let r=record(&mut producer,gate,request,capacity);
    proof{producer.polls().issuer_law();assert(original.word().is_prefix_of(producer.polls().public_word()));}
    let source=producer.into_live();
    proof{source.describe();}
    let (h,o,_,_)=source.split();Some((r,h,o))
}

pub fn pair<'a,'m,S:Available,T:Available>(
    hub:board::Operator<'a>,owner:board::Owner<'a>,first:S,second:T,weights:&'m[u8],
    left:&'m mut[u32],lb:text::Buffers<'m>,right:&'m mut[u32],rb:text::Buffers<'m>,
    lg:&mut Gate,rg:&mut Gate,request:&[u8],capacity:usize)
    ->(v:Option<(Receipt,Receipt,board::Operator<'a>,board::Owner<'a>)>)
    requires hub.valid(),owner.valid(hub.history()),confined_inference::native_float::native_model(),
        old(lg).valid(),old(lg).running(),old(rg).valid(),old(rg).running(),
        records::request_valid(request@,61440),capacity<=61440,lb.shape()==rb.shape(),
    ensures v matches Some((a,b,h,o)) ==> {
        &&& a.valid() && b.valid() && h.valid() && o.valid(h.history()) && o.key()==owner.key()
        &&& a.record().is_some() && b.record().is_some() ==> a.record()==b.record() && a.evidence().raw==b.evidence().raw
            && policy::locally_authorized(o.word(),policy::booleans(a.evidence().raw))
            && policy::locally_authorized(o.word(),policy::booleans(b.evidence().raw))
        &&& a.evidence().missing ==> a.record().is_none()
        &&& b.evidence().missing ==> b.record().is_none()
    },
{
    let (a,h,owner)=run_one(hub,owner,first,weights,left,lb,lg,request,capacity)?;
    let (b,h,owner)=run_one(h,owner,second,weights,right,rb,rg,request,capacity)?;
    proof{if a.record().is_some() && b.record().is_some(){compare(&a,&b);}}
    Some((a,b,h,owner))
}
}
