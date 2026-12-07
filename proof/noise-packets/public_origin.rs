// Only the addressed send's public output is retained. Calculate each receive
// classification before the backend is invoked (including a silent receive).
verus! {

#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Origin { Missing, Unique(usize), Ambiguous }
pub struct Emission { call:Call, bytes:Vec<u8> }
pub struct PublicRecord { emission:Option<Emission>, verdict:Option<Origin> }
pub type WireLog = Seq<(Call,In,Out)>;

pub open spec fn published(row:(Call,In,Out)) -> Option<(Call,Seq<u8>)> {
    if row.0.channel==Input::InitiatorSend || row.0.channel==Input::ResponderSend {
        match row.2 { Out::Ciphertext(v)=>Some((row.0,v@)), _=>None }
    } else { None }
}
pub open spec fn public_input(call:Call,input:In) -> Option<Seq<u8>> {
    match (call.channel,input) {
        (Input::ResponderReceive, In::ReceiveRequest(v)) if call.session==0 => Some(v@),
        (Input::InitiatorReceive, In::ReceiveResponse(v)) => Some(v@),
        _ => None,
    }
}
spec fn emitted(x:&PublicRecord) -> Option<(Call,Seq<u8>)> {
    match &x.emission { Some(e)=>Some((e.call,e.bytes@)), None=>None }
}
pub open spec fn peer(sender:Call, receiver:Call) -> bool {
    sender.context==receiver.context && (
        (sender.channel==Input::InitiatorSend && receiver.channel==Input::ResponderReceive && receiver.session==0)
        || (sender.channel==Input::ResponderSend && sender.session==0 && receiver.channel==Input::InitiatorReceive))
}
pub open spec fn candidate(output:Option<(Call,Seq<u8>)>, receiver:Call, wire:Seq<u8>) -> bool {
    match output { Some((s,b))=>peer(s,receiver) && b==wire, None=>false }
}
pub open spec fn follows(p:Origin,i:usize)->Origin {
    match p { Origin::Missing=>Origin::Unique(i), _=>Origin::Ambiguous }
}
pub open spec fn scan(prefix:Seq<Option<(Call,Seq<u8>)>>, receiver:Call, wire:Seq<u8>)->Origin
    decreases prefix.len(),
{
    if prefix.len()==0 {Origin::Missing} else {
        let earlier=scan(prefix.drop_last(),receiver,wire);
        if candidate(prefix.last(),receiver,wire) {follows(earlier,(prefix.len()-1) as usize)} else {earlier}
    }
}
pub open spec fn public_sends(rows:WireLog)->Seq<Option<(Call,Seq<u8>)>> {
    rows.map(|_:int,r:(Call,In,Out)| published(r))
}
pub open spec fn at_receive(rows:WireLog,i:int)->Option<Origin> {
    let (c,input,_)=rows[i];
    match public_input(c,input) {
        None=>None, Some(wire)=>Some(scan(public_sends(rows).take(i),c,wire)),
    }
}
spec fn consistent(public:Seq<PublicRecord>,rows:WireLog) -> bool {
    public.len()==rows.len() && forall|i:int| 0<=i<rows.len() ==>
        (#[trigger] public[i]).verdict==at_receive(rows,i) && emitted(&public[i])==published(rows[i])
}

proof fn prefix_stable(rows:WireLog,next:WireLog,i:int)
    requires next.len()==rows.len()+1,rows.is_prefix_of(next),0<=i<rows.len(),
    ensures at_receive(rows,i)==at_receive(next,i),
{
    assert(public_sends(next).take(i) =~= public_sends(rows).take(i)) by {
        assert forall|j:int| 0<=j<i implies #[trigger] public_sends(next)[j]==public_sends(rows)[j] by {
            assert(next[j]==rows[j]);
        }
    }
}
proof fn append_public(prior:Seq<PublicRecord>,rows:WireLog,next:WireLog,n:PublicRecord)
    requires consistent(prior,rows),next.len()==rows.len()+1,rows.is_prefix_of(next),
        n.verdict==at_receive(next,rows.len() as int),emitted(&n)==published(next.last()),
    ensures consistent(prior.push(n),next),
{
    assert forall|i:int| 0<=i<next.len() implies
        (#[trigger] prior.push(n)[i]).verdict==at_receive(next,i) && emitted(&prior.push(n)[i])==published(next[i]) by {
        if i<rows.len(){assert(prior.push(n)[i]==prior[i]);prefix_stable(rows,next,i);}
        else {assert(next[i]==next.last());}
    }
}
fn send_result(call:Call,o:&Out)->(out:Option<Emission>)
    ensures match out {
        None=> !(o is Ciphertext && (call.channel==Input::InitiatorSend || call.channel==Input::ResponderSend)),
        Some(e)=>o is Ciphertext && (call.channel==Input::InitiatorSend || call.channel==Input::ResponderSend)
            && e.call==call && e.bytes@==o->Ciphertext_0@,
    },
{
    if matches!(call.channel,Input::InitiatorSend|Input::ResponderSend) {
        if let Out::Ciphertext(v)=o { return Some(Emission { call,bytes:v.clone() }); }
    }
    None
}
fn predicts(prefix:&[PublicRecord],receiver:Call,wire:&[u8])->(out:Origin)
    ensures out==scan(prefix@.map(|_:int,v:PublicRecord| emitted(&v)),receiver,wire@),
{
    let ghost tape=prefix@.map(|_:int,v:PublicRecord| emitted(&v));
    let mut result=Origin::Missing;
    let mut i=0usize;
    while i<prefix.len()
        invariant i<=prefix.len(), tape.len()==prefix.len(),
            tape==prefix@.map(|_:int,v:PublicRecord| emitted(&v)),
            result==scan(tape.take(i as int),receiver,wire@),
        decreases prefix.len()-i,
    {
        let mut hit=false;
        if let Some(s)=&prefix[i].emission {
            let opposite=match (s.call.channel,receiver.channel) {
                (Input::InitiatorSend,Input::ResponderReceive)=>receiver.session==0,
                (Input::ResponderSend,Input::InitiatorReceive)=>s.call.session==0,
                _=>false,
            };
            hit=opposite && s.call.context==receiver.context && confined_boundary::policy::same_bytes(&s.bytes,wire);
        }
        assert(tape[i as int]==emitted(&prefix@[i as int]));
        assert(hit==candidate(tape[i as int],receiver,wire@));
        if hit {result=match result {Origin::Missing=>Origin::Unique(i),_=>Origin::Ambiguous};}
        assert(tape.take(i as int+1).drop_last() =~= tape.take(i as int));
        assert(tape.take(i as int+1).last()==tape[i as int]);
        i+=1;
    }
    assert(tape.take(i as int) =~= tape);
    result
}
fn before_receive(prefix:&[PublicRecord],receiver:Call,operand:&In)->(out:Option<Origin>)
    ensures out==match public_input(receiver,*operand) {
        None=>None,Some(w)=>Some(scan(prefix@.map(|_:int,v:PublicRecord| emitted(&v)),receiver,w)),
    },
{
    match (receiver.channel,operand) {
        (Input::ResponderReceive,In::ReceiveRequest(w)) if receiver.session==0 => Some(predicts(prefix,receiver,w)),
        (Input::InitiatorReceive,In::ReceiveResponse(w)) => Some(predicts(prefix,receiver,w)),
        _=>None,
    }
}

impl<G:HandshakeOracle,P:PublicProjection> FlightHistory<G,P> {
    pub(crate) fn observed_origin(&self,index:usize) -> (out:Option<Origin>)
        requires self.valid(),
        ensures out==if index<self.applications().len() {at_receive(self.applications(),index as int)} else {None},
    {
        if index>=self.public_records.len() { return None; }
        self.public_records[index].verdict
    }
}

// Exactly one preceding ciphertext is necessary to name an emitting call.
// Duplicate matching sends never silently select the first or last one.
pub proof fn unique_prior(prefix:Seq<Option<(Call,Seq<u8>)>>,c:Call,w:Seq<u8>)
    requires prefix.len()<=usize::MAX,
    ensures match scan(prefix,c,w) {
        Origin::Missing=>forall|j:int| 0<=j<prefix.len() ==> !#[trigger] candidate(prefix[j],c,w),
        Origin::Unique(i)=>i<prefix.len() && candidate(prefix[i as int],c,w) &&
            forall|j:int| 0<=j<prefix.len() && j!=i ==> !#[trigger] candidate(prefix[j],c,w),
        Origin::Ambiguous=>exists|j:int,k:int| 0<=j<k<prefix.len() && #[trigger] candidate(prefix[j],c,w)
            && #[trigger] candidate(prefix[k],c,w),
    },
    decreases prefix.len(),
{
    if prefix.len()>0 {
        let prev=prefix.drop_last(); let end=prefix.len() as int-1;
        unique_prior(prev,c,w);
        assert(prefix[end]==prefix.last());
        assert forall|j:int| 0<=j<end implies #[trigger] candidate(prefix[j],c,w)==candidate(prev[j],c,w) by {
            assert(prefix[j]==prev[j]);
        }
        if let Origin::Unique(i)=scan(prev,c,w) {
            assert(candidate(prefix[i as int],c,w));
        }
        if scan(prev,c,w)==Origin::Ambiguous {
            let (j,k)=choose|j:int,k:int| 0<=j<k<prev.len() && candidate(prev[j],c,w) && candidate(prev[k],c,w);
            assert(candidate(prefix[j],c,w) && candidate(prefix[k],c,w));
        }
    }
}
// For a proved source/game correspondence at j, the predictor either points
// to that very call or exhibits two matching prior public emissions. Conversely
// an accepting backend paired with Missing has no such preceding public origin.
pub proof fn authenticated_origin(rows:WireLog,i:int,j:int,w:Seq<u8>)
    requires rows.len()<=usize::MAX,0<=j<i<rows.len(),
        public_input(rows[i].0,rows[i].1)==Some(w),candidate(published(rows[j]),rows[i].0,w),
    ensures at_receive(rows,i)==Some(Origin::Unique(j as usize)) ||
        (at_receive(rows,i)==Some(Origin::Ambiguous) && exists|a:int,b:int| 0<=a<b<i
            && #[trigger] candidate(published(rows[a]),rows[i].0,w)
            && #[trigger] candidate(published(rows[b]),rows[i].0,w)),
{
    let tape=public_sends(rows).take(i);
    let c=rows[i].0;
    unique_prior(tape,c,w);
    assert(tape[j]==published(rows[j]));
    match scan(tape,c,w) {
        Origin::Missing=>{ assert(!candidate(tape[j],c,w)); },
        Origin::Unique(k)=>{ if k!=j { assert(!candidate(tape[j],c,w)); }},
        Origin::Ambiguous=>{
            let (a,b)=choose|a:int,b:int| 0<=a<b<tape.len() &&
                candidate(tape[a],c,w) && candidate(tape[b],c,w);
            assert(tape[a]==published(rows[a]) && tape[b]==published(rows[b]));
        },
    }
}

}
