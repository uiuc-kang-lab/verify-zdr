use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::{receipt_registry_law as law, signing_registry::Tables};

verus! {

#[derive(Clone, Copy)]
pub enum Input<'a> {
    Enroll(&'a [u8]),
    Sign(&'a [u8], &'a [u8]),
    Verify(&'a [u8], &'a [u8], &'a [u8], bool),
}
impl Input<'_> {
    pub open spec fn observation(self)->law::Observation<Seq<u8>> {
        match self {
            Input::Enroll(k)=>law::Observation::Enroll(k@),
            Input::Sign(k,m)=>law::Observation::Sign(k@,m@),
            Input::Verify(k,m,s,ok)=>law::Observation::Verify(k@,m@,s@,ok),
        }
    }
    pub open spec fn answer(self)->Option<bool> {
        match self {Input::Verify(_,_,_,ok)=>Some(ok),_=>None}
    }
}

#[derive(Clone, Copy)]
pub struct Slot {
    sign: bool,
    start: usize,
    split: usize,
    end: usize,
}
impl Slot {
    pub fn empty()->Self { Slot {sign:false,start:0,split:0,end:0} }
}
pub struct Monitor<'a> {
    slots: &'a mut [Slot],
    bytes: &'a mut [u8],
    count: usize,
    used: usize,
    missing: bool,
    full: bool,
}
pub enum Outcome {
    Applied { answer: Option<bool>, missing: bool },
    Capacity,
}
pub struct Result {
    pub outcome: Outcome,
    pub probes: usize,
    pub compared: usize,
    pub copied: usize,
}

spec fn contents(slots:Seq<Slot>,bytes:Seq<u8>,i:int)->(bool,Seq<u8>,Seq<u8>) {
    let slot=slots[i];
    (slot.sign,bytes.subrange(slot.start as int,slot.split as int),bytes.subrange(slot.split as int,slot.end as int))
}
spec fn stored(slots:Seq<Slot>,bytes:Seq<u8>,n:int)->(Set<Seq<u8>>,Set<(Seq<u8>,Seq<u8>)>) decreases n {
    if n<=0 {(Set::empty(),Set::empty())} else {
        let (keys,signs)=stored(slots,bytes,n-1);let slot=slots[n-1];
        let key=bytes.subrange(slot.start as int,slot.split as int);
        if slot.sign {(keys,signs.insert((key,bytes.subrange(slot.split as int,slot.end as int))))}
        else {(keys.insert(key),signs)}
    }
}
impl Monitor<'_> {
    pub closed spec fn entries(self)->nat {self.count as nat}
    pub closed spec fn stored_bytes(self)->nat {self.used as nat}
    pub closed spec fn entry_limit(self)->nat {self.slots@.len()}
    pub closed spec fn byte_limit(self)->nat {self.bytes@.len()}
    pub closed spec fn stopped(self)->bool {self.full}
    pub closed spec fn valid(self)->bool {
        &&& self.count<=self.slots@.len() && self.used<=self.bytes@.len()
        &&& self.used==(if self.count==0 {0} else {self.slots@[self.count-1].end})
        &&& forall|i:int| 0<=i<self.count ==> {
            let slot=#[trigger] self.slots@[i];
            &&& slot.start==(if i==0 {0} else {self.slots@[i-1].end})
            &&& slot.start<=slot.split<=slot.end<=self.used
            &&& !slot.sign ==> slot.split==slot.end
        }
    }
    spec fn key(self,i:int)->Seq<u8> {
        self.bytes@.subrange(self.slots@[i].start as int,self.slots@[i].split as int)
    }
    spec fn raw(self,i:int)->Seq<u8> {
        self.bytes@.subrange(self.slots@[i].split as int,self.slots@[i].end as int)
    }
    spec fn has_key(self,k:Seq<u8>,n:int)->bool {
        stored(self.slots@,self.bytes@,n).0.contains(k)
    }
    spec fn has_sign(self,k:Seq<u8>,m:Seq<u8>,n:int)->bool {
        stored(self.slots@,self.bytes@,n).1.contains((k,m))
    }
    pub closed spec fn tables(self)->Tables<Seq<u8>> {
        let (keys,signs)=stored(self.slots@,self.bytes@,self.count as int);
        Tables {monitored:keys,history:signs,missing:self.missing}
    }
    pub open spec fn needed(self,event:Input)->Option<nat> {
        match event {
            Input::Enroll(k) if !self.tables().monitored.contains(k@)=>Some(k@.len()),
            Input::Sign(k,m) if !self.tables().history.contains((k@,m@))=>Some(k@.len()+m@.len()),
            _=>None,
        }
    }
    pub open spec fn fits(self,event:Input)->bool {
        !self.stopped() && match self.needed(event) {
            Some(n)=>self.entries()<self.entry_limit() && self.stored_bytes()+n<=self.byte_limit(),
            None=>true,
        }
    }
}
impl<'a> Monitor<'a> {
    pub fn new(slots:&'a mut [Slot],bytes:&'a mut [u8])->(out:Self)
        ensures out.valid(), !out.stopped(), out.entries()==0, out.stored_bytes()==0,
            out.entry_limit()==old(slots)@.len(),out.byte_limit()==old(bytes)@.len(),
            out.tables()==law::monitored::<Seq<u8>>(Seq::empty()),
    {
        let out=Monitor{slots,bytes,count:0,used:0,missing:false,full:false};
        proof {
            assert(out.tables().monitored =~= Set::empty());assert(out.tables().history =~= Set::empty());
        }
        out
    }
}

// Compare one occupied segment. The counter counts actual paired byte reads.
fn equals(bytes:&[u8],start:usize,end:usize,needle:&[u8])->(out:(bool,usize))
    requires start<=end<=bytes.len(),
    ensures out.0==(bytes@.subrange(start as int,end as int)==needle@),out.1<=end-start,
        if end-start!=needle.len() {out.1==0} else if out.0 {out.1==needle.len()} else {
            &&& 0<out.1<=needle.len() && bytes@[start+out.1-1]!=needle@[out.1-1]
            &&& forall|j:int| 0<=j<out.1-1 ==> #[trigger] needle@[j]==bytes@[start+j]
        },
{
    if end-start!=needle.len() {return (false,0);}
    let mut i=0;
    while i<needle.len()
        invariant start<=end<=bytes.len(), end-start==needle.len(), i<=needle.len(),
            forall|j:int| 0<=j<i ==> #[trigger] needle@[j]==bytes@[start+j],
        decreases needle.len()-i,
    {
        if bytes[start+i] != needle[i] {
            proof {assert(bytes@.subrange(start as int,end as int)[i as int]!=needle@[i as int]);}
            return (false,i+1);
        }
        i+=1;
    }
    proof {assert(bytes@.subrange(start as int,end as int) =~= needle@);}
    (true,i)
}

impl Monitor<'_> {
    fn search(&self,key:&[u8],message:&[u8])->(out:(bool,bool,usize,usize))
        requires self.valid(),
        ensures out.0==self.tables().monitored.contains(key@),
            out.1==self.tables().history.contains((key@,message@)),out.2<=self.used,out.3==self.count,
    {
        let mut enrolled=false;
        let mut signed=false;
        let mut cost=0usize;
        let mut i=0usize;
        while i<self.count
            invariant self.valid(),i<=self.count,
                cost<=(if i==0 {0} else {self.slots@[i-1].end}),
                enrolled==self.has_key(key@,i as int),signed==self.has_sign(key@,message@,i as int),
            decreases self.count-i,
        {
            let slot=self.slots[i];
            let (same,kcost)=equals(self.bytes,slot.start,slot.split,key);
            cost+=kcost;
            if same {
                if slot.sign {
                    let (matched,mcost)=equals(self.bytes,slot.split,slot.end,message);
                    cost+=mcost;
                    if matched {signed=true;}
                } else {enrolled=true;}
            }
            i+=1;
        }
        (enrolled,signed,cost,i)
    }
}

fn copy(bytes:&mut [u8],at:usize,input:&[u8])
    requires at<=old(bytes).len(),input.len()<=old(bytes).len()-at,
    ensures final(bytes)@.len()==old(bytes)@.len(),
        final(bytes)@.subrange(at as int,at+input.len())==input@,
        forall|j:int| 0<=j<final(bytes)@.len() && !(at<=j<at+input.len()) ==> #[trigger] final(bytes)@[j]==old(bytes)@[j],
{
    let mut i=0usize;
    while i<input.len()
        invariant i<=input.len(),at+input.len()<=bytes.len()<=usize::MAX,bytes@.len()==old(bytes)@.len(),
            forall|j:int| 0<=j<i ==> #[trigger] bytes@[at+j]==input@[j],
            forall|j:int| 0<=j<bytes@.len() && !(at<=j<at+i) ==> #[trigger] bytes@[j]==old(bytes)@[j],
        decreases input.len()-i,
    { bytes[at+i]=input[i]; i+=1; }
    proof {
        let part=bytes@.subrange(at as int,at+input.len());
        assert forall|j:int| 0<=j<input.len() implies #[trigger] part[j]==input@[j] by {
            assert(bytes@[at+j]==input@[j]);
        }
        assert(part =~= input@);
    }
}

proof fn same_past(slots:Seq<Slot>,bytes:Seq<u8>,later:Seq<Slot>,data:Seq<u8>,limit:int,n:int)
    requires 0<=n<=limit<=slots.len(),limit<=later.len(),
        forall|i:int| 0<=i<limit ==> #[trigger] contents(slots,bytes,i)==contents(later,data,i),
    ensures stored(slots,bytes,n)==stored(later,data,n), decreases n,
{
    if n>0 {same_past(slots,bytes,later,data,limit,n-1);assert(contents(slots,bytes,n-1)==contents(later,data,n-1));}
}

pub open spec fn advance(t:Tables<Seq<u8>>,event:law::Observation<Seq<u8>>)->Tables<Seq<u8>> {
    match event {
        law::Observation::Enroll(k)=>Tables{monitored:t.monitored.insert(k),..t},
        law::Observation::Sign(k,m)=>Tables{history:t.history.insert((k,m)),..t},
        law::Observation::Verify(k,m,_,ok)=>Tables{missing:t.missing || (ok && t.monitored.contains(k) && !t.history.contains((k,m))),..t},
    }
}

impl Monitor<'_> {
    fn append(&mut self,sign:bool,key:&[u8],raw:&[u8])
        requires old(self).valid(),old(self).count<old(self).slots@.len(),
            old(self).used+key.len()+raw.len()<=old(self).bytes.len(),!sign ==> raw.len()==0,
        ensures final(self).valid(),final(self).full==old(self).full,
            final(self).count==old(self).count+1, final(self).used==old(self).used+key.len()+raw.len(),
            final(self).entry_limit()==old(self).entry_limit(), final(self).byte_limit()==old(self).byte_limit(),
            final(self).tables()==advance(old(self).tables(),if sign {law::Observation::Sign(key@,raw@)}else{law::Observation::Enroll(key@)}),
    {
        let ghost before=*self;
        let n = self.count;
        let at = self.used;
        let split = at + key.len();
        let end = split + raw.len();
        copy(self.bytes,at,key);
        copy(self.bytes,split,raw);
        self.slots[n]=Slot{sign,start:at,split,end};
        self.count+=1;
        self.used=end;
        proof {
            assert(self.bytes@.subrange(at as int,split as int) =~= key@);
            assert forall|i:int| 0<=i<n implies self.key(i)==before.key(i) && self.raw(i)==before.raw(i)
                && self.slots@[i]==before.slots@[i] by {
                let old=before.slots@[i];assert(old.end<=at);
                assert(self.key(i) =~= before.key(i));assert(self.raw(i) =~= before.raw(i));
            }
            assert(self.key(n as int)==key@ && self.raw(n as int)==raw@);
            assert forall|i:int| 0<=i<n implies #[trigger] contents(before.slots@,before.bytes@,i)==contents(self.slots@,self.bytes@,i)
                by {assert(self.key(i)==before.key(i));}
            same_past(before.slots@,before.bytes@,self.slots@,self.bytes@,n as int,n as int);

        }
    }

    /// Apply one actual observation. Capacity failure permanently stops this monitor.
    pub fn step(&mut self, event: Input) -> (out: Result)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).entry_limit()==old(self).entry_limit(), final(self).byte_limit()==old(self).byte_limit(),
            out.probes==(if old(self).stopped(){0nat}else{old(self).entries()}),out.compared<=old(self).stored_bytes(),old(self).stopped() ==> out.compared==0,
            forall|past:Seq<law::Observation<Seq<u8>>>| out.outcome is Applied && #[trigger] law::monitored(past)==old(self).tables()
                ==> final(self).tables()==law::monitored(past.push(event.observation())),
            match out.outcome {
                Outcome::Capacity=>!old(self).fits(event) && final(self).stopped() && final(self).tables()==old(self).tables()
                    && final(self).entries()==old(self).entries() && final(self).stored_bytes()==old(self).stored_bytes() && out.copied==0,
                Outcome::Applied{answer,missing}=>old(self).fits(event) && !final(self).stopped() && answer==event.answer()
                    && missing==final(self).tables().missing && final(self).tables()==advance(old(self).tables(),event.observation())
                    && final(self).entries()==old(self).entries()+if old(self).needed(event) is Some {1int} else {0int}
                    && final(self).stored_bytes()==old(self).stored_bytes()+out.copied
                    && out.copied==old(self).needed(event).unwrap_or(0nat),
            },
    {
        proof {
            assert forall|past:Seq<law::Observation<Seq<u8>>>| #[trigger] law::monitored(past)==self.tables()
                implies advance(self.tables(),event.observation())==law::monitored(past.push(event.observation())) by {
                prefix(past,event.observation(),self.tables());
            }
        }
        let ghost initial=self.tables();
        if self.full {
            return Result { outcome: Outcome::Capacity, probes: 0, compared: 0, copied: 0 };
        }
        let (key,raw,answer)=match event {
            Input::Enroll(key) => (key, &[][..], None),
            Input::Sign(key, raw) => (key, raw, None),
            Input::Verify(key, raw, _, actual) => (key, raw, Some(actual)),
        };
        let (enrolled,signed,compared,probes)=self.search(key,raw);
        let insert = match event {
            Input::Enroll(_) => !enrolled,
            Input::Sign(_,_) => !signed,
            Input::Verify(_,_,_,_) => false,
        };
        let mut copied=0usize;
        if insert {
            let room=self.bytes.len()-self.used;
            if self.count==self.slots.len() || key.len()>room || raw.len()>room-key.len() {
                self.full=true;
                return Result{outcome:Outcome::Capacity,probes,compared,copied:0};
            }
            copied=key.len()+raw.len();
            let sign=match event {Input::Sign(_,_)=>true,_=>false};
            self.append(sign,key,raw);
        } else if answer==Some(true) && enrolled && !signed {
            self.missing = true;
        }
        proof {
            if !insert {match event {
                Input::Enroll(k)=>{assert(initial.monitored.insert(k@) =~= initial.monitored);},
                Input::Sign(k,m)=>{assert(initial.history.insert((k@,m@)) =~= initial.history);},_=>{},
            }}
            assert(self.tables()==advance(initial,event.observation()));
        }
        Result {outcome:Outcome::Applied{answer,missing:self.missing},probes,compared,copied}
    }
}

pub proof fn prefix(trace:Seq<law::Observation<Seq<u8>>>,event:law::Observation<Seq<u8>>,state:Tables<Seq<u8>>)
    requires law::monitored(trace)==state,
    ensures advance(state,event)==law::monitored(trace.push(event)),
{
    assert(trace.push(event).drop_last() =~= trace);
    match event {law::Observation::Enroll(_)=>{},law::Observation::Sign(_,_)=>{},law::Observation::Verify(_,_,_,_)=>{}}
}
}

verus! {

// This bound charges every enrollment and signing request, even a duplicate.
// Verification inputs cost no persistent storage, irrespective of their size.
pub open spec fn demand(past:Seq<law::Observation<Seq<u8>>>)->(nat,nat) decreases past.len() {
    if past.len()==0 {(0,0)} else {
        let (count,bytes)=demand(past.drop_last());
        match past.last() {
            law::Observation::Enroll(k)=>(count+1,bytes+k.len()),
            law::Observation::Sign(k,m)=>(count+1,bytes+k.len()+m.len()),
            law::Observation::Verify(_,_,_,_)=>(count,bytes),
        }
    }
}
impl Monitor<'_> {
    pub open spec fn covers(self,past:Seq<law::Observation<Seq<u8>>>)->bool {
        &&& self.valid() && !self.stopped() && self.tables()==law::monitored(past)
        &&& self.entries()<=demand(past).0 && self.stored_bytes()<=demand(past).1
    }

    pub proof fn charges(&self,past:Seq<law::Observation<Seq<u8>>>,event:Input)
        requires self.covers(past),
        ensures ({let d=demand(past.push(event.observation()));
            &&& self.entries()+(if self.needed(event) is Some {1nat}else{0nat})<=d.0
            &&& self.stored_bytes()+self.needed(event).unwrap_or(0nat)<=d.1
            &&& d.0<=self.entry_limit() && d.1<=self.byte_limit() ==> self.fits(event)
        }),
    {
        assert(past.push(event.observation()).drop_last() =~= past);
        match event {Input::Enroll(_)=>{},Input::Sign(_,_)=>{},Input::Verify(_,_,_,_)=>{}}
    }

    pub fn status(&self)->(out:Option<bool>)
        ensures out==if self.stopped(){None}else{Some(self.tables().missing)},
    { if self.full {None} else {Some(self.missing)} }

}
}

verus! {

// The only source state exposed to the proof describes *past* emissions. An
// implementation may generate its next event from the previous reply and its
// own state. It receives neither counters nor the monitor's loss flag.
pub trait Source<'a>: Sized {
    spec fn emitted(&self)->Seq<law::Observation<Seq<u8>>>;
    fn pull(&mut self,previous:Option<bool>)->(out:Option<Input<'a>>)
        ensures final(self).emitted()==match out {
            Some(event)=>old(self).emitted().push(event.observation()),None=>old(self).emitted(),
        };
}
#[derive(Clone,Copy)]
pub enum End { Limit, SourceEnd, Capacity }
pub struct Work {
    pub probes: nat,
    pub compared: nat,
    pub copied: nat,
}
pub struct Run {
    pub end: End,
    pub processed: usize,
    pub feedback: Option<bool>,
    pub missing: Option<bool>,
    pub work: Ghost<Work>,
}
proof fn add_cost(sum:nat,increment:nat,n:nat,limit:nat)
    requires sum<=n*limit, increment<=limit,
    ensures sum+increment<=(n+1)*limit,
{assert((n+1)*limit==n*limit+limit) by(nonlinear_arith);}

/// Process up to fuel observations, returning the last public reply for continuation.
pub fn drive<'a, S: Source<'a>>(
    monitor: &mut Monitor,
    source: &mut S,
    fuel: usize,
    feedback: Option<bool>,
) -> (out: Run)
    requires old(monitor).covers(old(source).emitted()),
    ensures out.processed<=fuel, final(monitor).entry_limit()==old(monitor).entry_limit(),
        final(monitor).byte_limit()==old(monitor).byte_limit(),
        out.work@.probes<=(out.processed+if out.end is Capacity {1nat}else{0nat})*old(monitor).entry_limit(),
        out.work@.compared<=(out.processed+if out.end is Capacity {1nat}else{0nat})*old(monitor).byte_limit(),
        old(monitor).stored_bytes()+out.work@.copied==final(monitor).stored_bytes()<=old(monitor).byte_limit(),
        old(source).emitted()==final(source).emitted().take(old(source).emitted().len() as int),
        match out.end {
            End::Capacity=>{
                let seq=final(source).emitted();let d=demand(seq);
                &&& final(monitor).stopped() && out.missing is None && out.processed<fuel
                &&& seq.len()==old(source).emitted().len()+out.processed+1
                &&& final(monitor).tables()==law::monitored(seq.drop_last())
                &&& (d.0>final(monitor).entry_limit() || d.1>final(monitor).byte_limit())
            },
            _=>{
                &&& final(monitor).covers(final(source).emitted())
                &&& out.missing==Some(law::monitored(final(source).emitted()).missing)
                &&& final(source).emitted().len()==old(source).emitted().len()+out.processed
                &&& (out.end is Limit ==> out.processed==fuel)
                &&& out.feedback==if out.processed==0 {feedback} else {match final(source).emitted().last() {
                    law::Observation::Verify(_,_,_,ok)=>Some(ok),_=>None}}
            }
        },
{
    let mut processed = 0;
    let mut next_reply = feedback;
    let ghost mut work=Work{probes:0,compared:0,copied:0};
    while processed<fuel
        invariant processed<=fuel, monitor.covers(source.emitted()),
            monitor.entry_limit()==old(monitor).entry_limit(),monitor.byte_limit()==old(monitor).byte_limit(),
            old(source).emitted()==source.emitted().take(old(source).emitted().len() as int),
            source.emitted().len()==old(source).emitted().len()+processed,
            work.probes<=processed*monitor.entry_limit(),work.compared<=processed*monitor.byte_limit(),
            old(monitor).stored_bytes()+work.copied==monitor.stored_bytes(),
            next_reply==if processed==0 {feedback} else {match source.emitted().last(){law::Observation::Verify(_,_,_,ok)=>Some(ok),_=>None}},
        decreases fuel-processed,
    {
        let ghost previous=source.emitted();
        let event=match source.pull(next_reply) {
            None=>return Run{end:End::SourceEnd,processed,feedback:next_reply,missing:monitor.status(),work:Ghost(work)},
            Some(event)=>event,
        };
        proof {
            assert(source.emitted().drop_last() =~= previous);
            assert(source.emitted().take(old(source).emitted().len() as int) =~= old(source).emitted());
            monitor.charges(previous,event);
        }
        let result=monitor.step(event);
        proof {
            add_cost(work.probes,result.probes as nat,processed as nat,monitor.entry_limit());
            add_cost(work.compared,result.compared as nat,processed as nat,monitor.byte_limit());
            work = Work {
                probes: work.probes + (result.probes as nat),
                compared: work.compared + (result.compared as nat),
                copied: work.copied + (result.copied as nat),
            };
        }
        match result.outcome {
            Outcome::Capacity=>return Run{end:End::Capacity,processed,feedback:next_reply,missing:None,work:Ghost(work)},
            Outcome::Applied{answer,missing:_}=>next_reply=answer,
        }
        processed+=1;
    }
    Run{end:End::Limit,processed,feedback:next_reply,missing:monitor.status(),work:Ghost(work)}
}
}
