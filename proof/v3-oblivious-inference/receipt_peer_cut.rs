//! Local send returns inferable from a single-cursor peer, at any ordinary stream cut.
use vstd::prelude::*;

verus! {

pub struct Cursor {
    pub returned:nat, pub accepted:nat, pub seen:nat, pub closed:bool, pub eof:bool,
}

pub open spec fn initial()->Cursor {
    Cursor {returned:0,accepted:0,seen:0,closed:false,eof:false}
}
pub open spec fn valid(s:Cursor)->bool {
    &&& s.returned<=s.accepted<=36
    &&& s.seen<=s.accepted
    &&& s.closed ==> s.returned==s.accepted
    &&& s.eof ==> s.closed && s.seen==s.accepted
}

pub enum Event { Accept(nat), Return, Read(nat), Close, Eof, Wait }

pub open spec fn step(s:Cursor,e:Event)->Option<Cursor> {
    match e {
        Event::Accept(n)=>if !s.closed && n>0 && s.accepted+n<=36 {
            Some(Cursor{accepted:s.accepted+n,..s})
        } else {None},
        Event::Return=>if !s.closed && s.returned<s.accepted {
            Some(Cursor{returned:s.accepted,..s})
        } else {None},
        Event::Read(n)=>if n>0 && s.seen+n<=s.accepted {
            Some(Cursor{seen:s.seen+n,..s})
        } else {None},
        // Close by the caller on completion or ordinary I/O failure.
        Event::Close=>if !s.closed && s.returned==s.accepted {
            Some(Cursor{closed:true,..s})
        } else {None},
        Event::Eof=>if s.closed && s.seen==s.accepted {
            Some(Cursor{eof:true,..s})
        } else {None},
        Event::Wait=>Some(s),
    }
}

pub open spec fn run(s:Cursor,events:Seq<Event>)->Option<Cursor> decreases events.len() {
    if events.len()==0 {Some(s)}
    else {match step(s,events.first()) {
        None=>None,Some(t)=>run(t,events.drop_first()),
    }}
}

pub proof fn sound(s:Cursor,events:Seq<Event>)
    requires valid(s),
    ensures run(s,events) matches Some(t) ==> valid(t),
    decreases events.len(),
{
    if events.len()>0 {
        if let Some(t)=step(s,events.first()) {
            sound(t,events.drop_first());
        }
    }
}

pub open spec fn total(chunks:Seq<nat>)->nat decreases chunks.len() {
    if chunks.len()==0 {0} else {chunks.first()+total(chunks.drop_first())}
}
pub open spec fn reads(chunks:Seq<nat>)->Seq<Event> decreases chunks.len() {
    if chunks.len()==0 {Seq::empty()}
    else {seq![Event::Read(chunks.first())]+reads(chunks.drop_first())}
}

// Preserve the entire peer read sequence. Prior peer counts and fragmentation
// cannot improve on the interval obtained from just the final count.
proof fn read_suffix(s:Cursor,chunks:Seq<nat>,tail:Seq<Event>)
    requires s.seen+total(chunks)<=s.accepted,
        forall|i:int| 0<=i<chunks.len() ==> #[trigger] chunks[i]>0,
    ensures run(s,reads(chunks)+tail)==run(Cursor{seen:s.seen+total(chunks),..s},tail),
    decreases chunks.len(),
{
    if chunks.len()==0 {
        assert(reads(chunks)+tail =~= tail);
    } else {
        let n=chunks.first();
        let rest=chunks.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies #[trigger] rest[i]>0 by {
            assert(rest[i]==chunks[i+1]);
        }
        let events=reads(chunks)+tail;
        assert(events.first()==Event::Read(n));
        assert(events.drop_first() =~= reads(rest)+tail);
        read_suffix(Cursor{seen:s.seen+n,..s},rest,tail);
    }
}

pub proof fn fragmented(chunks:Seq<nat>,returned:nat,eof:bool)->(parts:(Seq<Event>,Seq<Event>))
    requires total(chunks)<=36, returned<=36, eof ==> total(chunks)==returned,
        forall|i:int| 0<=i<chunks.len() ==> #[trigger] chunks[i]>0,
    ensures
        parts.0.len()==3 && parts.1.len()==2,
        forall|i:int| 0<=i<parts.0.len() ==> !(#[trigger] parts.0[i] is Read) && !(parts.0[i] is Eof),
        parts.1[0]==(if eof {Event::Close} else {Event::Wait}),
        parts.1[1]==(if eof {Event::Eof} else {Event::Wait}),
        run(initial(),parts.0+(reads(chunks)+parts.1)) matches Some(s) &&
            s.seen==total(chunks) && s.eof==eof && s.returned==returned,
{
    let n=total(chunks);
    let a=if returned==0 {Event::Wait} else {Event::Accept(returned)};
    let b=if returned==0 {Event::Wait} else {Event::Return};
    let c=if n>returned {Event::Accept((n-returned) as nat)} else {Event::Wait};
    let prefix=seq![a,b,c];
    let suffix=seq![if eof {Event::Close} else {Event::Wait},if eof {Event::Eof} else {Event::Wait}];
    let ready=Cursor{accepted:if n>returned {n} else {returned},returned, ..initial()};
    let rest=reads(chunks)+suffix;
    assert((prefix+rest).drop_first().drop_first().drop_first() =~= rest);
    reveal_with_fuel(run,4);
    read_suffix(ready,chunks,suffix);
    (prefix,suffix)
}

}
