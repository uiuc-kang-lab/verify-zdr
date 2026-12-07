use vstd::prelude::*;
verus! {

#[derive(Copy,Clone,PartialEq,Eq,Debug)]
pub enum Owner { Unborn, Local(u32), Response(u32), Wiping(u32), Released(u32) }
#[derive(Copy,Clone,PartialEq,Eq,Debug)]
pub enum Event { Allocate(u32), MoveToResponse, BeginDrop, FinishDrop, Observe }

pub open spec fn declared(s:Owner) -> nat {
    match s { Owner::Unborn=>0, Owner::Local(n)|Owner::Response(n)|Owner::Wiping(n)|Owner::Released(n)=>n as nat }
}
pub open spec fn due(s:Owner) -> nat {
    match s { Owner::Local(n)|Owner::Response(n)|Owner::Wiping(n)=>n as nat, _=>0 }
}
pub open spec fn credited(s:Owner) -> nat {
    match s { Owner::Released(n)=>n as nat, _=>0 }
}
pub open spec fn next(s:Owner,e:Event) -> Option<Owner> {
    match (s,e) {
        (Owner::Unborn,Event::Allocate(n)) => Some(Owner::Local(n)),
        (Owner::Local(n),Event::MoveToResponse) => Some(Owner::Response(n)),
        (Owner::Local(n),Event::BeginDrop)|(Owner::Response(n),Event::BeginDrop) => Some(Owner::Wiping(n)),
        (Owner::Wiping(n),Event::FinishDrop) => Some(Owner::Released(n)),
        (_,Event::Observe) => Some(s),
        _ => None,
    }
}

pub fn step(s:Owner,e:Event) -> (out:Option<Owner>)
    ensures out==next(s,e),
{
    match (s,e) {
        (Owner::Unborn,Event::Allocate(n)) => Some(Owner::Local(n)),
        (Owner::Local(n),Event::MoveToResponse) => Some(Owner::Response(n)),
        (Owner::Local(n),Event::BeginDrop)|(Owner::Response(n),Event::BeginDrop) => Some(Owner::Wiping(n)),
        (Owner::Wiping(n),Event::FinishDrop) => Some(Owner::Released(n)),
        (_,Event::Observe) => Some(s),
        _ => None,
    }
}

// The tag is an allocation identity for this request, not the value of its bytes.
pub struct Mark {pub tag:u8,pub event:Event}
pub open spec fn history(tag:u8,marks:Seq<Mark>) -> Option<Owner>
    decreases marks.len(),
{
    if marks.len()==0 {Some(Owner::Unborn)}
    else if marks.last().tag!=tag {history(tag,marks.drop_last())}
    else {match history(tag,marks.drop_last()) {
        None=>None, Some(s)=>next(s,marks.last().event),
    }}
}
pub proof fn one_credit(tag:u8,marks:Seq<Mark>,e:Event)
    requires history(tag,marks) is Some && next(history(tag,marks).unwrap(),e) is Some,
    ensures ({
        let before=history(tag,marks).unwrap();
        let after=history(tag,marks.push(Mark{tag,event:e})).unwrap();
        declared(after)==due(after)+credited(after)
        && (e!=Event::FinishDrop ==> credited(after)==credited(before))
        && (e==Event::FinishDrop ==> before is Wiping && after is Released
            && due(after)==0 && credited(after)==declared(before)
            && next(after,Event::FinishDrop) is None)
        && (e==Event::MoveToResponse ==> after is Response && due(after)==due(before))
        && (e==Event::BeginDrop ==> after is Wiping && due(after)==due(before))
    }),
{
    let ext=marks.push(Mark{tag,event:e});
    assert(ext.drop_last()==marks);
}
pub proof fn earlier_cut(tag:u8,marks:Seq<Mark>,cut:int)
    requires 0<=cut<=marks.len(),history(tag,marks) is Some,
    ensures history(tag,marks.take(cut)) is Some,
    decreases marks.len(),
{
    if cut==marks.len() {assert(marks.take(cut)==marks);}
    else {
        assert(marks.drop_last().take(cut)==marks.take(cut));
        earlier_cut(tag,marks.drop_last(),cut);
    }
}
pub proof fn separate_owners(tag:u8,other:u8,marks:Seq<Mark>,event:Event)
    requires tag!=other,
    ensures history(tag,marks.push(Mark{tag:other,event}))==history(tag,marks),
{assert(marks.push(Mark{tag:other,event}).drop_last()==marks);}

// Fragment appended by an ordinary destructor which returns. No credit is
// granted to the prefix ending at BeginDrop.
pub open spec fn dropped(xs:Seq<Mark>,tag:u8)->Seq<Mark> {
    xs.push(Mark{tag,event:Event::BeginDrop}).push(Mark{tag,event:Event::FinishDrop})
}
pub proof fn returned_drop(tag:u8,xs:Seq<Mark>,n:u32)
    requires history(tag,xs)==Some(Owner::Local(n)) || history(tag,xs)==Some(Owner::Response(n)),
    ensures history(tag,xs.push(Mark{tag,event:Event::BeginDrop}))==Some(Owner::Wiping(n)),
        history(tag,dropped(xs,tag))==Some(Owner::Released(n)),
{
    assert(xs.push(Mark{tag,event:Event::BeginDrop}).drop_last()==xs);
    assert(dropped(xs,tag).drop_last()==xs.push(Mark{tag,event:Event::BeginDrop}));
}
pub proof fn other_dropped(tag:u8,other:u8,xs:Seq<Mark>)
    requires tag!=other,
    ensures history(tag,dropped(xs,other))==history(tag,xs),
{
    separate_owners(tag,other,xs,Event::BeginDrop);
    separate_owners(tag,other,xs.push(Mark{tag:other,event:Event::BeginDrop}),Event::FinishDrop);
}

// After the exact response moves to the caller, dropping the short-lived
// plaintext and record buffers cannot discharge that distinct result owner.
// A returned or failed output borrow also leaves the result obligation intact.
pub proof fn moved_response(xs:Seq<Mark>,record:u8,work:u8,exact:u8,n:u32)
    requires record!=work,record!=exact,work!=exact,history(exact,xs)==Some(Owner::Local(n)),
    ensures ({
        let moved=xs.push(Mark{tag:exact,event:Event::MoveToResponse});
        let returned=dropped(dropped(moved,work),record);
        let borrowed=returned.push(Mark{tag:exact,event:Event::Observe});
        history(exact,returned)==Some(Owner::Response(n)) &&
        history(exact,borrowed)==Some(Owner::Response(n)) &&
        history(exact,dropped(borrowed,exact))==Some(Owner::Released(n))
    }),
{
    let moved=xs.push(Mark{tag:exact,event:Event::MoveToResponse});
    assert(moved.drop_last()==xs);
    other_dropped(exact,work,moved);
    other_dropped(exact,record,dropped(moved,work));
    let returned=dropped(dropped(moved,work),record);
    let borrowed=returned.push(Mark{tag:exact,event:Event::Observe});
    assert(borrowed.drop_last()==returned);
    returned_drop(exact,borrowed,n);
}

// Source-level zero effect of exactly the completed prefix of byte writes.
// No allocation is accessed by the proof or fixture after its destruction.
pub open spec fn cleared(before: Seq<Option<u8>>, after: Seq<Option<u8>>, k:nat)->bool {
    k <= before.len() && after.len()==before.len() &&
    forall|i:int| 0<=i<before.len() ==> #[trigger] after[i] == if i<k {Some(0u8)} else {before[i]}
}
pub proof fn one_byte(before:Seq<Option<u8>>,now:Seq<Option<u8>>,k:nat)
    requires k<before.len(),cleared(before,now,k),
    ensures cleared(before,now.update(k as int,Some(0u8)),k+1),
{}
pub proof fn full_capacity_pass(before:Seq<Option<u8>>,after_first:Seq<Option<u8>>,now:Seq<Option<u8>>,len:nat,k:nat)
    requires cleared(before,after_first,len),cleared(after_first,now,k),
    ensures cleared(before,now,if len>=k {len} else {k}),
        k==before.len() ==> forall|i:int| 0<=i<before.len() ==> #[trigger] now[i]==Some(0u8),
{
    assert forall|i:int| 0<=i<now.len() implies #[trigger] now[i]==if i<len || i<k {Some(0u8)} else {before[i]} by {
        assert(after_first[i]==if i<len {Some(0u8)} else {before[i]});
    }
}

// The replay requires the identical predicate in the production record module.
pub open spec fn response_valid(bytes: Seq<u8>, expected_id: Seq<u8>, maximum: usize) -> bool {
    expected_id.len() == 8 && bytes.len() >= 10 && bytes.len() - 10 <= maximum
        && bytes[0] == 2
        && (forall|i: int| 0 <= i < 8 ==> #[trigger] bytes[i + 1] == expected_id[i])
        && bytes[9] <= 3
        && (bytes[9] != 0 ==> bytes.len() == 10)
}
pub proof fn valid_response_moves(bytes:Seq<u8>,id:Seq<u8>,maximum:usize,code:u8)
    requires response_valid(bytes,id,maximum),code==bytes[9],
    ensures code<=3 && bytes.len()>=10 && (code==0 || bytes.len()==10)
        && bytes.len()<=maximum+10,
{}

// Bounds count logical owner extents. They exclude spare capacity, third-party
// copies, ciphertext, transport objects, compiler temporaries and allocator use.
pub proof fn client_peak(l:nat,m:nat,n:nat)
    requires 8<=l<=16392,m<=61440,n<=m+10,
    ensures 16385+l<=32777,
        l+(l+9)+(m+10)+n==2*l+m+n+19,
        l+(l+9)+(m+10)+n<=2*l+2*m+29,
        2*l+2*m+29<=155693,
        16392+(16392+9)+(61440+10)+(61440+10)==155693,
{}
}
