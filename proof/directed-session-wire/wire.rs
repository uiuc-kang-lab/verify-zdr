use vstd::prelude::*;
verus! {

// The checker copies these sources verbatim from offer, effects, and the
// successful frame journal. Each retains its original verification contract.
mod offer {
    use vstd::prelude::*;
    verus! {
        // SOURCE_WORDS
    }
}
// SOURCE_FRAME
// SOURCE_FIRST_U32

pub open spec fn bounded(payloads: Seq<Seq<u8>>) -> bool {
    forall|i:int| 0 <= i < payloads.len() ==> 0 < #[trigger] payloads[i].len() <= u32::MAX
}

// 'send' says whether this direction contains the first remaining frame.
pub open spec fn direction(payloads: Seq<Seq<u8>>, send: bool) -> Seq<u8>
    decreases payloads.len(),
{
    if payloads.len() == 0 { Seq::empty() }
    else {
        let rest = direction(payloads.skip(1), !send);
        if send { frame(payloads[0]) + rest } else { rest }
    }
}

pub proof fn split_one(left: Seq<u8>, right: Seq<u8>, left_tail: Seq<u8>, right_tail: Seq<u8>)
    requires left.len() <= u32::MAX, right.len() <= u32::MAX,
             frame(left) + left_tail == frame(right) + right_tail,
    ensures left == right, left_tail == right_tail,
{
    let bytes = frame(left) + left_tail;
    assert(bytes =~= offer::word_bytes(left.len() as u32) + (left + left_tail));
    assert(bytes =~= offer::word_bytes(right.len() as u32) + (right + right_tail));
    first_u32(left.len() as u32, left + left_tail);
    first_u32(right.len() as u32, right + right_tail);
    assert(left.len() == right.len());
    assert(bytes.subrange(4, 4 + left.len() as int) =~= left);
    assert(bytes.subrange(4, 4 + right.len() as int) =~= right);
    assert(bytes.skip(4 + left.len() as int) =~= left_tail);
    assert(bytes.skip(4 + right.len() as int) =~= right_tail);
}

pub proof fn unique(left: Seq<Seq<u8>>, right: Seq<Seq<u8>>)
    requires left.len() == right.len(), bounded(left), bounded(right),
             direction(left, true) == direction(right, true),
             direction(left, false) == direction(right, false),
    ensures left == right,
    decreases left.len(),
{
    if left.len() > 0 {
        let a = left.skip(1);
        let b = right.skip(1);
        split_one(left[0], right[0], direction(a, false), direction(b, false));
        assert forall|i:int| 0 <= i < a.len() implies 0 < #[trigger] a[i].len() <= u32::MAX by {
            assert(a[i] == left[i + 1]);
        }
        assert forall|i:int| 0 <= i < b.len() implies 0 < #[trigger] b[i].len() <= u32::MAX by {
            assert(b[i] == right[i + 1]);
        }
        unique(a, b);
        assert(left =~= seq![left[0]] + a);
        assert(right =~= seq![right[0]] + b);
    } else {
        assert(left =~= right);
    }
}

mod journal {
    use vstd::prelude::*;
    verus! {
        // SOURCE_FRAME_TYPE
        // SOURCE_LIMITS
    }
}
pub open spec fn bodies(log: Seq<journal::Frame>) -> Seq<Seq<u8>> {
    Seq::new(log.len(), |i:int| log[i].data())
}
proof fn journal_bounds(log: Seq<journal::Frame>, p: nat, r: nat)
    requires journal::lens(log, p, r),
    ensures bounded(bodies(log)),
{
    let b = bodies(log);
    assert forall|i:int| 0 <= i < b.len() implies 0 < #[trigger] b[i].len() <= u32::MAX by {
        assert(b[i] == log[i].data());
        if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {}
        else if i==4 {} else if i==5 {} else { assert(i==6); }
    }
}

pub proof fn journal_unique(a: Seq<journal::Frame>, b: Seq<journal::Frame>, p: nat, r: nat, q: nat, s: nat)
    requires journal::lens(a,p,r), journal::lens(b,q,s),
             direction(bodies(a), true) == direction(bodies(b), true),
             direction(bodies(a), false) == direction(bodies(b), false),
    ensures a == b, p == q, r == s,
{
    journal_bounds(a,p,r);
    journal_bounds(b,q,s);
    unique(bodies(a), bodies(b));
    assert forall|i:int| 0 <= i < 7 implies #[trigger] a[i] == b[i] by {
        assert(a[i].data() == bodies(a)[i] && b[i].data() == bodies(b)[i]);
        assert((a[i] is Send) == journal::direction(i));
        assert((b[i] is Send) == journal::direction(i));
        if a[i] is Send {} else {}
    }
    assert(a =~= b);
}

// Preserve the prefix already sent in this same direction. The executable
// writes its header via the original offer::write_word.
pub fn append_frame(out: &mut Vec<u8>, body: &[u8])
    requires 0 < body.len() <= u32::MAX,
    ensures final(out)@ == old(out)@ + frame(body@),
{
    let ghost base = out@;
    let mut header = [0u8; 4];
    offer::write_word(&mut header, 0, body.len() as u32);
    assert(header@.subrange(0, 4) =~= header@);
    out.extend_from_slice(&header);
    out.extend_from_slice(body);
    assert(out@ =~= base + frame(body@));
}

pub open spec fn payload_views(values: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    Seq::new(values.len(), |i:int| values[i]@)
}

pub fn emit_ordered(payloads: &[Vec<u8>], i: usize, toward_service: bool,
                    to_service: &mut Vec<u8>, to_client: &mut Vec<u8>)
    requires i <= payloads.len() <= 7, bounded(payload_views(payloads@)),
    ensures ({
        let rest = payload_views(payloads@).skip(i as int);
        final(to_service)@ == old(to_service)@ + direction(rest, toward_service) &&
        final(to_client)@ == old(to_client)@ + direction(rest, !toward_service)
    }),
    decreases payloads.len() - i,
{
    let ghost all = payload_views(payloads@);
    let ghost rest = all.skip(i as int);
    let ghost base = to_service@;
    let ghost reverse = to_client@;
    if i < payloads.len() {
        assert(0 < all[i as int].len() <= u32::MAX);
        assert(rest[0] == payloads@[i as int]@);
        assert(rest.skip(1) =~= all.skip(i+1));
        if toward_service {
            append_frame(to_service, &payloads[i]);
        } else {
            append_frame(to_client, &payloads[i]);
        }
        emit_ordered(payloads, i+1, !toward_service, to_service, to_client);
        assert(to_service@ =~= base + direction(rest, toward_service));
        assert(to_client@ =~= reverse + direction(rest, !toward_service));
    } else {
        assert(rest.len() == 0);
    }
}
}
