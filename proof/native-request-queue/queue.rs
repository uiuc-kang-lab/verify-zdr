use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub enum Decision {
    Invalid,
    Wait,
    Byte(u8),
}

// The bounds concern encoded user bodies. The frame consists of four header
// octets, the nine-byte request envelope, the body and the 16-byte tag.
pub open spec fn compatible(
    body: int, low: u32, high: u32, consumed: u32, queued: u32, complete: bool,
) -> bool {
    &&& 8 <= low <= body <= high <= 61440
    &&& consumed <= 2
    &&& consumed + queued <= body + 29
    &&& complete ==> consumed + queued == body + 29
}

pub open spec fn third(body: int) -> int {
    (body + 25) / 256
}

pub open spec fn word_bytes(value: u32) -> Seq<u8> {
    seq![((value >> 24) as u8), ((value >> 16) as u8), ((value >> 8) as u8), (value as u8)]
}

// The production word encoder used by effects::frame has this octet at index two.
pub proof fn frame_word(body:u32)
    requires 8 <= body <= 61440,
    ensures word_bytes((body + 25) as u32)[2] == third(body as int),
{
    let n = (body + 25) as u32;
    assert(((n >> 8) as u8) as u32 == n / 256) by(bit_vector)
        requires n <= 61465;
}

// Uniqueness is relative to these two counters, the approved length interval,
// and any independently established full-arrival premise.
pub fn decide(low: u32, high: u32, consumed: u32, queued: u32, complete: bool) -> (answer: Decision)
    ensures
        match answer {
            Decision::Invalid => forall|body: int| !#[trigger] compatible(body,low,high,consumed,queued,complete),
            Decision::Wait =>
                exists|a:int,b:int|
                    #[trigger] compatible(a,low,high,consumed,queued,complete)
                    && #[trigger] compatible(b,low,high,consumed,queued,complete) && third(a) != third(b),
            Decision::Byte(byte) =>
                (exists|body:int| #[trigger] compatible(body,low,high,consumed,queued,complete))
                && (forall|body:int| #[trigger] compatible(body,low,high,consumed,queued,complete)
                       ==> third(body) == byte),
        },
{
    if low < 8 || high < low || high > 61440 || consumed > 2 || queued > high + 29 - consumed {
        return Decision::Invalid;
    }
    let arrived = consumed + queued;
    if complete && arrived < low + 29 {
        return Decision::Invalid;
    }
    let first = if arrived > low + 29 { arrived - 29 } else { low };
    let last = if complete { first } else { high };
    assert(compatible(first as int,low,high,consumed,queued,complete));
    assert(compatible(last as int,low,high,consumed,queued,complete));
    let digit = (first + 25) / 256;
    if digit != (last + 25) / 256 {
        return Decision::Wait;
    }
    assert forall|body:int| #[trigger] compatible(body,low,high,consumed,queued,complete)
        implies third(body) == digit by {
        assert(first <= body <= last);
    }
    Decision::Byte(digit as u8)
}

// A completed write is not itself permission to classify a nonempty read queue as complete.
// The same counts permit both a completed shortest frame and a partial longer frame.
pub proof fn completion_is_an_extra_premise()
    ensures compatible(8,8,232,2,35,false), compatible(232,8,232,2,35,false),
            compatible(8,8,232,2,35,true), !compatible(232,8,232,2,35,true),
            third(8) != third(232),
{}

// In the selected policy the third byte is determined as soon as 16,388
// frame bytes have arrived, even without a full-arrival premise.
pub proof fn last_bucket_needs_no_completion(body:int, consumed:u32, queued:u32)
    requires compatible(body,8,16392,consumed,queued,false), consumed + queued >= 16388,
    ensures third(body) == 64,
{}

// One fewer byte admits both header digits. At saturation the body size is unique.
pub proof fn sharp_last_bucket_and_saturation(body:int, consumed:u32, queued:u32)
    requires consumed <= 2,
    ensures
        (consumed + queued == 16387 ==> compatible(16358,8,16392,consumed,queued,false)
            && compatible(16359,8,16392,consumed,queued,false) && third(16358) != third(16359)),
        (consumed + queued == 16421 && compatible(body,8,16392,consumed,queued,false) ==> body == 16392),
{}

} // verus!

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let values: Vec<u32> = args.iter().map(|s| s.parse().unwrap()).collect();
    assert_eq!(values.len(), 5);
    assert!(values[4] <= 1);
    match decide(values[0], values[1], values[2], values[3], values[4] == 1) {
        Decision::Invalid => println!("invalid"),
        Decision::Wait => println!("wait"),
        Decision::Byte(b) => println!("{}", b),
    }
}
