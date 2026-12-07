use vstd::prelude::*;
verus! {

pub enum Cut {
    Pending,
    EmptyEdge,
    Tail { address: u64, width: u32, low: u32, high: u32 },
}

// The adapter recognizes the original program counters. A paired store is
// one architectural access, with the address of its first lane and full width.
pub open spec fn shape(pc: u64) -> Option<(u32,u32,u32)> {
    match pc {
        0x56c374 => Some((1,1,3)), 0x56c350 => Some((4,4,7)),
        0x56c334 => Some((8,8,15)), 0x56c31c => Some((16,16,32)),
        0x56c3a4 => Some((16,33,64)), 0x56c3e4 => Some((16,65,128)),
        0x56c474 => Some((16,129,16384)), _ => None,
    }
}

pub fn family(pc: u64) -> (result: Option<(u32,u32,u32)>)
    ensures result == shape(pc),
{
    match pc {
        0x56c374 => Some((1,1,3)), 0x56c350 => Some((4,4,7)),
        0x56c334 => Some((8,8,15)), 0x56c31c => Some((16,16,32)),
        0x56c3a4 => Some((16,33,64)), 0x56c3e4 => Some((16,65,128)),
        0x56c474 => Some((16,129,16384)), _ => None,
    }
}

pub open spec fn eligible(base: u64, cut: Cut, prompt: int) -> bool {
    0 <= prompt <= 16384 && match cut {
        Cut::Pending => false,
        Cut::EmptyEdge => prompt == 0,
        Cut::Tail { address,width,low,high } =>
            1 <= width <= 16 && 1 <= low <= prompt <= high <= 16384 && address >= base &&
            address as int + width == base as int + 8 + prompt,
    }
}

pub fn ciphertext_length(base: u64, cut: Cut) -> (out: Option<u32>)
    ensures
        forall|n:int| #[trigger] eligible(base,cut,n) ==> out == Some((n + 33) as u32),
        match out { Some(v) => eligible(base,cut,v as int - 33), None => true },
{
    match cut {
        Cut::Pending => None,
        Cut::EmptyEdge => Some(33),
        Cut::Tail { address,width,low,high } => {
            if width < 1 || width > 16 || low < 1 || high < low || high > 16384
                || address < base || address - base > 16392 { return None; }
            let end_offset = (address - base) as u32 + width;
            if end_offset < low + 8 || end_offset > high + 8 { return None; }
            Some(end_offset + 25)
        },
    }
}

// A visit to the common join PC also occurs after a nonempty copy returns.
// Only a directly observed zero branch can identify an empty prompt.
pub fn observe_edge(base: u64, pc: u64, successor: u64, address: u64, width: u32)
    -> (out: Option<u32>)
    ensures
        pc == 0x38edec && successor == 0x38ee00 && width == 0 ==> out == Some(33),
        successor == 0x38ee00 && pc != 0x38edec ==> out == None,
        out == Some(33) ==> pc == 0x38edec && successor == 0x38ee00 && width == 0,
        match shape(pc) {
            Some((w,lo,hi)) => forall|n:int|
                (width == w && successor == pc as int + 4
                 && #[trigger] eligible(base, Cut::Tail {address,width,low:lo,high:hi}, n))
                ==> out == Some((n + 33) as u32),
            None => true,
        },
        (out.is_some() && out != Some(33)) ==> (pc <= 0x56c474 && successor == pc + 4),
{
    if pc == 0x38edec && successor == 0x38ee00 && width == 0 {
        assert(eligible(base, Cut::EmptyEdge, 0));
        return ciphertext_length(base, Cut::EmptyEdge);
    }
    match family(pc) {
        Some((w, low, high)) if pc <= 0x56c474 && successor == pc + 4 && width == w =>
            ciphertext_length(base, Cut::Tail {address, width, low, high}),
        _ => ciphertext_length(base, Cut::Pending),
    }
}

// Exact addresses distinguish these prompts. Coarsening just the two store
// locations to line or page numbers can remove that distinction.
pub proof fn coarsened_pair()
    ensures (4096 + 8 + 222 - 16) / 64 == (4096 + 8 + 223 - 16) / 64,
            (4096 + 8 + 222 - 16) / 4096 == (4096 + 8 + 223 - 16) / 4096,
            (222 + 33) / 256 != (223 + 33) / 256,
{}

} // verus!

fn main() {
    let args: Vec<u64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    assert_eq!(args.len(), 5);
    let width = u32::try_from(args[4]).unwrap();
    match observe_edge(args[0], args[1], args[2], args[3], width) {
        Some(n) => for byte in n.to_be_bytes() { print!("{byte:02x}"); },
        None => print!("wait"),
    }
    println!();
}
