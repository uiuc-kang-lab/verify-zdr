use vstd::prelude::*;
use crate::{alias, book, ledger, native};
use ledger::{Kind, Row};

verus! {

// native::BELOW_SP is emitted from the BL/save pair and rebound coordinate systems.
pub open spec fn address(sp: u64, octet: int) -> int {
    sp as int - native::BELOW_SP as int + octet
}

pub proof fn release_of_word_byte(
    b: book::Book, id: u64, to: u64, c: usize, rows: Seq<Row>,
    cx: Seq<alias::Context>, p: alias::Platform, octet: int,
)
    requires book::sound(b), book::may_grant(b, id, to, c, rows, cx, p), 0 <= octet < 8
    ensures ({
        let sp = b.epochs[id].sp;
        let page = address(sp, octet) / 4096;
        let j = page - ledger::lo(sp);
        let row = rows[j];
        let post = book::grant(b, id, to, rows);
        0 <= j < rows.len() && c < row.removed <= row.source < row.last
        && row.last < row.allocation < row.clear < b.tape.len()
        && b.tape[row.removed as int].e.page == page
        && b.tape[row.removed as int].e.frame == b.epochs[id].claims[j].frame
        && b.tape[row.clear as int].e.kind == Kind::ClearReturned
        && b.tape[row.clear as int].e.frame == row.frame
        && b.tape[row.clear as int].e.bytes == 4096
        && post.cells[row.frame] == (book::Cell { owner: to, generation: Some(row.allocation as nat) })
    })
{
    let ep = b.epochs[id];
    let byte = address(ep.sp, octet);
    let j = byte / 4096 - ledger::lo(ep.sp);
    ledger::covered_byte(alias::events(b.tape), ep.sp, ep.owner, to, c, id, rows, byte);
    book::transfer_byte(b, id, to, c, rows, cx, p, byte, 0);
    assert(ledger::chain(alias::events(b.tape), ep.sp, byte / 4096, id, to, rows[j]));
}

// There may be arbitrarily many events for other workers before this stop.
pub proof fn cannot_transfer_at_first_exit(
    b: book::Book, id: u64, to: u64, c: usize, rows: Seq<Row>,
    cx: Seq<alias::Context>, p: alias::Platform,
)
    requires book::sound(b), b.tape.len() > 0,
        b.tape.last().e.kind == Kind::CancelExit && b.tape.last().e.epoch == id,
        forall|i: int| 0 <= i < b.tape.len() - 1 ==> {
            let e = (#[trigger] b.tape[i]).e;
            e.kind != Kind::CancelExit || e.epoch != id
        }
    ensures !book::may_grant(b, id, to, c, rows, cx, p),
        book::step(b, book::Action::Transfer(id, to, c, rows, cx, p)) == b
{
    if book::may_grant(b, id, to, c, rows, cx, p) {
        assert(b.tape[c as int].e.kind == Kind::CancelExit && b.tape[c as int].e.epoch == id);
        release_of_word_byte(b, id, to, c, rows, cx, p, 0);
    }
}
}
