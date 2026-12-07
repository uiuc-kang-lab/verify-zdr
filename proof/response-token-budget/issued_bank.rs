//! Attach the same returned dispatcher call to both transition tables.
use super::{compact_game::Use,cursor_bank::{self,Pair}};
use crate::{fair_cursor::Cursor,lazy_sizing,mixed_sizing::{self as mixed,Action,Move},
    original_game::preloaded_trial as stored};
use vstd::prelude::*;

verus! {

pub type Returned<'t,S,J,U,A> = mixed::Transition<(S,J,Cursor<'t>),(),U,A>;
pub type IssuedPair<S,J,U,A> = Pair<S,J,mixed::View,(U,Option<usize>),Move<A>>;

pub open spec fn draw<S,J,U,A>() -> Use<(S,J),(U,Option<usize>),Move<A>> {
    |_,_,a:Move<A>| a matches Move::At(Action::Submit(..))
}

pub open spec fn pair<'t,S,J,U,A>(e:Returned<'t,S,J,U,A>)->IssuedPair<S,J,U,A> {
    Pair{stored:stored::step(e),normalized:lazy_sizing::project(e)}
}

/// The mixed dispatcher's returned-record postcondition suffices for insertion.
/// The same action determines whether to advance the cursor and expose a word.
pub proof fn issued<'t,S,J,U,A>(e:Returned<'t,S,J,U,A>)
    requires mixed::cursor_record(e),
    ensures cursor_bank::shape(pair(e),draw()),
        pair(e).stored.row()==e.row() && pair(e).normalized.row()==e.row(),
{
    stored::preserve_step(e);
}
}
