// Linux descriptor provenance on a normally successful bootstrap harden path.
use vstd::prelude::*;

verus! {

pub enum Object {
    Inherited(int),
    NullOpenedByService,
}

pub type Table = Map<int, Object>;

pub open spec fn linux_fd(fd: int) -> bool {
    0 <= fd <= 0x7fff_ffff
}

pub open spec fn valid(t: Table) -> bool {
    forall|fd: int| #[trigger] t.dom().contains(fd) ==> linux_fd(fd)
}

pub open spec fn close_range(t: Table, first: int, last: int) -> Table {
    Map::new(t.dom().filter(|fd: int| !(first <= fd <= last)), |fd: int| t[fd])
}

pub open spec fn duplicate(t: Table, source: int, target: int) -> Table {
    if source == target { t } else { t.insert(target, t[source]) }
}

// Linux chooses the lowest free descriptor. The proof works for any free one.
pub open spec fn opened(t: Table, null_fd: int) -> Table {
    close_range(t, 3, 0xffff_ffff).insert(null_fd, Object::NullOpenedByService)
}

pub open spec fn redirected(t: Table, null_fd: int) -> Table {
    let input = duplicate(opened(t, null_fd), null_fd, 0);
    let output = duplicate(input, null_fd, 1);
    duplicate(output, null_fd, 2)
}

pub open spec fn finish(t: Table, null_fd: int, close_succeeded: bool) -> Table {
    let redirected = redirected(t, null_fd);
    if null_fd > 2 && close_succeeded { redirected.remove(null_fd) } else { redirected }
}

pub proof fn only_null_survives(t: Table, null_fd: int, close_succeeded: bool)
    requires
        valid(t),
        linux_fd(null_fd),
        !close_range(t, 3, 0xffff_ffff).dom().contains(null_fd),
    ensures
        forall|fd: int| 0 <= fd <= 2 ==> (
            #[trigger] finish(t, null_fd, close_succeeded).dom().contains(fd)
                && finish(t, null_fd, close_succeeded)[fd] is NullOpenedByService
        ),
        forall|fd: int| #[trigger] finish(t, null_fd, close_succeeded).dom().contains(fd) ==> (
            finish(t, null_fd, close_succeeded)[fd] is NullOpenedByService
                && (0 <= fd <= 2 || (null_fd > 2 && fd == null_fd && !close_succeeded))
        ),
{
    let f = finish(t, null_fd, close_succeeded);
    assert forall|fd: int| 0 <= fd <= 2 implies (
        #[trigger] f.dom().contains(fd) && f[fd] is NullOpenedByService
    ) by {
        if fd != 0 && fd != 1 { assert(fd == 2); }
    }
    assert forall|fd: int| #[trigger] f.dom().contains(fd) implies (
        f[fd] is NullOpenedByService
            && (0 <= fd <= 2 || (null_fd > 2 && fd == null_fd && !close_succeeded))
    ) by {
        if fd != 0 && fd != 1 && fd != 2 && fd != null_fd {
            assert(t.dom().contains(fd));
            assert(linux_fd(fd));
        }
    }
}
}
