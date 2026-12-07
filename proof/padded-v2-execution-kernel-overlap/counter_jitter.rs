//! Couple two uniform integer release delays for ordered base times.
use vstd::prelude::*;
verus! {

pub open spec fn later_draw(u: int, shift: int, width: int) -> int {
    if u >= shift { u - shift } else { width - shift + u }
}

pub open spec fn earlier_draw(v: int, shift: int, width: int) -> int {
    if v < width - shift { v + shift } else { v - (width - shift) }
}

pub proof fn uniform_release(early: int, late: int, width: int, u: int, v: int)
    requires 0 <= early <= late, 0 <= late - early < width,
             0 <= u < width, 0 <= v < width,
    ensures ({
        let d = late - early;
        let mapped = later_draw(u, d, width);
        let inverse = earlier_draw(v, d, width);
        &&& 0 <= mapped < width && 0 <= inverse < width
        &&& earlier_draw(mapped, d, width) == u
        &&& later_draw(inverse, d, width) == v
        &&& (early + u != late + mapped) == (u < d)
    }),
{}

}
