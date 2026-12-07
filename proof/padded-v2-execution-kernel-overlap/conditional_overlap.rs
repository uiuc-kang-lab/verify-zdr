//! Lift overlap of an observable projection to overlap of complete finite views.
use vstd::prelude::*;
verus! {

pub open spec fn common(a: nat, b: nat) -> nat {
    if a < b { a } else { b }
}

// One projected outcome. The i-th entries refer to the same complete view.
// Both arms' projected masses share one scale. Conditional counts in every
// positive bin share another scale (finite rational laws can be refined).
pub struct Bin {
    pub left: nat,
    pub right: nat,
    pub suffixes: Seq<(nat,nat)>,
}

pub open spec fn mass(b: Bin, n: nat, full_view: bool) -> nat
    recommends n <= b.suffixes.len(),
    decreases n,
{
    if n == 0 || n > b.suffixes.len() { 0 } else {
        let (a,c) = b.suffixes[(n-1) as int];
        mass(b,(n-1) as nat,full_view) +
            if full_view { common(b.left*a,b.right*c) } else { common(a,c) }
    }
}

proof fn bin_bound(b: Bin, n: nat)
    requires n <= b.suffixes.len(),
    ensures mass(b,n,true) >= common(b.left,b.right)*mass(b,n,false),
    decreases n,
{
    if n > 0 {
        let (a,c) = b.suffixes[(n-1) as int];
        let w = common(b.left,b.right);
        let m = common(a,c);
        assert(w*m <= b.left*a && w*m <= b.right*c) by (nonlinear_arith)
            requires w <= b.left, w <= b.right, m <= a, m <= c;
        bin_bound(b,(n-1) as nat);
        let prior = mass(b,(n-1) as nat,false);
        assert(mass(b,n,false) == prior + m);
        assert(mass(b,n,true) == mass(b,(n-1) as nat,true) + common(b.left*a,b.right*c));
        assert(w*m <= common(b.left*a,b.right*c));
        assert(w*(prior+m) == w*prior+w*m) by (nonlinear_arith);
        assert(mass(b,n,true) >= w*mass(b,n,false));
    } else {
        assert(common(b.left,b.right)*0nat == 0) by (nonlinear_arith);
    }
}

pub open spec fn total(bins: Seq<Bin>, full_view: bool) -> nat
    decreases bins.len(),
{
    if bins.len() == 0 { 0 } else {
        let b = bins.last();
        total(bins.drop_last(),full_view) +
            if full_view { mass(b,b.suffixes.len(),true) }
            else { common(b.left,b.right)*mass(b,b.suffixes.len(),false) }
    }
}

pub proof fn full_overlap(bins: Seq<Bin>)
    ensures total(bins,true) >= total(bins,false),
    decreases bins.len(),
{
    if bins.len() > 0 {
        let b = bins.last();
        bin_bound(b,b.suffixes.len());
        full_overlap(bins.drop_last());
    }
}

// Each bin has positive mass on both sides. In admitted units its conditional
// complete views coincide, and in all other units one observed bit differs.
// This realizes *any* proposed conditional floor, including zero.
pub proof fn sharp_single_bin(units: nat, admitted: nat)
    requires admitted <= units, units > 0,
    ensures ({
        let b = Bin {
            left: 1, right: 1,
            suffixes: seq![(admitted,admitted), ((units-admitted) as nat,0nat),
                           (0nat,(units-admitted) as nat)],
        };
        let rows = seq![b];
        total(rows,true) == admitted && total(rows,false) == admitted
    }),
{
    reveal_with_fuel(mass,4);
    reveal_with_fuel(total,2);
}

}
