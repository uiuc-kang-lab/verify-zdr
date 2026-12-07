use vstd::prelude::*;
verus! {

// Row j lists the nonnegative weights of all header values at one observation.
// A publication outside a row's supported alphabet earns zero.
pub open spec fn credit(row: Seq<nat>, choice: int) -> nat {
    if 0 <= choice < row.len() { row[choice] } else { 0 }
}

pub open spec fn argmax(row: Seq<nat>) -> int
    decreases row.len(),
{
    if row.len() == 0 { -1 }
    else {
        let earlier = row.drop_last();
        let k = argmax(earlier);
        if row.last() >= credit(earlier, k) { row.len() as int - 1 } else { k }
    }
}

pub proof fn row_optimal(row: Seq<nat>, choice: int)
    ensures
        row.len() > 0 ==> 0 <= argmax(row) < row.len(),
        credit(row, choice) <= credit(row, argmax(row)),
    decreases row.len(),
{
    if row.len() > 0 {
        let earlier = row.drop_last();
        let k = argmax(earlier);
        row_optimal(earlier, choice);
        if earlier.len() > 0 {
            assert(credit(row,k) == credit(earlier,k));
        }
        if 0 <= choice < earlier.len() {
            assert(credit(row,choice) == credit(earlier,choice));
        }
    }
}

pub open spec fn score(rows: Seq<Seq<nat>>, pick: spec_fn(int)->int) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        score(rows.drop_last(),pick) + credit(rows.last(),pick(rows.len() as int - 1))
    }
}

pub open spec fn capacity(rows: Seq<Seq<nat>>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        capacity(rows.drop_last()) + credit(rows.last(),argmax(rows.last()))
    }
}

pub proof fn best_possible(rows: Seq<Seq<nat>>, pick: spec_fn(int)->int)
    ensures score(rows,pick) <= capacity(rows),
            (forall|j:int| 0 <= j < rows.len() ==> #[trigger] pick(j) == argmax(rows[j]))
                ==> score(rows,pick) == capacity(rows),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let before = rows.drop_last();
        best_possible(before,pick);
        row_optimal(rows.last(),pick(rows.len() as int-1));
        if forall|j:int| 0 <= j < rows.len() ==> #[trigger] pick(j) == argmax(rows[j]) {
            assert forall|j:int| 0 <= j < before.len() implies #[trigger] pick(j) == argmax(before[j]) by {
                assert(before[j] == rows[j]);
            }
        }
    }
}

pub proof fn attaining_public_table(rows: Seq<Seq<nat>>)
    ensures score(rows,|j:int| argmax(rows[j])) == capacity(rows),
{
    let pick = |j:int| argmax(rows[j]);
    best_possible(rows,pick);
}

// Number of equiprobable choices i in [0,n) also lying in [lo,hi).
pub open spec fn hits(n:nat,lo:int,hi:int) -> nat
    decreases n,
{
    if n == 0 {0} else {hits((n-1) as nat,lo,hi) + if lo <= n-1 < hi {1nat} else {0nat}}
}

pub open spec fn smaller(x:int,y:int) -> int {if x<y{x}else{y}}
pub open spec fn larger(x:int,y:int) -> int {if x>y{x}else{y}}
pub open spec fn overlap(n:nat,lo:int,hi:int) -> nat {
    larger(0,smaller(n as int,hi) - larger(0,lo)) as nat
}

pub proof fn exact_cell(n:nat,lo:int,hi:int)
    ensures hits(n,lo,hi) == overlap(n,lo,hi),
    decreases n,
{
    if n>0 {exact_cell((n-1) as nat,lo,hi);}
}

// q is the coarse tail bucket minus the known prefix bucket. digit indexes
// the 32 equally sized third-byte groups; the actual third byte is 1+digit.
pub proof fn menu_coordinates(i:int, residue:int, g:int, q:int, digit:int)
    requires 0<=i<8192, g==1 || g==64 || g==4096, 0<=residue<g,
    ensures
        (residue + 215 + i)/g == q <==> q*g - residue - 215 <= i < (q+1)*g - residue - 215,
        (i + 256)/256 == 1+digit <==> 256*digit <= i < 256*(digit+1),
        ((residue+215+i)/g==q && (i+256)/256==1+digit) <==>
            larger(q*g - residue - 215, 256*digit) <= i <
                smaller((q+1)*g - residue - 215, 256*(digit+1)),
        223+i+33 == 256+i, 223+i+8-16 == 215+i,
{
    if g==1 {} else if g==64 {} else {}
}

// A positive cell has an integer witness. Publishing this witness's full
// header earns one complete-header match and retains the entire cell's
// third-byte score, so the two optima can be attained simultaneously.
pub proof fn winning_ticket(n:nat, lo:int, hi:int)
    requires overlap(n,lo,hi)>0,
    ensures 0 <= smaller(n as int,hi)-1 < n,
            lo <= smaller(n as int,hi)-1 < hi,
{}

pub proof fn complete_word(i:int,j:int)
    ensures (i+256 == j+256) <==> i==j,
{}

}
