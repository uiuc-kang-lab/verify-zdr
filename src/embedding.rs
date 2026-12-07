//! Verified full-table embedding selection and modeled observational security.
//! Observations include initialization, logical accesses and two loop guards,
//! not complete Rust/CPU instruction traces or hardware timing.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;

verus! {

pub enum Table<'a> {
    Native(&'a [f32]),
    LittleEndian(&'a [u8]),
    BFloat16(&'a [u8]),
}

impl<'a> Table<'a> {
    pub open spec fn count(&self) -> nat {
        match self {
            Self::Native(w) => w@.len(),
            Self::LittleEndian(w) => (w@.len() / 4) as nat,
            Self::BFloat16(w) => (w@.len() / 2) as nat,
        }
    }
    pub open spec fn word(&self, i: int) -> u32 {
        match self {
            Self::Native(w) => f32_to_bits(w@[i]),
            Self::LittleEndian(w) => (w@[4*i] as u32)
                | ((w@[4*i+1] as u32) << 8)
                | ((w@[4*i+2] as u32) << 16)
                | ((w@[4*i+3] as u32) << 24),
            Self::BFloat16(w) => ((w@[2*i] as u32) << 16)
                | ((w@[2*i+1] as u32) << 24),
        }
    }
    pub fn len(&self) -> (n: usize)
        ensures n == self.count(),
    {
        match self {
            Self::Native(w) => w.len(),
            Self::LittleEndian(w) => w.len() / 4,
            Self::BFloat16(w) => w.len() / 2,
        }
    }
    pub fn read(&self, i: usize) -> (bits: u32)
        requires i < self.count(),
        ensures bits == self.word(i as int),
    {
        match self {
            Self::Native(w) => w[i].to_bits(),
            Self::LittleEndian(w) => {
                proof {
                    lemma_fundamental_div_mod(w.len() as int, 4);
                    assert(i as int * 4 + 3 < w.len()) by(nonlinear_arith)
                        requires i < w.len() / 4, w.len() as int == 4 * (w.len() as int / 4) + w.len() as int % 4,
                            0 <= w.len() as int % 4;
                }
                let k = i * 4;
                (w[k] as u32) | ((w[k+1] as u32) << 8)
                    | ((w[k+2] as u32) << 16) | ((w[k+3] as u32) << 24)
            },
            Self::BFloat16(w) => {
                proof {
                    lemma_fundamental_div_mod(w.len() as int, 2);
                    assert(i as int * 2 + 1 < w.len()) by(nonlinear_arith)
                        requires i < w.len() / 2, w.len() as int == 2 * (w.len() as int / 2) + w.len() as int % 2,
                            0 <= w.len() as int % 2;
                }
                let k = i * 2;
                ((w[k] as u32) << 16) | ((w[k+1] as u32) << 24)
            },
        }
    }
}

/// Select bits, without a source-level branch on the secret predicate.
pub fn select(take: bool, previous: u32, next: u32) -> (bits: u32)
    ensures bits == if take { next } else { previous },
{
    let mask = u32::MAX * (take as u32);
    let mask = core::hint::black_box(mask);
    assert(mask == if take { u32::MAX } else { 0u32 });
    let bits = (previous & !mask) | (next & mask);
    assert(bits == if take { next } else { previous }) by(bit_vector)
        requires mask == if take { u32::MAX } else { 0u32 },
            bits == (previous & !mask) | (next & mask);
    bits
}

/// Instrumented access primitive: the event uses the same indices as the reads
/// and write. Its event mapping is the explicit observation-model boundary.
fn access(table: &Table<'_>, index: usize, col: usize, take: bool, output: &mut [f32])
    -> (event: Ghost<(int, int)>)
    requires index < table.count(), col < old(output).len(),
    ensures
        final(output).len() == old(output).len(),
        event@ == (index as int, col as int),
        f32_to_bits(final(output)@[col as int]) == if take {
            table.word(index as int)
        } else { f32_to_bits(old(output)@[col as int]) },
        forall|j: int| 0 <= j < final(output).len() && j != col ==>
            f32_to_bits(#[trigger] final(output)@[j]) == f32_to_bits(old(output)@[j]),
{
    let bits = table.read(index);
    let old_bits = output[col].to_bits();
    let selected = select(take, old_bits, bits);
    output[col] = f32::from_bits(selected);
    Ghost((index as int, col as int))
}

/// Explicit source-level observations; ghost data is erased from execution.
/// Primitive instructions, compiler transformations and hardware are not modeled.
pub struct Observations {
    pub initialization: Seq<int>,
    pub initialization_guards: Seq<bool>,
    pub accesses: Seq<(int, int)>,
    pub scan_guards: Seq<bool>,
}

pub open spec fn scan_trace(n: nat, width: nat) -> Seq<(int, int)> {
    Seq::new(n, |i: int| (i, i % width as int))
}

pub open spec fn loop_guards(n: nat) -> Seq<bool> {
    Seq::new(n + 1, |i: int| i < n)
}

pub open spec fn public_observations(n: nat, width: nat) -> Observations {
    Observations {
        initialization: Seq::new(width, |i: int| i),
        initialization_guards: loop_guards(width),
        accesses: scan_trace(n, width),
        scan_guards: loop_guards(n),
    }
}

pub proof fn same_public_shape_same_trace(a: Observations, b: Observations, n: nat, width: nat)
    requires a == public_observations(n, width), b == public_observations(n, width),
    ensures a == b,
{}

/// A randomized attacker is a deterministic function of the observations and
/// its random tape. Equal observations give equal decisions for every tape, so
/// any common distribution over tapes yields zero distinguishing advantage.
/// This theorem exposes neither output values nor timing outside this model.
pub proof fn attacker_cannot_distinguish(
    left: Observations, right: Observations, n: nat, width: nat,
    attacker: spec_fn(Observations, Seq<bool>) -> bool,
)
    requires
        left == public_observations(n, width),
        right == public_observations(n, width),
    ensures
        forall|coins: Seq<bool>| #[trigger] attacker(left, coins) == attacker(right, coins),
{
    same_public_shape_same_trace(left, right, n, width);
}

/// Sequential composition for a public schedule of embedding invocations.
/// The schedule itself must not depend on secret tokens or EOS.
pub proof fn request_traces_match(
    left: Seq<Observations>, right: Seq<Observations>, shapes: Seq<(nat, nat)>,
)
    requires
        left.len() == shapes.len(), right.len() == shapes.len(),
        forall|i: int| 0 <= i < shapes.len() ==>
            #[trigger] left[i] == public_observations(shapes[i].0, shapes[i].1),
        forall|i: int| 0 <= i < shapes.len() ==>
            #[trigger] right[i] == public_observations(shapes[i].0, shapes[i].1),
    ensures left == right,
{
    assert(left =~= right);
}

/// Negative control: a direct-lookup model exposes the first requested row.
/// Tokens 0 and 1 are perfectly distinguishable whenever both are valid.
pub open spec fn direct_accesses(token: nat, width: nat) -> Seq<(int, int)> {
    Seq::new(width, |i: int| (token as int * width + i, i))
}

pub proof fn direct_lookup_distinguishable(width: nat)
    requires width > 0,
    ensures
        direct_accesses(0, width)[0].0 == 0,
        direct_accesses(1, width)[0].0 != 0,
{}

pub fn scan(table: &Table<'_>, token: usize, output: &mut [f32]) -> (trace: Ghost<Observations>)
    requires
        old(output).len() > 0,
        table.count() % (old(output).len() as nat) == 0,
        token < table.count() / (old(output).len() as nat),
    ensures
        final(output).len() == old(output).len(),
        forall|j: int| 0 <= j < final(output).len() ==>
            f32_to_bits(#[trigger] final(output)@[j]) == table.word(token as int * final(output).len() + j),
        trace@ == public_observations(table.count(), old(output).len() as nat),
{
    let width = output.len();
    let n = table.len();
    let ghost target = token as int * width;
    proof { lemma_fundamental_div_mod(n as int, width as int); }
    assert(target + width <= n) by(nonlinear_arith)
        requires width > 0, n % width == 0, token < n / width,
            target == token as int * width,
            n as int == (n as int / width as int) * width + n as int % width as int;
    let mut z = 0usize;
    let mut initialize_more = z < width;
    let ghost mut initialized: Seq<int> = Seq::empty();
    let ghost mut init_guards = seq![initialize_more];
    while initialize_more
        invariant
            output.len() == width,
            width == old(output).len(),
            z <= width,
            initialize_more == (z < width),
            initialized == Seq::new(z as nat, |j: int| j),
            init_guards.len() == z + 1,
            forall|j: int| 0 <= j < init_guards.len() ==>
                #[trigger] init_guards[j] == (j < width),
            forall|j: int| 0 <= j < z ==> f32_to_bits(#[trigger] output@[j]) == 0u32,
        decreases width - z,
    {
        output[z] = 0.0f32;
        proof {
            initialized = initialized.push(z as int);
            assert(initialized =~= Seq::new((z + 1) as nat, |j: int| j));
        }
        z += 1;
        initialize_more = z < width;
        proof { init_guards = init_guards.push(initialize_more); }
    }
    assert(init_guards =~= loop_guards(width as nat));
    let mut i = 0usize;
    let mut scan_more = i < n;
    let ghost mut guards = seq![scan_more];
    let ghost mut events: Seq<(int, int)> = Seq::empty();
    while scan_more
        invariant
            width > 0,
            output.len() == width,
            width == old(output).len(),
            n == table.count(),
            n % width == 0,
            0 <= target, target + width <= n,
            target == token as int * width,
            i <= n,
            scan_more == (i < n),
            guards.len() == i + 1,
            forall|k: int| 0 <= k < guards.len() ==> #[trigger] guards[k] == (k < n),
            events.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] events[k] == (k, k % width as int),
            forall|j: int| 0 <= j < width ==>
                f32_to_bits(#[trigger] output@[j]) ==
                    if target + j < i { table.word(target + j) } else { 0u32 },
        decreases n - i,
    {
        let col = i % width;
        let row = i / width;
        let event = access(table, i, col, row == token, output);
        proof {
            assert(i as int == row as int * width + col) by(nonlinear_arith)
                requires row == i / width, col == i % width, width > 0;
            assert(row == token <==> i as int == target + col) by(nonlinear_arith)
                requires i as int == row as int * width + col,
                    target == token as int * width, width > 0;
            assert forall|j: int| 0 <= j < width implies
                f32_to_bits(#[trigger] output@[j]) ==
                    if target + j < i + 1 { table.word(target + j) } else { 0u32 } by {
                if j != col {
                    lemma_fundamental_div_mod_converse_mod(target + j, width as int, token as int, j);
                    assert((target + j) % (width as int) == j);
                    assert(target + j != i);
                }
            }
            events = events.push(event@);
        }
        i += 1;
        scan_more = i < n;
        proof { guards = guards.push(scan_more); }
    }
    assert(events =~= scan_trace(table.count(), width as nat));
    assert(guards =~= loop_guards(n as nat));
    Ghost(Observations {
        initialization: initialized,
        initialization_guards: init_guards,
        accesses: events,
        scan_guards: guards,
    })
}
}
