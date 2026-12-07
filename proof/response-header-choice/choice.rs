//! One addressed response-prefix test, evaluated on separate finite marginals.
use vstd::prelude::*;
#[path = "../../tee/boundary/src/finite_oracle.rs"]
mod finite;
#[path = "../../tee/boundary/src/offer.rs"]
mod offer;
use finite::{Law, expectation, weight};

verus! {

/// Fixed before the private fair draw. A identifies a public stream and its generation.
pub ghost struct Menu<A> {
    pub address: A, pub cut: nat, pub cap: u32, pub low: u32, pub high: u32,
}

pub open spec fn prefix(body: u32, cut: nat) -> Seq<u8> {
    offer::word_bytes((body + 26) as u32).take(cut as int)
}

pub proof fn distinguish_full_headers(a: u32, b: u32)
    requires a <= offer::MAX_APPLICATION, b <= offer::MAX_APPLICATION, a != b,
    ensures prefix(a,4) != prefix(b,4),
{
    let x = (a + 26) as u32; let y = (b + 26) as u32;
    assert(x != y);
    assert(((x >> 24) as u8 != (y >> 24) as u8) || ((x >> 16) as u8 != (y >> 16) as u8)
        || ((x >> 8) as u8 != (y >> 8) as u8) || (x as u8 != y as u8)) by(bit_vector)
        requires x != y;
    let l = offer::word_bytes(x); let r = offer::word_bytes(y);
    assert(prefix(a,4) =~= l && prefix(b,4) =~= r);
    if l == r {
        assert(l[0]==r[0] && l[1]==r[1] && l[2]==r[2] && l[3]==r[3]);
        assert(false);
    }
}

/// Two successful response header reads agree through this many bytes.
pub open spec fn common_width(a: u32, b: u32) -> nat {
    if a == b { 4 } else if (a + 26) / 256 == (b + 26) / 256 { 3 } else { 2 }
}

proof fn wire_octets(body: u32)
    requires body <= offer::MAX_APPLICATION,
    ensures offer::word_bytes((body + 26) as u32)
        == seq![0u8, 0u8, ((body + 26) / 256) as u8, ((body + 26) % 256) as u8],
{
    let word = (body + 26) as u32;
    assert((word >> 24) as u8 == 0 && (word >> 16) as u8 == 0
        && word >> 8 == word / 256u32 && (word % 256u32) as u8 == word as u8)
        by(bit_vector) requires word <= 61466u32;
}

pub proof fn exact_cut(a: u32, b: u32, cut: nat)
    requires a <= offer::MAX_APPLICATION, b <= offer::MAX_APPLICATION, cut <= 4,
    ensures (prefix(a, cut) == prefix(b, cut)) == (cut <= common_width(a,b)),
{
    wire_octets(a);
    wire_octets(b);
    if cut <= common_width(a,b) {
        assert(prefix(a,cut) =~= prefix(b,cut));
    } else if cut == 4 {
        distinguish_full_headers(a,b);
    } else {
        assert(cut == 3);
        assert((a+26)/256 <= 240 && (b+26)/256 <= 240);
        assert(prefix(a,cut)[2] != prefix(b,cut)[2]);
    }
}

/// An early body-size choice can use the public lower bound. The private
/// actual size enters only this proof. A wider read separates the endpoints.
pub proof fn interval_guarantee(lo: u32, actual: u32, hi: u32, cut: nat)
    requires lo <= actual <= hi <= offer::MAX_APPLICATION, cut <= 4,
    ensures cut <= common_width(lo,hi) ==> prefix(lo,cut) == prefix(actual,cut),
        cut > common_width(lo,hi) ==> prefix(lo,cut) != prefix(hi,cut),
{
    exact_cut(lo,actual,cut);
    exact_cut(lo,hi,cut);
    assert((lo+26)/256 <= (actual+26)/256 <= (hi+26)/256);
}

impl<A> Menu<A> {
    pub open spec fn size(self, bit: bool) -> u32 { if bit { self.high } else { self.low } }
    pub open spec fn valid(self) -> bool {
        &&& 1 <= self.cut <= 4
        &&& self.low <= self.cap && self.high <= self.cap <= offer::MAX_APPLICATION
        &&& prefix(self.low, self.cut) != prefix(self.high, self.cut)
    }
}

/// Actual first addressed response sample at the nominated stop. None includes no such return.
pub ghost struct Header<A> { pub address: A, pub requested: nat, pub bytes: Seq<u8> }
/// A projection at one preselected registration and width. The caller maps
/// every run lacking that complete return to None, including earlier stops.
pub open spec fn delivered<A>(h: Option<Header<A>>) -> nat {
    if h.is_some() { 1 } else { 0 }
}

pub open spec fn initial_support<A>(d: Law<Option<Header<A>>>, address: A,
    lo: u32, hi: u32, cut: nat) -> bool {
    forall|j: int| 0 <= j < d.len() && d[j].1 > 0 && d[j].0.is_some() ==> ({
        let h = #[trigger] d[j].0.unwrap();
        &&& h.address == address && h.requested == cut
        &&& exists|body: u32| lo <= body <= hi && h.bytes == #[trigger] prefix(body,cut)
    })
}

/// Exact expectation for any observer of this one stopped sample, including
/// a test that accepts the absent outcome. No coupling of live histories.
pub proof fn stopped_prefix_score<A>(d: Law<Option<Header<A>>>, address: A,
    lo: u32, hi: u32, cut: nat, test: spec_fn(Option<Header<A>>) -> nat)
    requires lo <= hi <= offer::MAX_APPLICATION, 1 <= cut <= common_width(lo,hi),
        initial_support(d,address,lo,hi,cut),
    ensures ({
        let live = expectation(d,|r: Option<Header<A>>| delivered(r));
        let h = Header{address, requested: cut, bytes: prefix(lo,cut)};
        &&& live <= weight(d)
        &&& expectation(d,test) == live * test(Some(h)) + (weight(d)-live) * test(None)
    }),
    decreases d.len(),
{
    if d.len() > 0 {
        let t = d.drop_last();
        assert forall|j:int| 0 <= j < t.len() implies #[trigger] t[j] == d[j] by {}
        assert(initial_support(t,address,lo,hi,cut));
        stopped_prefix_score(t,address,lo,hi,cut,test);
        let (row,w) = d.last();
        let prev = expectation(t,|r: Option<Header<A>>| delivered(r));
        let base = Header{address, requested: cut, bytes: prefix(lo,cut)};
        let yes = test(Some(base));
        let no = test(None);
        if w > 0 {
            if let Some(h) = row {
                assert(d[d.len()-1].0.unwrap() == h);
                let body = choose|b: u32| lo <= b <= hi && h.bytes == #[trigger] prefix(b,cut);
                interval_guarantee(lo,body,hi,cut);
                assert(h == base);
            }
        }
        let inc = delivered(row);
        let live = expectation(d,|r: Option<Header<A>>| delivered(r));
        assert(live == prev + w*inc);
        assert(inc == 0 || inc == 1);
        assert(live <= weight(d)) by(nonlinear_arith) requires live==prev+w*inc,
            inc==0 || inc==1, prev<=weight(t), weight(d)==weight(t)+w;
        assert(w==0 || (inc==1 && test(row)==yes) || (inc==0 && test(row)==no));
        assert(w * test(row) == w*inc*yes + (w-w*inc)*no) by(nonlinear_arith) requires w==0 || (inc==1 && test(row)==yes) || (inc==0 && test(row)==no);
        assert(expectation(d,test) == (prev+w*inc)*yes + (weight(t)+w-prev-w*inc)*no)
            by(nonlinear_arith) requires
                expectation(d,test) == expectation(t,test) + w*test(row),
                expectation(t,test) == prev*yes + (weight(t)-prev)*no,
                w*test(row) == w*inc*yes + (w-w*inc)*no;
        assert(weight(d)-live == weight(t)+w-prev-w*inc);
        assert(expectation(d,test) == live*yes + (weight(d)-live)*no);
    } else {
        let base = Header{address, requested: cut, bytes: prefix(lo,cut)};
        let live = expectation(d,|r: Option<Header<A>>| delivered(r));
        assert(live==0 && weight(d)==0 && expectation(d,test)==0);
        assert(expectation(d,test) == live*test(Some(base)) + (weight(d)-live)*test(None))
            by(nonlinear_arith) requires live==0, weight(d)==0, expectation(d,test)==0;
    }
}

pub ghost struct Ticket<A> { pub menu: Menu<A>, pub bit: bool, pub returned: Option<Header<A>> }

pub open spec fn vote<A>(t: Ticket<A>) -> nat {
    if t.menu.valid() && (t.returned matches Some(h) && h.address == t.menu.address
        && h.requested == t.menu.cut && h.bytes == prefix(t.menu.size(t.bit), t.menu.cut))
    { 1 } else { 0 }
}

/// Project the actual returned row to the one addressed, complete sample.
pub open spec fn complete<A>(row: Option<Header<A>>, address: A, cut: nat) -> Option<Header<A>> {
    match row {
        Some(h) if h.address == address && h.requested == cut && h.bytes.len() == cut => Some(h),
        _ => None,
    }
}

pub proof fn project_vote<A>(t: Ticket<A>)
    ensures vote(t) == vote(Ticket { menu:t.menu, bit:t.bit,
        returned:complete(t.returned,t.menu.address,t.menu.cut) }),
{
    if t.menu.valid() {
        let n = t.menu.size(t.bit);
        assert(n <= offer::MAX_APPLICATION);
        assert(prefix(n,t.menu.cut).len() == t.menu.cut);
    }
}

/// V is the complete lawfully delivered input at an activation, including the public signal.
/// C is the strategy's coins. S includes its full prior state and auxiliary information.
pub ghost struct Path<S,V,C> {
    pub initial: S, pub earlier: Seq<(V,C)>, pub deadline: Option<(V,C)>,
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(C)]
pub ghost struct Policy<S,V,C,A> {
    pub advance: spec_fn(S,V,C) -> S,
    pub publish: spec_fn(S,V,C) -> Option<Header<A>>,
}

impl<S,V,C,A> Policy<S,V,C,A> {
    pub open spec fn state(self, initial: S, earlier: Seq<(V,C)>) -> S
        decreases earlier.len(),
    {
        if earlier.len() == 0 { initial } else {
            let (v,c) = earlier.last();
            (self.advance)(self.state(initial, earlier.drop_last()), v, c)
        }
    }
    pub open spec fn sample(self, p: Path<S,V,C>) -> Option<Header<A>> {
        match p.deadline {
            None => None,
            Some((v,c)) => (self.publish)(self.state(p.initial,p.earlier), v, c),
        }
    }
}

/// The two alternatives in one ideal fork each get its full ex-ante weight. No policy
/// operation is supplied the other alternative, the private bit, or the test's target word.
pub ghost struct Fork<S,V,C,A> {
    pub menu: Menu<A>,
    pub left: Path<S,V,C>, pub right: Path<S,V,C>,
    pub left_return: Option<Header<A>>, pub right_return: Option<Header<A>>,
}
impl<S,V,C,A> Fork<S,V,C,A> {
    pub open spec fn row(self, bit: bool) -> Ticket<A> {
        Ticket { menu: self.menu, bit, returned: if bit { self.right_return } else { self.left_return } }
    }
    pub open spec fn covered(self, p: Policy<S,V,C,A>) -> bool {
        &&& self.left_return == p.sample(self.left) && self.right_return == p.sample(self.right)
        &&& (self.left.deadline.is_none() || self.right.deadline.is_none() ||
             (self.left.initial == self.right.initial && self.left.earlier == self.right.earlier
              && self.left.deadline == self.right.deadline))
    }
    pub open spec fn exceptional(self, p: Policy<S,V,C,A>) -> nat {
        if self.covered(p) {0} else {1}
    }
    pub proof fn exclusive(self, p: Policy<S,V,C,A>)
        ensures vote(self.row(false)) + vote(self.row(true)) <= 1 + self.exceptional(p),
    {
        if self.covered(p) && self.left.deadline.is_some() && self.right.deadline.is_some() {
            assert(self.left == self.right);
        }
    }
}

pub open spec fn ideal_rows<S,V,C,A>(f: Law<Fork<S,V,C,A>>) -> Law<Ticket<A>>
    decreases f.len(),
{
    if f.len() == 0 { Seq::empty() } else {
        let (fork,w) = f.last();
        ideal_rows(f.drop_last()).push((fork.row(false),w)).push((fork.row(true),w))
    }
}

pub open spec fn exceptions<S,V,C,A>(f: Law<Fork<S,V,C,A>>, p: Policy<S,V,C,A>) -> nat {
    expectation(f, |x: Fork<S,V,C,A>| x.exceptional(p))
}

proof fn add_pair<A>(tail: Law<A>, x: A, y: A, w: nat, test: spec_fn(A)->nat)
    ensures ({
        let all = tail.push((x,w)).push((y,w));
        &&& weight(all) == weight(tail)+2*w
        &&& expectation(all,test) == expectation(tail,test)+w*test(x)+w*test(y)
    }),
{
    let mid = tail.push((x,w)); let all = mid.push((y,w));
    assert(mid.drop_last() =~= tail && all.drop_last() =~= mid);
    assert(mid.last() == (x,w) && all.last() == (y,w));
    assert(weight(mid) == weight(tail)+w);
    assert(expectation(mid,test) == expectation(tail,test)+w*test(x));
}

pub proof fn ideal_ceiling<S,V,C,A>(f: Law<Fork<S,V,C,A>>, p: Policy<S,V,C,A>)
    ensures
        weight(ideal_rows(f)) == 2 * weight(f),
        exceptions(f,p) <= weight(f),
        expectation(ideal_rows(f), |t: Ticket<A>| vote(t)) <= weight(f) + exceptions(f,p),
    decreases f.len(),
{
    if f.len() > 0 {
        let tail = f.drop_last();
        let (x,w) = f.last();
        let base = ideal_rows(tail);
        let middle = base.push((x.row(false),w));
        let all = ideal_rows(f);
        ideal_ceiling(tail,p);
        x.exclusive(p);
        add_pair(base,x.row(false),x.row(true),w,|t: Ticket<A>| vote(t));
        assert(all.drop_last() =~= middle);
        assert(middle.drop_last() =~= base);
        let lo = vote(x.row(false)); let hi = vote(x.row(true)); let bad = x.exceptional(p);
        assert(w*lo+w*hi <= w+w*bad && w*bad<=w) by(nonlinear_arith)
            requires lo+hi<=1+bad, bad<=1;
        assert(expectation(all,|t: Ticket<A>| vote(t)) == expectation(base,|t: Ticket<A>| vote(t)) + w*lo+w*hi);
    }
}

/// A source qualification identifies the genuine completed body and its own returned frame.
/// The public observer never reads the private record or a model prediction.
pub ghost struct Source<A> {
    pub observed: Ticket<A>, pub completion: Option<(A,Seq<u8>)>,
}
impl<A> Source<A> {
    pub open spec fn qualified(self) -> bool {
        let t = self.observed;
        &&& t.menu.valid()
        &&& self.completion matches Some((a,body)) && {
            &&& a == t.menu.address && body.len() == t.menu.size(t.bit)
            &&& t.returned matches Some(h) && h.address == a && h.requested == t.menu.cut
                && h.bytes == prefix(body.len() as u32, t.menu.cut)
        }
    }
}
pub open spec fn floor<A>(r: Law<Source<A>>) -> nat {
    expectation(r, |s: Source<A>| if s.qualified() {1nat} else {0nat})
}
pub open spec fn real_yes<A>(r: Law<Source<A>>) -> nat {
    expectation(r, |s: Source<A>| vote(s.observed))
}

pub proof fn source_floor<A>(r: Law<Source<A>>)
    ensures floor(r) <= real_yes(r) <= weight(r),
    decreases r.len(),
{
    if r.len()>0 {
        source_floor(r.drop_last());
        let (s,w) = r.last();
        let q = if s.qualified() {1nat} else {0nat};
        let y = vote(s.observed);
        assert(q <= y <= 1);
        assert(w*q <= w*y <= w) by(nonlinear_arith) requires q<=y<=1;
    }
}

/// Equality of all normalized event masses permits a separate representation/denominator
/// for the actual ideal marginal, without postselecting on votes or on fork coverage.
pub open spec fn same_distribution<A>(a: Law<A>, b: Law<A>) -> bool {
    forall|test: spec_fn(A)->nat| #[trigger] expectation(a,test) * weight(b)
        == expectation(b,test) * weight(a)
}

pub open spec fn source_assignment<A>(r: Law<Source<A>>, test: spec_fn(Menu<A>,bool)->nat) -> nat {
    expectation(r, |s: Source<A>| test(s.observed.menu,s.observed.bit))
}
pub open spec fn ideal_assignment<A>(i: Law<Ticket<A>>, test: spec_fn(Menu<A>,bool)->nat) -> nat {
    expectation(i, |t: Ticket<A>| test(t.menu,t.bit))
}

/// Both observed worlds carry the same ex-ante distribution of the menu and private draw.
/// Aborted runs still carry their unrevealed draw with its original weight.
pub open spec fn same_assignment<A>(r: Law<Source<A>>, i: Law<Ticket<A>>) -> bool {
    forall|test: spec_fn(Menu<A>,bool)->nat|
        #[trigger] source_assignment(r,test) * weight(i) == ideal_assignment(i,test) * weight(r)
}

pub open spec fn choice_in<A>(group: spec_fn(Menu<A>)->bool, bit: bool) -> spec_fn(Menu<A>,bool)->nat {
    |m: Menu<A>, b: bool| if group(m) && b==bit {1nat} else {0nat}
}

proof fn fair_forks<S,V,C,A>(f: Law<Fork<S,V,C,A>>, group: spec_fn(Menu<A>)->bool)
    ensures weight(ideal_rows(f)) == 2*weight(f),
        ideal_assignment(ideal_rows(f),choice_in(group,true)) ==
            ideal_assignment(ideal_rows(f),choice_in(group,false)),
    decreases f.len(),
{
    if f.len()>0 {
        let (x,w)=f.last(); let t=f.drop_last(); let before=ideal_rows(t);
        fair_forks(t,group);
        let lo=choice_in(group,false); let hi=choice_in(group,true);
        add_pair(before,x.row(false),x.row(true),w,|z: Ticket<A>| hi(z.menu,z.bit));
        add_pair(before,x.row(false),x.row(true),w,|z: Ticket<A>| lo(z.menu,z.bit));
    }
}

/// Fairness holds within any group selected from the ex-ante menu in both actual laws.
pub proof fn common_private_draw<S,V,C,A>(r: Law<Source<A>>, i: Law<Ticket<A>>,
    f: Law<Fork<S,V,C,A>>, group: spec_fn(Menu<A>)->bool)
    requires weight(i)>0, weight(f)>0, same_distribution(i,ideal_rows(f)), same_assignment(r,i),
    ensures ({
        let lo=choice_in(group,false); let hi=choice_in(group,true);
        &&& source_assignment(r,lo)==source_assignment(r,hi)
        &&& ideal_assignment(i,lo)==ideal_assignment(i,hi)
    }),
{
    fair_forks(f,group);
    let aa=ideal_rows(f); let lo=choice_in(group,false); let hi=choice_in(group,true);
    let w=weight(aa); let wi=weight(i); let wr=weight(r);
    let il=ideal_assignment(i,lo); let ih=ideal_assignment(i,hi);
    let fl=ideal_assignment(aa,lo); let fh=ideal_assignment(aa,hi);
    let rl=source_assignment(r,lo); let rh=source_assignment(r,hi);
    let left=|z: Ticket<A>| lo(z.menu,z.bit); let right=|z: Ticket<A>| hi(z.menu,z.bit);
    assert(expectation(i,left)*w==expectation(aa,left)*wi);
    assert(expectation(i,right)*w==expectation(aa,right)*wi);
    assert(il==ih) by(nonlinear_arith) requires il*w==fl*wi, ih*w==fh*wi, fl==fh, w>0;
    assert(rl*wi==il*wr && rh*wi==ih*wr);
    assert(rl==rh) by(nonlinear_arith) requires rl*wi==il*wr,rh*wi==ih*wr,il==ih,wi>0;
}

/// R, I and W are respectively the real, actual ideal, and pre-draw fork weights.
/// The signed marginal gap is at least floor/R - (W+exceptions)/(2W).
pub proof fn stopped_gap<S,V,C,A>(r: Law<Source<A>>, i: Law<Ticket<A>>,
    f: Law<Fork<S,V,C,A>>, p: Policy<S,V,C,A>)
    requires weight(r)>0, weight(i)>0, weight(f)>0, same_distribution(i,ideal_rows(f)),
        same_assignment(r,i),
    ensures ({
        let rr=weight(r); let ii=weight(i); let w=weight(f);
        let iy=expectation(i,|t: Ticket<A>| vote(t)); let ry=real_yes(r); let bad=exceptions(f,p);
        &&& 2*w*iy <= ii*(w+bad)
        &&& 2*w*ry*ii + rr*ii*(w+bad) >= 2*w*iy*rr + 2*w*floor(r)*ii
    }),
{
    ideal_ceiling(f,p);
    source_floor(r);
    let aa=ideal_rows(f); let test=|t: Ticket<A>| vote(t);
    let w=weight(f); let bad=exceptions(f,p);
    let rr=weight(r); let ii=weight(i); let iy=expectation(i,test); let ay=expectation(aa,test);
    let ry=real_yes(r); let guaranteed=floor(r);
    assert(iy*weight(aa) == ay*ii);
    assert(2*w*iy <= ii*(w+bad)) by(nonlinear_arith)
        requires iy*(2*w)==ay*ii, ay<=w+bad;
    assert(2*w*ry*ii + rr*ii*(w+bad) >= 2*w*iy*rr + 2*w*guaranteed*ii) by(nonlinear_arith)
        requires 2*w*iy<=ii*(w+bad), guaranteed<=ry;
}
}
