// Appended to the checked frame and the public header selection routines.
pub mod committed_header {
use super::*;
use header_deadline::{self as deadline, Bin, Observation, Domain, Attempt, due};
use header_law::{Law, expectation, weight};

verus! {

pub struct Committed {
    writer: FrameWrite,
    prefix: Ghost<Seq<u8>>,
    cap: u32,
    table: Ghost<Seq<Bin>>,
}

impl Committed {
    pub closed spec fn domain(&self) -> Domain { Domain {prefix:self.prefix@, cap:self.cap} }
    pub closed spec fn bytes(&self) -> Seq<u8> { due(self.writer,4) }
    pub closed spec fn bins(&self) -> Seq<Bin> { self.table@ }

    pub fn pending(&self) -> (offer:&[u8])
        requires self.ready(),
        ensures offer@==self.bytes(),
    {
        self.writer.pending()
    }

    pub closed spec fn ready(&self) -> bool {
        &&& self.cap <= RESPONSE_BODY && self.prefix@.len() < 4
        &&& self.writer.valid() && self.writer.phase() == Phase::Response
        &&& self.writer.state() == WriteStatus::Pending
        &&& self.writer.cursor() == self.prefix@.len() && self.writer.prefix() == self.prefix@
        &&& self.domain().permits(Some(self.bytes())) && deadline::selected(self.bins(),Some(self.bytes()))
    }
}

pub open spec fn feasible(d:Domain) -> bool {
    exists|s:Seq<u8>| #[trigger] d.permits(Some(s))
}

// The only executable inputs are public. No source writer or transfer result is in scope.
pub fn commit(cap:u32, prefix:&[u8], profile:&[Observation]) -> (out:Option<Committed>)
    requires cap<=RESPONSE_BODY, prefix.len()<4, deadline::total(profile@)<=u64::MAX,
    ensures out.is_some() == feasible(Domain {prefix:prefix@,cap}),
        out matches Some(c) ==> c.ready() && c.domain()==(Domain {prefix:prefix@,cap})
            && deadline::from_profile(c.bins(),c.domain(),profile@),
{
    let dom = Ghost(Domain {prefix:prefix@,cap});
    let bins = deadline::prepare(cap,prefix,profile).unwrap();
    let Some(winner) = deadline::publish(&bins) else {
        proof {
            if feasible(dom@) {
                let s=choose|s:Seq<u8>| #[trigger] dom@.permits(Some(s));
                assert(deadline::listed(bins@,s));
            }
        }
        return None;
    };
    proof {
        let i=choose|i:int| 0<=i<bins.len() && #[trigger] bins@[i].bytes@==winner@
            && forall|k:int| 0<=k<bins.len() ==> #[trigger] bins@[k].weight<=bins@[i].weight;
        assert(dom@.permits(Some(bins@[i].bytes@)));
    }
    let ghost body=choose|v:u32| v<=cap && prefix@==#[trigger] response_word(v).take(prefix.len() as int)
        && winner@==response_word(v).skip(prefix.len() as int);
    let mut word=Vec::new();
    word.extend_from_slice(prefix);
    word.extend_from_slice(winner);
    assert(word@ =~= response_word(body));
    let n=offer::read_word(&word,0);
    proof {
        let v=(26+body) as u32;
        assert(((v>>24) as u8) as u32 * 16777216 + ((v>>16) as u8) as u32 * 65536
            + ((v>>8) as u8) as u32 * 256 + (v as u8) as u32 == v) by(bit_vector);
        assert(n==v);
    }
    let mut w=FrameWrite::new(Phase::Response,vec![0u8;n as usize]).unwrap();
    assert(w.wire().take(4) =~= word@);
    if !prefix.is_empty() {
        let _already_accepted = w.advance(Transfer::Progress(prefix.len()));
    }
    assert(w.prefix() =~= prefix@);
    assert(due(w,4) =~= winner@);
    Some(Committed {writer:w, prefix:Ghost(prefix@), cap, table:Ghost(bins@)})
}

type Pieces = Seq<(Seq<u8>,Seq<u8>)>;

pub open spec fn joined(log:Pieces, source:bool) -> Seq<u8>
    decreases log.len(),
{
    if log.len()==0 { Seq::empty() } else {
        joined(log.drop_last(),source) + if source {log.last().0} else {log.last().1}
    }
}

pub open spec fn any_difference(log:Pieces) -> bool
    decreases log.len(),
{
    log.len()>0 && (any_difference(log.drop_last()) || log.last().0 != log.last().1)
}

proof fn append_pair(a:Seq<u8>, b:Seq<u8>, x:Seq<u8>, y:Seq<u8>)
    requires a.len()==b.len(),
    ensures (a+x==b+y) == (a==b && x==y),
{
    if a+x==b+y {
        assert((a+x).take(a.len() as int) =~= a);
        assert((b+y).take(a.len() as int) =~= b);
        assert((a+x).skip(a.len() as int) =~= x);
        assert((b+y).skip(a.len() as int) =~= y);
    }
}

fn equal_chunks(a:&[u8], b:&[u8]) -> (same:bool)
    requires a.len()==b.len(),
    ensures same == (a@==b@),
{
    let mut i=0;
    while i<a.len()
        invariant i<=a.len()==b.len(), forall|k:int| 0<=k<i ==> a@[k]==#[trigger] b@[k],
        decreases a.len()-i,
    {
        if a[i]!=b[i] {return false;}
        i+=1;
    }
    assert(a@ =~= b@);
    true
}

pub struct Run {
    source: FrameWrite,
    writer: FrameWrite,
    initial: Ghost<FrameWrite>,
    fixed: Ghost<Committed>,
    pieces: Ghost<Pieces>,
    different: bool,
}

pub struct Step { pub count:usize, pub different:bool }

impl Run {
    pub closed spec fn source_view(&self) -> FrameWrite { self.source }
    pub closed spec fn offer_view(&self) -> FrameWrite { self.writer }
    pub closed spec fn commitment(&self) -> Committed { self.fixed@ }
    pub closed spec fn log(&self) -> Pieces { self.pieces@ }
    pub closed spec fn count(&self) -> nat { (self.source.cursor()-self.initial@.cursor()) as nat }
    pub closed spec fn different(&self) -> bool { self.different }
    pub closed spec fn attempt(&self) -> Attempt { Attempt { writer:self.initial@, accepted:self.count() as usize } }
    pub closed spec fn live(&self) -> bool { self.source.cursor()<4 && self.source.state()==WriteStatus::Pending }
    pub closed spec fn valid(&self) -> bool {
        let c=self.fixed@;
        let s=self.initial@;
        let start=c.domain().prefix.len();
        let end=self.source.cursor() as int;
        &&& c.ready() && s.valid() && s.phase()==Phase::Response && s.state()==WriteStatus::Pending
        &&& s.cursor()==start && s.prefix()==c.domain().prefix && s.wire().skip(4).len()<=26+c.domain().cap
        &&& self.source.valid() && self.writer.valid() && self.source.phase()==Phase::Response
        &&& self.writer.phase()==Phase::Response && self.source.state()==self.writer.state()
        &&& self.source.cursor()==self.writer.cursor() && start<=end<=4
        &&& self.source.wire()==s.wire() && self.writer.wire()==c.writer.wire()
        &&& joined(self.log(),true)==due(s,end) && joined(self.log(),false)==due(c.writer,end)
        &&& self.different==any_difference(self.log())
        &&& self.different==(joined(self.log(),true)!=joined(self.log(),false))
    }

    pub fn start(fixed:Committed, source:FrameWrite) -> (r:Self)
        requires fixed.ready(), source.valid(), source.phase()==Phase::Response, source.state()==WriteStatus::Pending,
            source.cursor()==fixed.domain().prefix.len(), source.prefix()==fixed.domain().prefix,
            source.wire().skip(4).len()<=26+fixed.domain().cap,
        ensures r.valid(), r.live(), r.commitment()==fixed, r.attempt().writer==source,
            r.count()==0, r.log().len()==0,
    {
        let initial=Ghost(source);
        let plan=Ghost(fixed);
        assert(due(source,source.cursor() as int) =~= Seq::<u8>::empty());
        assert(due(fixed.writer,fixed.writer.cursor() as int) =~= Seq::<u8>::empty());
        Self { source, writer:fixed.writer, initial, fixed:plan, pieces:Ghost(Seq::empty()), different:false }
    }

    // Bytes to offer before the next result. The paired source is deliberately absent here.
    pub fn pending(&self) -> (out:&[u8])
        requires self.valid(),
        ensures out@==if self.live(){self.commitment().bytes().skip(self.count() as int)}else{Seq::empty()},
    {
        if self.writer.sent>=4 {return &[];}
        let offered=self.writer.pending();
        proof { if self.live() {
            assert(offered@ =~= self.commitment().bytes().skip(self.count() as int));
        }}
        offered
    }

    pub fn disagreed(&self) -> (d:bool) ensures d==self.different(), { self.different }

    // Consume exactly one public result. After stopping or four bytes there is no next header write.
    pub fn advance(&mut self, result:Transfer<usize>) -> (step:Option<Step>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).commitment()==old(self).commitment(),
            final(self).attempt().writer==old(self).attempt().writer, step.is_some()==old(self).live(),
            step.is_none() ==> *final(self)==*old(self),
            step matches Some(s) ==> {
                let source=old(self).source_view().wire().subrange(old(self).source_view().cursor() as int,final(self).source_view().cursor() as int);
                let offered=old(self).offer_view().wire().subrange(old(self).offer_view().cursor() as int,final(self).offer_view().cursor() as int);
                &&& final(self).log()==old(self).log().push((source,offered))
                &&& s.count==source.len()==offered.len() && s.different==(source!=offered)
                &&& final(self).count()==old(self).count()+s.count
                &&& match result {
                    Transfer::Interrupted => s.count==0 && final(self).live(),
                    Transfer::Stopped => s.count==0 && !final(self).live(),
                    Transfer::Progress(n) => if 0<n<=4-old(self).source_view().cursor() {
                        s.count==n && final(self).live()==(final(self).source_view().cursor()<4)
                    } else { s.count==0 && !final(self).live() }
                }
            },
    {
        if self.writer.sent>=4 || !matches!(self.writer.status(),WriteStatus::Pending) {return None;}
        let copy=match result {
            Transfer::Interrupted=>Transfer::Interrupted,
            Transfer::Stopped=>Transfer::Stopped,
            Transfer::Progress(n)=>Transfer::Progress(n),
        };
        let ghost at=self.source.cursor() as int;
        let actual=self.source.advance(result);
        let offered=self.writer.advance(copy);
        let different=!equal_chunks(actual,offered);
        let count=actual.len();
        let ghost x=actual@;
        let ghost y=offered@;
        self.different=self.different || different;
        proof {
            let log=self.pieces@;
            let extended=log.push((x,y));
            assert(extended.drop_last() =~= log);
            assert(joined(extended,true)==joined(log,true)+x);
            assert(joined(extended,false)==joined(log,false)+y);
            assert(any_difference(extended)==(any_difference(log)||x!=y));
            append_pair(joined(log,true),joined(log,false),x,y);
            let end=self.source.cursor() as int;
            assert(due(self.initial@,at)+x =~= due(self.initial@,end));
            assert(due(self.fixed@.writer,at)+y =~= due(self.fixed@.writer,end));
            self.pieces=Ghost(extended);
        }
        Some(Step {count, different})
    }

    pub proof fn cumulative(&self)
        requires self.valid(),
        ensures joined(self.log(),true)==due(self.attempt().writer,(self.attempt().writer.cursor()+self.count()) as int),
            joined(self.log(),false)==self.commitment().bytes().take(self.count() as int),
            self.different()==any_difference(self.log()),
            self.different()==(joined(self.log(),true)!=joined(self.log(),false)),
            self.count()==0 ==> !self.different(),
            self.count()>0 ==> self.commitment().domain().contains(self.attempt())
                && self.different()==!deadline::matches(self.attempt(),Some(self.commitment().bytes())),
    {
        let c=self.commitment();
        let end=self.source.cursor() as int;
        assert(c.bytes().take(self.count() as int) =~= due(c.writer,end));
        if self.count()==0 {
            assert(joined(self.log(),true) =~= Seq::<u8>::empty());
            assert(joined(self.log(),false) =~= Seq::<u8>::empty());
        }
    }
}

// A finite law may include observation boundaries, stopped writers and zero accepted bytes.
pub open spec fn positive(runs:Law<Run>) -> Law<Attempt>
    decreases runs.len(),
{
    if runs.len()==0 {Seq::empty()} else {
        let rest=positive(runs.drop_last());
        let (r,w)=runs.last();
        if r.count()==0 {rest} else {rest.push((r.attempt(),w))}
    }
}

pub open spec fn incurred(r:Run) -> nat { if r.different() {1} else {0} }
pub open spec fn same_choice(r:Run, c:Committed) -> bool {
    r.valid() && r.commitment().domain()==c.domain() && r.commitment().bytes()==c.bytes()
}

proof fn miss_push(tail:Law<Attempt>,a:Attempt,w:nat,s:Seq<u8>)
    ensures deadline::miss(tail.push((a,w)),Some(s)) == deadline::miss(tail,Some(s))
        + w*(if deadline::matches(a,Some(s)) {0nat} else {1nat}),
{
    assert(tail.push((a,w)).drop_last() =~= tail);
    assert(tail.push((a,w)).last()==(a,w));
}

proof fn executed_mass(runs:Law<Run>, c:Committed)
    requires forall|i:int| 0<=i<runs.len() ==> same_choice(#[trigger] runs[i].0,c),
    ensures expectation(runs,|r:Run| incurred(r)) == deadline::miss(positive(runs),Some(c.bytes())),
    decreases runs.len(),
{
    let cost=|r:Run| incurred(r);
    if runs.len()>0 {
        let earlier=runs.drop_last();
        let (r,w)=runs.last();
        let tail=positive(earlier);
        executed_mass(earlier,c);
        assert(expectation(earlier,cost)==deadline::miss(tail,Some(c.bytes())));
        assert(same_choice(runs[runs.len() as int-1].0,c));
        r.cumulative();
        assert(expectation(runs,cost)==expectation(earlier,cost)+w*cost(r));
        if r.count()>0 {
            assert(positive(runs)==tail.push((r.attempt(),w)));
            miss_push(tail,r.attempt(),w,c.bytes());
            assert(incurred(r)==if deadline::matches(r.attempt(),Some(c.bytes())) {0nat} else {1nat});
            assert(expectation(runs,cost)==deadline::miss(positive(runs),Some(c.bytes())));
        } else {
            assert(positive(runs)==tail);
            assert(cost(r)==0);
            assert(w*cost(r)==0) by(nonlinear_arith) requires cost(r)==0;
            assert(expectation(runs,cost)==deadline::miss(positive(runs),Some(c.bytes())));
        }
    } else {
        assert(positive(runs).len()==0);
        assert(deadline::miss(positive(runs),Some(c.bytes()))==0);
    }
}

// Correlated source lengths and cumulative cuts are permitted. Profile and conditional
// action coins are available at commit time; future realized write outcomes are not.
pub proof fn committed_optimum<X>(runs:Law<Run>, c:Committed, profile:Seq<Observation>,
    coins:Law<X>, policy:spec_fn(X)->Option<Seq<u8>>)
    requires c.ready(), deadline::from_profile(c.bins(),c.domain(),profile),
        forall|i:int| 0<=i<runs.len() ==> same_choice(#[trigger] runs[i].0,c),
        deadline::aligned(profile,positive(runs),c.domain()),
        forall|x:X| c.domain().permits(#[trigger] policy(x)),
    ensures expectation(runs,|r:Run| incurred(r))==deadline::miss(positive(runs),Some(c.bytes())),
        weight(coins)*expectation(runs,|r:Run| incurred(r))
            <= expectation(coins,|x:X| deadline::miss(positive(runs),policy(x))),
        weight(coins)*expectation(runs,|r:Run| incurred(r))
            == expectation(coins,|_:X| deadline::miss(positive(runs),Some(c.bytes()))),
{
    executed_mass(runs,c);
    deadline::prepared_optimum(profile,positive(runs),c.domain(),c.bins(),Some(c.bytes()),coins,policy);
}

}
}
