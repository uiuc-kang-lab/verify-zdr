//! A fixed public table chooses among the cap-eligible one-token body lengths.
use crate::{full_record, singleton::Support};
use committed_application as committed;
use confined_boundary::client;
#[cfg(verus_keep_ghost)]
use confined_boundary::effects;
use handoff_calibration::response_deadline_record::{committed_round, DecisionRecord};
use issued_outputs::RawPort;
use owned_application::causal_sizing::Decision;
use run_custody::ApplicationRoute;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::prelude::*;

verus! {

pub const WORDS: usize = 65536;

pub open spec fn eligible(support: &Support, cap: u32, tickets: Seq<usize>) -> bool {
    &&& cap<=61440 && 0<tickets.len()<=WORDS
    &&& forall|i:int| 0<=i<tickets.len() ==> #[trigger] tickets[i]<support.eligible(cap)
}

pub open spec fn occurrences(tickets: Seq<usize>, rank: usize, n: nat) -> nat
    recommends n<=tickets.len(),
    decreases n,
{
    if n==0 { 0 } else {
        occurrences(tickets,rank,(n-1) as nat) + if tickets[n-1]==rank { 1nat } else { 0nat }
    }
}

/// Count the words whose actual table lookup selects this rank.
pub open spec fn draws(tickets: Seq<usize>, rank: usize, end: nat) -> nat
    recommends 0<tickets.len()<=WORDS, end<=WORDS,
    decreases end,
{
    if end==0 { 0 } else {
        let w=(end-1) as nat;
        draws(tickets,rank,w) + if tickets[(w%tickets.len()) as int]==rank { 1nat } else { 0nat }
    }
}

pub proof fn cycles(tickets: Seq<usize>, rank: usize, end: nat)
    requires 0<tickets.len()<=WORDS, end<=WORDS,
    ensures draws(tickets,rank,end)==
        (end/tickets.len())*occurrences(tickets,rank,tickets.len()) +
        occurrences(tickets,rank,end%tickets.len()),
    decreases end,
{
    let n=tickets.len();
    if end==0 {
        lemma_fundamental_div_mod_converse(0,n as int,0,0);
        assert(draws(tickets,rank,0)==0 && occurrences(tickets,rank,0)==0);
        assert(0nat*occurrences(tickets,rank,n)==0) by(nonlinear_arith);
    } else {
        let i=(end-1) as nat;
        cycles(tickets,rank,i);
        let q=i/n;
        let r=i%n;
        let m=occurrences(tickets,rank,n);
        let t=if tickets[r as int]==rank {1nat} else {0nat};
        assert(draws(tickets,rank,i)==q*m+occurrences(tickets,rank,r));
        assert(draws(tickets,rank,end)==draws(tickets,rank,i)+t);
        lemma_fundamental_div_mod(i as int,n as int);
        assert(i==q*n+r) by(nonlinear_arith) requires i==n*q+r;
        assert(occurrences(tickets,rank,r+1)==occurrences(tickets,rank,r)
            + if tickets[r as int]==rank {1nat} else {0nat});
        if r+1==n {
            assert(end==(q+1)*n) by(nonlinear_arith) requires i==q*n+r,r+1==n,end==i+1;
            lemma_fundamental_div_mod_converse(end as int,n as int,q as int+1,0);
            assert(end/n==q+1 && end%n==0);
            assert(occurrences(tickets,rank,r)+t==m);
            assert((q+1)*m==q*m+m) by(nonlinear_arith);
            assert(draws(tickets,rank,end)==(q+1)*m);
            assert(occurrences(tickets,rank,end%n)==0);
        } else {
            lemma_fundamental_div_mod_converse(end as int,n as int,q as int,r as int+1);
            assert(end/n==q && end%n==r+1);
            assert(draws(tickets,rank,end)==q*m+occurrences(tickets,rank,r+1));
        }
    }
}

pub struct Policy<'a> {
    support: &'a Support,
    cap: u32,
    tickets: Vec<usize>,
}

impl<'a> Policy<'a> {
    pub closed spec fn support(&self) -> &'a Support { self.support }
    pub closed spec fn cap(&self) -> u32 { self.cap }
    pub closed spec fn tickets(&self) -> Seq<usize> { self.tickets@ }

    pub open spec fn chosen(&self, word: u16) -> usize
        recommends self.tickets().len()>0,
    { self.tickets()[(word as nat % self.tickets().len()) as int] }

    #[verifier::type_invariant]
    spec fn valid(&self) -> bool {
        self.support().valid() && eligible(self.support(),self.cap(),self.tickets())
    }

    /// Entries may repeat and some eligible ranks may be absent. Ticket order
    /// matters because the first remainder positions receive one extra word.
    pub fn install(support: &'a Support, cap: u32, tickets: Vec<usize>) -> (out: Option<Self>)
        requires support.valid(),
        ensures out.is_some()==eligible(support,cap,tickets@),
            out matches Some(p) ==> p.support()==support && p.cap()==cap && p.tickets()==tickets@,
    {
        if cap>61440 || tickets.is_empty() || tickets.len()>WORDS { return None; }
        let n=support.count(cap);
        let mut i=0;
        while i<tickets.len()
            invariant i<=tickets.len(), n==support.eligible(cap),
                forall|j:int| 0<=j<i ==> #[trigger] tickets@[j]<n,
            decreases tickets.len()-i,
        {
            if tickets[i]>=n { return None; }
            i+=1;
        }
        Some(Self { support, cap, tickets })
    }

    pub fn rank(&self, word: u16) -> (rank: usize)
        ensures self.support().valid(), eligible(self.support(),self.cap(),self.tickets()),
            rank==self.chosen(word), rank<self.support().eligible(self.cap()),
    {
        proof { use_type_invariant(self); }
        self.tickets[word as usize % self.tickets.len()]
    }

    pub fn decide(&self, socket: usize, word: u16) -> (d: Decision)
        ensures self.support().valid(),eligible(self.support(),self.cap(),self.tickets()),
            d.socket()==socket,
            d.body()==Some(self.support().lengths()[self.chosen(word) as int]), d.body().unwrap()<=self.cap(),
    {
        let rank=self.rank(word);
        full_record::select(self.support,self.cap,rank,socket)
    }

    fn multiplicity(&self, rank: usize, n: usize) -> (count: usize)
        requires n<=self.tickets().len(),
        ensures count==occurrences(self.tickets(),rank,n as nat),count<=n,
    {
        let mut count=0;
        let mut i=0;
        while i<n
            invariant i<=n, count<=i, n<=self.tickets().len(),
                count==occurrences(self.tickets(),rank,i as nat),
            decreases n-i,
        {
            if self.tickets[i]==rank { count+=1; }
            i+=1;
        }
        count
    }

    /// Exact numerator for a uniform public u16 draw. Omitted ranks receive zero.
    pub fn words(&self, rank: usize) -> (out: u32)
        ensures out==draws(self.tickets(),rank,WORDS as nat),out<=WORDS,
            out==(WORDS as nat/self.tickets().len())*occurrences(self.tickets(),rank,self.tickets().len())
                +occurrences(self.tickets(),rank,WORDS as nat%self.tickets().len()),
    {
        proof { use_type_invariant(self); }
        let n=self.tickets.len();
        let q=WORDS/n;
        let r=WORDS%n;
        let all=self.multiplicity(rank,n);
        let extra=self.multiplicity(rank,r);
        proof {
            cycles(self.tickets(),rank,WORDS as nat);
            lemma_fundamental_div_mod(WORDS as int,n as int);
            assert(q*all+extra<=WORDS) by(nonlinear_arith)
                requires all<=n,extra<=r,WORDS==n*q+r,q>=0;
        }
        (q*all+extra) as u32
    }
}

/// The choice uses only the installed public table, word, and socket. The
/// journal records the real returned header and the independently addressed private poll.
pub fn committed_sample<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>, journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,policy:&Policy,word:u16,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<DecisionRecord<K>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==policy.cap(),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let rec=out.3@;let c=rec.cut();
        let size=policy.support().lengths()[policy.chosen(word) as int];
        &&& policy.support().valid() && eligible(policy.support(),policy.cap(),policy.tickets())
        &&& rec.valid::<C>() && rec.decision().socket()==socket && rec.decision().body()==Some(size)
        &&& rec.result()==out.0 && rec.before()==old(journal).rows()
        &&& rec.order()==old(app).seats()[socket as int].account()->Active_0.order()
        &&& c.registered(committed::response_cut_observer::registration(old(app).seats(),poll))
        &&& final(journal).rows()==old(journal).rows().push(c)
        &&& c.socket==socket && c.count==Some(4usize) && c.poll==poll
        &&& out.0.is_some()==enabled && c.initial_header()==(out.0==Some(committed::Outcome::Published))
        &&& c.initial_header() ==> c.work.unwrap().order().prediction().response_body==size
        &&& !enabled ==> c.work.unwrap().prepared()==old(app).seats()[socket as int].account()->Active_0.prepared()
        &&& c.reply.is_some()==out.2 && c.bytes==out.1@
        &&& out.1@==(if c.initial_header() {full_record::header(size)} else {Seq::empty()})
    }),
{
    let d=policy.decide(socket,word);
    let out=committed_round(app,journal,enabled,&d,4,poll);
    proof {
        let c=out.3@.cut();
        if c.initial_header() {
            let n=policy.support().lengths()[policy.chosen(word) as int];
            let w=c.work.unwrap();let r=w.response().unwrap();
            c.header_bytes::<C>();assert(r.valid(w.order(),w.grant().unwrap()));
            assert(w.order().response_packet().len()==10+n && r.ciphertext().len()==26+n);
            assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
            assert((full_record::header(n)+r.ciphertext()).take(4) =~= full_record::header(n));
        } else { assert(c.bytes =~= Seq::<u8>::empty()); }
    }
    out
}

}
