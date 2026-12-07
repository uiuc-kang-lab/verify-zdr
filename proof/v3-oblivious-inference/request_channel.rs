//! Lift one public packet challenge to an adaptive stream of V3 request reads.
use vstd::prelude::*;
use confined_boundary::{effects, finite_oracle::Law, receipt_channel_hybrid as channel, transcript::Lane};
#[path="request_cursor.rs"]
mod cursor;
use cursor::{Policy,Reads,read_run};

verus! {
pub open spec fn request_wire(raw:Option<Seq<u8>>)->Seq<u8> {
    match raw {None=>Seq::empty(),Some(cipher)=>effects::frame(cipher)}
}

// The channel exposes a lane's ciphertext and the public driver context.
// policy and vote are the same functions in both arms; neither takes an
// arm label or hidden scheduler tape.
pub open spec fn replay<A,E>(net:channel::Network<A>, lane:spec_fn(A)->Lane,
                              policy:spec_fn(A)->Policy<E>,fuel:spec_fn(A)->nat)->Reads<E> {
    let raw=channel::packets(net.1,lane(net.0)).request;
    read_run(request_wire(raw),0,Seq::empty(),policy(net.0),fuel(net.0)).0
}

pub open spec fn packet_test<A,E>(lane:spec_fn(A)->Lane,policy:spec_fn(A)->Policy<E>,
                                  fuel:spec_fn(A)->nat,vote:spec_fn(A,Reads<E>)->bool)
    ->spec_fn(channel::Network<A>)->bool {
    |net:channel::Network<A>| vote(net.0,replay(net,lane,policy,fuel))
}

// For a present request, the public header permits a dry run without
// querying ciphertext contents. Whether a read ever demands the fifth
// byte is a function of the public tape alone.
pub proof fn body_demand<E>(cipher:Seq<u8>,policy:Policy<E>,fuel:nat)
    requires cipher.len()==1081,
    ensures ({
        let dummy=Seq::new(1081,|_:int| 0u8);
        let h=Seq::empty();
        let planned=read_run(effects::frame(dummy),0,h,policy,fuel);
        let actual=read_run(effects::frame(cipher),0,h,policy,fuel);
        &&& (planned.1>4)==(actual.1>4)
        &&& planned.1<=4 ==> actual==planned
    }),
{
    let dummy=Seq::new(1081,|_:int| 0u8);
    assert(confined_boundary::offer::word_bytes(1081)==seq![0u8,0,4,57]) by {
        assert((1081u32>>24) as u8==0u8 && (1081u32>>16) as u8==0u8 &&
               (1081u32>>8) as u8==4u8 && 1081u32 as u8==57u8) by(bit_vector);
    }
    cursor::header_only_stop(dummy,cipher,policy,fuel);
    cursor::header_only_stop(cipher,dummy,policy,fuel);
}

// The row couples the actual stopped observation to a packet-game output
// within ONE arm. The joint distribution between arms can be arbitrary.
pub type Row<A,E>=(channel::Network<A>,Reads<E>);

pub open spec fn networks<A,E>(rows:Law<Row<A,E>>)->Law<channel::Network<A>> {
    rows.map(|_:int,row:(Row<A,E>,nat)| (row.0.0,row.1))
}

pub struct Votes {pub actual:nat,pub added:nat,pub lost:nat}
pub open spec fn counts<A,E>(rows:Law<Row<A,E>>,q:spec_fn(channel::Network<A>)->bool,
                             vote:spec_fn(A,Reads<E>)->bool)->Votes decreases rows.len() {
    if rows.len()==0 {Votes{actual:0,added:0,lost:0}} else {
        let c=counts(rows.drop_last(),q,vote);
        let ((net,h),w)=rows.last();
        let a=vote(net.0,h);
        let b=q(net);
        Votes{actual:c.actual+if a {w} else {0nat},
              added:c.added+if a && !b {w} else {0nat},
              lost:c.lost+if !a && b {w} else {0nat}}
    }
}

pub proof fn account<A,E>(rows:Law<Row<A,E>>,q:spec_fn(channel::Network<A>)->bool,
                          vote:spec_fn(A,Reads<E>)->bool)
    ensures ({
        let c=counts(rows,q,vote);
        &&& c.actual+c.lost==channel::wins(networks(rows),q)+c.added
        &&& confined_boundary::finite_oracle::weight(rows)==confined_boundary::finite_oracle::weight(networks(rows))
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        reveal_with_fuel(confined_boundary::finite_oracle::expectation,2);
        account(rows.drop_last(),q,vote);
        assert(networks(rows).drop_last() =~= networks(rows.drop_last()));
        assert(networks(rows).last()==(rows.last().0.0,rows.last().1));
        let w=rows.last().1;
        let b=q(rows.last().0.0);
        assert(w*(if b {1nat} else {0nat})==(if b {w} else {0nat})) by {if b {}}
    } else {
        assert(networks(rows).len()==0);
        reveal_with_fuel(confined_boundary::finite_oracle::expectation,1);
    }
}

// eps is an absolute pass-count advantage for this ONE packet observer
// on equal-mass packet laws. Positive and negative local corrections in
// the same arm cancel exactly. No per-read challenge or hybrid is used.
pub proof fn single_challenge<A,E>(l:Law<Row<A,E>>,r:Law<Row<A,E>>,
    lane:spec_fn(A)->Lane,policy:spec_fn(A)->Policy<E>,fuel:spec_fn(A)->nat,
    vote:spec_fn(A,Reads<E>)->bool,eps:nat)
    requires confined_boundary::finite_oracle::weight(networks(l))==
             confined_boundary::finite_oracle::weight(networks(r)),
        ({
            let q=packet_test(lane,policy,fuel,vote);
            channel::gap(channel::wins(networks(l),q),channel::wins(networks(r),q))<=eps
        }),
    ensures ({
        let q=packet_test(lane,policy,fuel,vote);
        let a=counts(l,q,vote);
        let b=counts(r,q,vote);
        let correction=(a.added as int-a.lost)-(b.added as int-b.lost);
        -eps+correction<=a.actual as int-b.actual<=eps+correction
    }),
{
    let q=packet_test(lane,policy,fuel,vote);
    account(l,q,vote);
    account(r,q,vote);
}
}

verus! {
pub trait PacketSource<'a> {
    spec fn packet(&self)->Option<Seq<u8>>;
    spec fn calls(&self)->nat;
    fn query(&mut self)->(out:Option<&'a [u8;1081]>)
        ensures final(self).packet()==old(self).packet(),final(self).calls()==old(self).calls()+1,
            bytes(out)==final(self).packet();
}
pub open spec fn bytes(raw:Option<&[u8;1081]>)->Option<Seq<u8>> {
    match raw {None=>None,Some(b)=>Some(b@)}
}

pub enum Cache<'a> { Unknown, Present, Absent, Loaded(&'a [u8;1081]) }
pub struct Reader<'a> {cache:Cache<'a>, pos:usize}
impl<'a> Reader<'a> {
    pub closed spec fn position(&self)->nat { self.pos as nat }
    pub closed spec fn unresolved(&self)->bool { self.cache is Unknown || self.cache is Present }
    pub closed spec fn valid(&self,raw:Option<Seq<u8>>)->bool {
        &&& raw.is_some() ==> raw.unwrap().len()==1081
        &&& match self.cache {
            Cache::Unknown=>self.pos==0,
            Cache::Present=>raw.is_some() && self.pos<=4,
            Cache::Absent=>raw.is_none() && self.pos==0,
            Cache::Loaded(b)=>raw==Some(b@) && self.pos<=1085,
        }
    }

    // None means no public presence information. Some is appropriate only
    // when that fact is already available at the current public history.
    pub fn new(present:Option<bool>)->(s:Self)
        ensures s.position()==0,
            forall|raw:Option<Seq<u8>>| (raw.is_some() ==> raw.unwrap().len()==1081) &&
                (present.is_some() ==> present.unwrap()==raw.is_some()) ==> #[trigger] s.valid(raw),
            s.unresolved()==(present!=Some(false)),
    {
        let cache=match present {None=>Cache::Unknown,Some(true)=>Cache::Present,Some(false)=>Cache::Absent};
        Reader{cache,pos:0}
    }

    pub closed spec fn needs(&self,n:nat)->bool {
        n>0 && (self.cache is Unknown || (self.cache is Present && self.position()+n>4))
    }
    pub fn read<S:PacketSource<'a>>(&mut self,source:&mut S,dest:&mut[u8])->(n:usize)
        requires old(self).valid(old(source).packet()),
        ensures final(dest).len()==old(dest).len(),
            final(self).valid(final(source).packet()),final(source).packet()==old(source).packet(),
            final(source).calls()==old(source).calls()+(if old(self).needs(old(dest).len() as nat) {1nat} else {0nat}),
            final(self).unresolved()==(old(self).unresolved() && !old(self).needs(old(dest).len() as nat)),
            final(source).calls()+(if final(self).unresolved() {1nat} else {0nat})==
                old(source).calls()+(if old(self).unresolved() {1nat} else {0nat}),
            final(self).position()==old(self).position()+n,n<=old(dest).len(),
            ({
                let wire=request_wire(old(source).packet());
                let at=old(self).position();
                let end=cursor::at_most(at+(old(dest).len() as nat),wire.len());
                &&& at+n==end
                &&& final(dest)@.take(n as int)==wire.subrange(at as int,end as int)
                &&& final(dest)@.skip(n as int)==old(dest)@.skip(n as int)
            }),
    {
        let ghost raw=source.packet();
        let ghost wire=request_wire(raw);
        if dest.len()==0 {return 0;}
        let query=match self.cache {
            Cache::Unknown=>true,
            Cache::Present=>dest.len()>4-self.pos,
            _=>false,
        };
        if query {
            self.cache=match source.query() {Some(b)=>Cache::Loaded(b),None=>Cache::Absent};
        }
        let body=match self.cache {
            Cache::Absent=>{return 0;},
            Cache::Loaded(b)=>Some(b),
            _=>None,
        };
        let start=self.pos;
        let n=core::cmp::min(dest.len(),1085-start);
        let header=[0u8,0,4,57];
        proof {
            assert(raw.is_some());
            assert(confined_boundary::offer::word_bytes(1081)==header@) by {
                assert((1081u32>>24) as u8==0u8 && (1081u32>>16) as u8==0u8 &&
                    (1081u32>>8) as u8==4u8 && 1081u32 as u8==57u8) by(bit_vector);
            }
            assert(wire==header@+raw.unwrap());
        }
        let mut i=0usize;
        while i<n
            invariant i<=n<=dest.len(),dest.len()==old(dest).len(),start+n<=1085,
                raw.is_some(),wire==header@+raw.unwrap(),header@.len()==4,
                body matches Some(b) ==> raw==Some(b@),body.is_none() ==> start+n<=4,
                forall|j:int| 0<=j<i ==> #[trigger] dest@[j]==wire[start+j],
                forall|j:int| i<=j<dest.len() ==> #[trigger] dest@[j]==old(dest)@[j],
            decreases n-i,
        {
            let at=start+i;
            dest[i]=if at<4 {header[at]} else {body.unwrap()[at-4]};
            i+=1;
        }
        self.pos=start+n;
        proof {
            assert(dest@.take(n as int) =~= wire.subrange(start as int,(start+n) as int));
            assert(dest@.skip(n as int) =~= old(dest)@.skip(n as int));
        }
        n
    }
}
}

verus! {
// A packet test can be charged just on reached byte demand when there is a
// coupling of its public contexts. Presence is kept inside the reduction.
pub open spec fn needs_body<A,E>(a:A,policy:spec_fn(A)->Policy<E>,fuel:spec_fn(A)->nat)->bool {
    let dummy=Seq::new(1081,|_:int| 0u8);
    read_run(effects::frame(dummy),0,Seq::empty(),policy(a),fuel(a)).1>4
}

// A positive-capacity request on the empty wire returns no bytes. Up to
// the first actual byte on a present wire these two histories still agree.
proof fn before_first_byte<E>(wire:Seq<u8>,h:Reads<E>,p:Policy<E>,k:nat)
    ensures read_run(wire,0,h,p,k).1==0 ==>
        read_run(wire,0,h,p,k)==read_run(Seq::empty(),0,h,p,k),
    decreases k,
{
    if k>0 {
        if let Some((e,n))=p(h) {
            let end=cursor::at_most(n,wire.len());
            let chunk=wire.subrange(0,end as int);
            let next=h.push((e,chunk));
            cursor::stopped_reads(wire,wire,end,next,p,(k-1) as nat);
            if end==0 {
                assert(chunk =~= Seq::<u8>::empty());
                assert(Seq::<u8>::empty().subrange(0,0) =~= chunk);
                before_first_byte(wire,next,p,(k-1) as nat);
            }
        }
    }
}

pub proof fn common_public_vote<A,E>(l:channel::Network<A>,r:channel::Network<A>,lane:spec_fn(A)->Lane,
    policy:spec_fn(A)->Policy<E>,fuel:spec_fn(A)->nat,vote:spec_fn(A,Reads<E>)->bool)
    requires l.0==r.0,
        (channel::packets(l.1,lane(l.0)).request matches Some(c) ==> c.len()==1081),
        (channel::packets(r.1,lane(r.0)).request matches Some(c) ==> c.len()==1081),
    ensures ({
        let a=channel::packets(l.1,lane(l.0)).request;
        let b=channel::packets(r.1,lane(r.0)).request;
        let q=packet_test(lane,policy,fuel,vote);
        let dummy=effects::frame(Seq::new(1081,|_:int| 0u8));
        let reached=read_run(dummy,0,Seq::empty(),policy(l.0),fuel(l.0)).1;
        q(l)!=q(r) ==> (a.is_some()!=b.is_some() && reached>0) ||
            (a.is_some() && a!=b && needs_body(l.0,policy,fuel))
    }),
{
    let a=channel::packets(l.1,lane(l.0)).request;
    let b=channel::packets(r.1,lane(r.0)).request;
    let dummy=effects::frame(Seq::new(1081,|_:int| 0u8));
    before_first_byte(dummy,Seq::empty(),policy(l.0),fuel(l.0));
    if let Some(x)=a { body_demand(x,policy(l.0),fuel(l.0)); }
    if let Some(y)=b { body_demand(y,policy(r.0),fuel(r.0)); }
}
}

verus! {
impl<'a> Reader<'a> {
    // Here dest.len() is the actual public positive return count (or zero),
    // already available at this event. The caller must bind that count to
    // the request stream. A positive return on an absent request is
    // inconsistent with that premise. No presence signal precedes the event.
    pub fn on_return<S:PacketSource<'a>>(&mut self,source:&mut S,dest:&mut[u8])
        requires old(self).valid(old(source).packet()),
            old(self).position()+old(dest).len()<=request_wire(old(source).packet()).len(),
        ensures final(dest).len()==old(dest).len(),
            final(self).valid(final(source).packet()),final(source).packet()==old(source).packet(),
            final(self).position()==old(self).position()+old(dest).len(),
            final(dest)@==request_wire(old(source).packet()).subrange(old(self).position() as int,
                final(self).position() as int),
            final(source).calls()==old(source).calls()+(if old(self).unresolved() &&
                    old(dest).len()>0 && final(self).position()>4 {1nat} else {0nat}),
            final(source).calls()+(if final(self).unresolved() {1nat} else {0nat})==
                old(source).calls()+(if old(self).unresolved() {1nat} else {0nat}),
    {
        if dest.len()>0 && matches!(self.cache,Cache::Unknown) {
            self.cache=Cache::Present;
        }
        let n=self.read(source,dest);
        proof { assert(dest@.take(n as int) =~= dest@); }
    }
}
}
