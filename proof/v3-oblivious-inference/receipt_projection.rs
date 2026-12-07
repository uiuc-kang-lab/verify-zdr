//! Reconstruct the receipt bytes online from the public view of one V3 address.
use vstd::prelude::*;
use confined_boundary::{effects::Hash, offer};
#[cfg(verus_keep_ghost)]
use confined_boundary::packet_game::Export;

verus! {
// Each event carries its original public metadata (including times and I/O
// outcomes). Response chunks must be assigned to the addressed response
// in stream order. Only receipt bytes are erased from the enriched view.
pub enum Event<E> { Response(E,Seq<u8>), Receipt(E,nat), Other(E) }
pub type ReceiptView<E> = Seq<(Event<E>,Seq<u8>)>;

pub struct State {pub response:Seq<u8>,pub sent:nat}
pub open spec fn initial()->State {State{response:Seq::empty(),sent:0}}

pub open spec fn step<E,D:Hash>(s:State,e:Event<E>)->Option<(State,Seq<u8>)> {
    match e {
        Event::Other(_)=>Some((s,Seq::empty())),
        Event::Response(_,chunk)=>Some((State{response:s.response+chunk,..s},Seq::empty())),
        Event::Receipt(_,n)=>{
            let end=s.sent+n;
            let header=offer::word_bytes(32);
            if end>36 {None}
            else if n==0 {Some((s,Seq::empty()))}
            else if end<=4 {Some((State{sent:end,..s},header.subrange(s.sent as int,end as int)))}
            else if s.response.len()==50 && s.response.take(4)==offer::word_bytes(46) {
                let wire=(Export::Receipt{received:s.response.skip(4)}).observed::<D>();
                Some((State{sent:end,..s},wire.subrange(s.sent as int,end as int)))
            } else {None}
        },
    }
}

pub open spec fn erase<E>(v:ReceiptView<E>)->Seq<Event<E>> {
    v.map(|_:int,row:(Event<E>,Seq<u8>)|row.0)
}
pub open spec fn restore<E,D:Hash>(v:Seq<Event<E>>)->Option<(State,ReceiptView<E>)> decreases v.len() {
    if v.len()==0 {Some((initial(),Seq::empty()))} else {
        match restore::<E,D>(v.drop_last()) {
            None=>None,
            Some((s,h))=>match step::<E,D>(s,v.last()) {
                None=>None,
                Some((next,bytes))=>Some((next,h.push((v.last(),bytes)))),
            },
        }
    }
}

// The source may have a different physical response body in each world.
// The local premise is matching only through the digest bytes actually
// returned; it never assumes a whole digest is public on a partial write.
pub open spec fn sourced<D:Hash>(s:State,count:nat,actual:Seq<u8>,opened:Seq<u8>)->bool {
    let end=s.sent+count;
    let honest=(Export::Receipt{received:opened}).observed::<D>();
    &&& end<=36 && actual==honest.subrange(s.sent as int,end as int)
    &&& count>0 && end>4 ==> s.response.len()==50 && s.response.take(4)==offer::word_bytes(46)
        && (Export::Receipt{received:s.response.skip(4)}).observed::<D>()
            .subrange(s.sent as int,end as int)==actual
}

// The native binding supplies identical body bytes at the hash call. No
// collision-resistance or random-oracle assumption is required here.
pub proof fn matched_body<D:Hash>(s:State,count:nat,opened:Seq<u8>)
    requires s.sent+count<=36,
        count>0 && s.sent+count>4 ==> opened.len()==46 && s.response==offer::word_bytes(46)+opened,
    ensures ({
        let wire=(Export::Receipt{received:opened}).observed::<D>();
        sourced::<D>(s,count,wire.subrange(s.sent as int,(s.sent+count) as int),opened)
    }),
{
    if count>0 && s.sent+count>4 {
        assert(s.response.skip(4) =~= opened);
        assert(s.response.take(4) =~= offer::word_bytes(46));
    }
}

pub proof fn source_step<E,D:Hash>(s:State,meta:E,n:nat,actual:Seq<u8>,opened:Seq<u8>)
    requires sourced::<D>(s,n,actual,opened),
    ensures step::<E,D>(s,Event::Receipt(meta,n))==Some((State{sent:s.sent+n,..s},actual)),
{
    let wire=(Export::Receipt{received:opened}).observed::<D>();
    if n==0 {assert(wire.subrange(s.sent as int,s.sent as int) =~= Seq::<u8>::empty());}
    else if s.sent+n<=4 {
        assert(wire.subrange(s.sent as int,(s.sent+n) as int) =~=
               offer::word_bytes(32).subrange(s.sent as int,(s.sent+n) as int));
    }
}

pub open spec fn conform<E,D:Hash>(h:ReceiptView<E>)->bool decreases h.len() {
    if h.len()==0 {true} else {
        let pre=h.drop_last();
        let (e,data)=h.last();
        &&& conform::<E,D>(pre)
        &&& match restore::<E,D>(erase(pre)) {
            Some((s,_))=>match e {
                Event::Receipt(_,n)=> exists|opened:Seq<u8>| #[trigger] sourced::<D>(s,n,data,opened),
                _=>data.len()==0,
            },
            None=>false,
        }
    }
}

pub proof fn exact_view<E,D:Hash>(h:ReceiptView<E>)
    requires conform::<E,D>(h),
    ensures restore::<E,D>(erase(h)) matches Some((_,v)) && v==h,
    decreases h.len(),
{
    if h.len()>0 {
        let pre=h.drop_last();
        exact_view::<E,D>(pre);
        assert(erase(h).drop_last() =~= erase(pre));
        let s=restore::<E,D>(erase(pre)).unwrap().0;
        let (e,data)=h.last();
        if let Event::Receipt(meta,n)=e {
            let opened=choose|opened:Seq<u8>| sourced::<D>(s,n,data,opened);
            source_step::<E,D>(s,meta,n,data,opened);
        } else {assert(data =~= Seq::<u8>::empty());}
        assert(pre.push((e,data)) =~= h);
    }
}

// An observer on the retained public events can implement any test of the
// receipt-enriched history. Undefined reconstructions receive a fixed vote.
pub open spec fn public_test<E,D:Hash>(test:spec_fn(ReceiptView<E>)->bool)->spec_fn(Seq<Event<E>>)->bool {
    |p:Seq<Event<E>>| match restore::<E,D>(p) {Some((_,h))=>test(h),None=>false}
}

pub proof fn same_vote<E,D:Hash>(h:ReceiptView<E>,test:spec_fn(ReceiptView<E>)->bool)
    requires conform::<E,D>(h),
    ensures public_test::<E,D>(test)(erase(h))==test(h),
{ exact_view::<E,D>(h); }
}

verus! {
// A cache belongs to one addressed response. Supply only bytes observed by
// this event. After hashing, keep that same response for later fragments.
pub fn render<D:Hash>(response:&[u8],from:usize,dest:&mut[u8],cache:&mut Option<[u8;32]>)->(ok:bool)
    requires old(cache).is_some() ==> old(cache).unwrap()==D::digest(response@.skip(4)),
    ensures final(dest).len()==old(dest).len(),
        ({
            let s=State{response:response@,sent:from as nat};
            let next=step::<(),D>(s,Event::Receipt((),old(dest).len() as nat));
            &&& ok==next.is_some()
            &&& ok ==> final(dest)@==next.unwrap().1
            &&& !ok ==> final(dest)@==old(dest)@
        }),
        final(cache).is_some()==(old(cache).is_some() ||
            (ok && old(dest).len()>0 && from+old(dest).len()>4)),
        final(cache).is_some() ==> final(cache).unwrap()==D::digest(response@.skip(4)),
{
    if from>36 || dest.len()>36-from {return false;}
    if dest.len()==0 {return true;}
    let end=from+dest.len();
    if end>4 {
        if response.len()!=50 {return false;}
        let length=offer::read_word(response,0);
        proof {
            assert(offer::word(response@.take(4),0)==offer::word(response@,0));
            offer::canonical_word(response@.take(4),length);
            assert(response@.take(4)==offer::word_bytes(46) ==> length==46) by {
                assert(offer::word(offer::word_bytes(46),0)==46) by(compute);
            }
        }
        if length!=46 {return false;}
        if cache.is_none() {
            *cache=Some(D::sha256(&response[4..]));
        }
    }
    let mut header=[0u8;4];
    offer::write_word(&mut header,0,32);
    proof {assert(header@.subrange(0,4) =~= header@);}
    let ghost wire=(Export::Receipt{received:response@.skip(4)}).observed::<D>();
    let mut i=0usize;
    while i<dest.len()
        invariant dest.len()==old(dest).len(),from+dest.len()<=36,
            i<=dest.len(),header@==offer::word_bytes(32),
            wire==header@+D::digest(response@.skip(4))@,
            from+dest.len()>4 ==> cache.is_some() && cache.unwrap()==D::digest(response@.skip(4)),
            forall|j:int| 0<=j<i ==> #[trigger] dest@[j]==wire[from+j],
        decreases dest.len()-i,
    {
        let offset=from+i;
        let b=if offset<4 {header[offset]} else {cache.unwrap()[offset-4]};
        assert(b==wire[offset as int]);
        dest[i]=b;
        i+=1;
    }
    proof {
        assert(dest@ =~= wire.subrange(from as int,end as int));
        if end<=4 {assert(dest@ =~= offer::word_bytes(32).subrange(from as int,end as int));}
    }
    true
}
}

use confined_boundary::{client::{PaddedAwaiting,ReadResult},effects::{self,Io},noise_nk::Primitives};

verus! {
// Bridge the actual padded client operation to every subrange of its
// emitted receipt, including an I/O failure after a partial receipt write.
pub fn checked_response<P:Primitives,I:Io,D:Hash>(pending:PaddedAwaiting<P>,io:&mut I,
    wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8])->(result:ReadResult)
    requires pending.valid(),pending.approval().max_response==16,
    ensures ({
        let start=old(io).observed().len();
        let published=final(io).observed().skip(start as int);
        let frame=final(wire)@;
        &&& final(io).observed()==old(io).observed()+published && published.len()<=36
        &&& published.len()>0 ==> final(io).received()==old(io).received()+frame
        &&& forall|from:nat,n:nat,public:Seq<u8>| from+n<=published.len() &&
            (n>0 && from+n>4 ==> public==frame && public.take(4)==offer::word_bytes(46))
            ==> #[trigger] sourced::<D>(State{response:public,sent:from},n,
                published.subrange(from as int,(from+n) as int),frame.skip(4))
    }),
{
    let ghost before=io.observed();
    let result=pending.read_and_deliver::<I,D>(io,wire,scratch,dest);
    let ghost sent=io.observed().skip(before.len() as int);
    let ghost body=wire@.skip(4);
    let ghost full=(Export::Receipt{received:body}).observed::<D>();
    proof {
        if result is Stopped || result is WrongCapacity {
            assert(sent =~= Seq::<u8>::empty());
        } else {
            let k=choose|k:int| 0<=k<=full.len() && io.observed()==before+full.take(k);
            assert(sent =~= full.take(k));
        }
        assert(io.observed() =~= before+sent);
        assert forall|from:nat,n:nat,public:Seq<u8>| from+n<=sent.len() &&
            (n>0 && from+n>4 ==> public==wire@ && public.take(4)==offer::word_bytes(46))
            implies #[trigger] sourced::<D>(State{response:public,sent:from},n,
                    sent.subrange(from as int,(from+n) as int),body) by {
            assert(sent.subrange(from as int,(from+n) as int) =~=
                full.subrange(from as int,(from+n) as int));
            if n>0 && from+n>4 {assert(public =~= offer::word_bytes(46)+body);}
            matched_body::<D>(State{response:public,sent:from},n,body);
        }
    }
    result
}
}

verus! {
// The host may ask for its next action at any earlier prefix. This result
// excludes use of response bytes which arrive only after that action.
pub proof fn adaptive_prefix<E,D:Hash,A>(h:ReceiptView<E>,cut:nat,policy:spec_fn(ReceiptView<E>)->A)
    requires cut<=h.len(),conform::<E,D>(h),
    ensures ({
        let original=h.take(cut as int);
        let projected=erase(h).take(cut as int);
        &&& conform::<E,D>(original)
        &&& restore::<E,D>(projected) matches Some((_,v)) && v==original && policy(v)==policy(original)
    }),
    decreases h.len(),
{
    assert(erase(h.take(cut as int)) =~= erase(h).take(cut as int));
    if cut==h.len() {
        assert(h.take(cut as int) =~= h);
        exact_view::<E,D>(h);
    } else {
        adaptive_prefix::<E,D,A>(h.drop_last(),cut,policy);
        assert(h.take(cut as int) =~= h.drop_last().take(cut as int));
    }
    exact_view::<E,D>(h.take(cut as int));
}
}

verus! {
// One response on the collector's addressed connection. The collector reads
// the bounded frame before sendall. Socket delivery may precede the return
// of sendall, so Forward describes accepted bytes, not a syscall timestamp.
pub enum RelayAction { Observe(Seq<u8>), Forward(nat), Consume(nat), Idle }
pub struct RelayPrefix { pub seen:Seq<u8>, pub forwarded:nat, pub consumed:nat }

pub open spec fn relay_step(s:RelayPrefix,a:RelayAction)->Option<RelayPrefix> {
    match a {
        RelayAction::Observe(chunk)=>if s.seen.len()+chunk.len()<=50 {
            Some(RelayPrefix{seen:s.seen+chunk,..s})
        } else {None},
        RelayAction::Forward(n)=>if s.seen.len()==50 && s.seen.take(4)==offer::word_bytes(46)
            && s.forwarded+n<=50 {Some(RelayPrefix{forwarded:s.forwarded+n,..s})} else {None},
        RelayAction::Consume(n)=>if s.consumed+n<=s.forwarded {
            Some(RelayPrefix{consumed:s.consumed+n,..s})
        } else {None},
        RelayAction::Idle=>Some(s),
    }
}

pub open spec fn relay_prefix(actions:Seq<RelayAction>)->Option<RelayPrefix>
    decreases actions.len(),
{
    if actions.len()==0 { Some(RelayPrefix{seen:Seq::empty(),forwarded:0,consumed:0}) }
    else {
        match relay_prefix(actions.drop_last()) {
            Some(s)=>relay_step(s,actions.last()),None=>None,
        }
    }
}

pub proof fn relay_order(actions:Seq<RelayAction>)
    ensures relay_prefix(actions) matches Some(s) ==> {
        &&& s.consumed<=s.forwarded<=s.seen.len()<=50
        &&& s.forwarded>0 ==> s.seen.len()==50 && s.seen.take(4)==offer::word_bytes(46)
    },
    decreases actions.len(),
{
    if actions.len()>0 {
        relay_order(actions.drop_last());
        if let Some(s)=relay_prefix(actions.drop_last()) {
            if let RelayAction::Observe(chunk)=actions.last() {
                if s.seen.len()+chunk.len()<=50 && s.forwarded>0 {
                    assert(s.seen+chunk =~= s.seen);
                }
            }
        }
    }
}

// Bind the client's consumed frame to the ordered byte stream. Completion
// plus the relay transitions now imply availability at this very prefix.
pub proof fn relayed_receipt<D:Hash>(actions:Seq<RelayAction>,from:nat,n:nat,wire:Seq<u8>)
    requires relay_prefix(actions) matches Some(s) && s.consumed==50
        && wire==s.seen.take(s.consumed as int), from+n<=36,
    ensures ({
        let s=State{response:relay_prefix(actions).unwrap().seen,sent:from};
        let body=wire.skip(4);
        let receipt=(Export::Receipt{received:body}).observed::<D>();
        sourced::<D>(s,n,receipt.subrange(from as int,(from+n) as int),body)
    }),
{
    relay_order(actions);
    let s=relay_prefix(actions).unwrap();
    assert(wire =~= s.seen);
    assert(s.seen =~= offer::word_bytes(46)+wire.skip(4));
    matched_body::<D>(State{response:s.seen,sent:from},n,wire.skip(4));
}
}
