//! Private reconstruction of a single enrolled recipient's stopped read history.
use crate::{checked_slot_reads as reads,checked_slot_decoder as checked,
    immutable_checkpoint_handoff as file,isolated_qwen as qwen,joined_slot_handoff as slot,
    joint as j,mailbox_pipe as fifo};
use slot::owner;
use confined_inference::decoder::bf16_weights;
use vstd::prelude::*;

verus! {

// The count replaces exactly the payload of a successful read. In particular
// a zero-byte success, EOF, pending operation and error remain distinct.
pub enum ReadShape { Bytes(nat), Again, Eof, Error(int), Count(nat), Poll(bool,bool) }
pub type Summary<H> = Seq<(Option<H>,Option<(j::Address,ReadShape)>)>;
pub type View<H> = Seq<(Option<H>,Option<(j::Address,fifo::Reply)>)>;

pub open spec fn shape(r:fifo::Reply)->ReadShape {
    match r {
        fifo::Reply::Bytes(b)=>ReadShape::Bytes(b.len()),fifo::Reply::Again=>ReadShape::Again,
        fifo::Reply::Eof=>ReadShape::Eof,fifo::Reply::Error(e)=>ReadShape::Error(e),
        fifo::Reply::Count(n)=>ReadShape::Count(n),fifo::Reply::Poll(r,h)=>ReadShape::Poll(r,h),
    }
}
pub open spec fn expand(r:ReadShape,body:Seq<u8>,pos:nat)->fifo::Reply {
    match r {
        ReadShape::Bytes(n)=>fifo::Reply::Bytes(body.subrange(pos as int,(pos+n) as int)),
        ReadShape::Again=>fifo::Reply::Again,ReadShape::Eof=>fifo::Reply::Eof,
        ReadShape::Error(e)=>fifo::Reply::Error(e),ReadShape::Count(n)=>fifo::Reply::Count(n),
        ReadShape::Poll(r,h)=>fifo::Reply::Poll(r,h),
    }
}

// This FIFO has one enrolled address. H contains host-visible metadata only.
// A multi-recipient composition must retain other private deliveries in their
// own private components, outside H and the host projection.
pub open spec fn bind<H>(h:fifo::History<Option<H>>,a:j::Address)->View<H> {
    h.map(|_i:int,row:fifo::Row<Option<H>>| (row.0,
        match row.1 {Some(r)=>Some((a,r)),None=>None}))
}
pub open spec fn pack<H>(h:fifo::History<Option<H>>,a:j::Address)->Summary<H> {
    h.map(|_i:int,row:fifo::Row<Option<H>>| (row.0,
        match row.1 {Some(r)=>Some((a,shape(r))),None=>None}))
}
pub open spec fn amount<H>(h:Summary<H>)->nat decreases h.len() {
    if h.len()==0 {0} else {
        amount(h.drop_last())+match h.last().1 {Some((_,ReadShape::Bytes(n)))=>n,_=>0nat}
    }
}
pub open spec fn restore<H>(s:Summary<H>,private_body:Seq<u8>)->View<H> decreases s.len() {
    if s.len()==0 {Seq::empty()} else {
        let p=s.drop_last();let row=s.last();
        restore(p,private_body).push((row.0, match row.1 {
            Some((a,r))=>Some((a,expand(r,private_body,amount(p)))),None=>None}))
    }
}
// The host receives precisely the original metadata projection. It has no
// dependency on the recipient's private body, read lengths or read statuses.
pub open spec fn host<H>(s:Summary<H>)->Seq<H> decreases s.len() {
    if s.len()==0 {Seq::empty()} else {
        let p=host(s.drop_last());match s.last().0 {Some(m)=>p.push(m),None=>p}
    }
}

// Reconstruct each read from its own byte interval. Agreement of concatenated
// output alone would omit the partition, interleavings and zero-length reads.
pub proof fn lossless<H>(h:fifo::History<Option<H>>,a:j::Address,body:Seq<u8>)
    requires reads::collected(h).is_prefix_of(body),
    ensures restore(pack(h,a),body)==bind(h,a),
        amount(pack(h,a))==reads::collected(h).len(),
        host(pack(h,a))==reads::public_rows(h),
    decreases h.len(),
{
    let s=pack(h,a);let v=bind(h,a);
    if h.len()==0 {
        assert(s =~= Seq::empty());assert(v =~= Seq::empty());
    } else {
        let p=h.drop_last();let old=reads::collected(p);let last=h.last();let frag=reads::bytes(last.1);
        assert(s.drop_last() =~= pack(p,a));assert(v.drop_last() =~= bind(p,a));
        assert(old.is_prefix_of(body));
        lossless(p,a,body);
        assert(reads::collected(h)==old+frag);
        assert(old.len()+frag.len()<=body.len());
        assert forall|i:int| 0<=i<frag.len() implies body[old.len() as int+i]==#[trigger] frag[i] by {
            assert(reads::collected(h)[old.len() as int+i]==frag[i]);
        }
        assert(body.subrange(old.len() as int,(old.len()+frag.len()) as int) =~= frag);
        if let Some(r)=last.1 {match r {fifo::Reply::Bytes(_)=>{},_=>{}}}
        assert(restore(s,body) =~= v);
    }
}
// Even the authorized reconstruction is causal: every unconsumed suffix
// can be replaced arbitrarily without changing any reconstructed row.
pub proof fn unread_suffix<H>(s:Summary<H>,a:Seq<u8>,b:Seq<u8>)
    requires amount(s)<=a.len(),amount(s)<=b.len(),a.take(amount(s) as int)==b.take(amount(s) as int),
    ensures restore(s,a)==restore(s,b),
    decreases s.len()
{
    if s.len()>0 {
        let p=s.drop_last();let n=amount(p);
        assert(a.take(n as int) =~= b.take(n as int));
        unread_suffix(p,a,b);
        if let Some((_,ReadShape::Bytes(k)))=s.last().1 {
            assert(amount(s)==n+k);
            assert forall|i:int| n<=i<n+k implies #[trigger] a[i]==b[i] by {
                assert(a.take(amount(s) as int)[i]==a[i]);
                assert(b.take(amount(s) as int)[i]==b[i]);
            }
            assert(a.subrange(n as int,(n+k) as int) =~= b.subrange(n as int,(n+k) as int));
        }
    }
}
proof fn earlier<H>(h:fifo::History<Option<H>>,k:nat)
    requires k<=h.len(),
    ensures reads::collected(h.take(k as int)).is_prefix_of(reads::collected(h)),
    decreases h.len()-k,
{
    if k==h.len() {assert(h.take(k as int) =~= h);} else {
        let p=h.drop_last();
        earlier(p,k);
        assert(p.take(k as int) =~= h.take(k as int));
    }
}

pub proof fn all_stops<H,A>(h:fifo::History<Option<H>>,addr:j::Address,body:Seq<u8>,
    policy:spec_fn(View<H>)->Option<A>,test:spec_fn(View<H>)->bool)
    requires reads::collected(h).is_prefix_of(body),
    ensures forall|k:nat|k<=h.len() ==> ({
        let full=bind(h,addr).take(k as int);
        let summary=(#[trigger] pack(h,addr).take(k as int));
        let rebuilt=restore(summary,body);
        &&& rebuilt==full && policy(rebuilt)==policy(full) && test(rebuilt)==test(full)
        &&& host(summary)==reads::public_rows(h.take(k as int))
    })
{
    assert forall|k:nat|k<=h.len() implies ({
        let full=bind(h,addr).take(k as int);
        let summary=(#[trigger] pack(h,addr).take(k as int));
        let rebuilt=restore(summary,body);
        &&& rebuilt==full && policy(rebuilt)==policy(full) && test(rebuilt)==test(full)
        &&& host(summary)==reads::public_rows(h.take(k as int))
    }) by {
        let p=h.take(k as int);
        earlier(h,k);
        assert(reads::collected(p).is_prefix_of(body));
        assert(pack(h,addr).take(k as int) =~= pack(p,addr));
        assert(bind(h,addr).take(k as int) =~= bind(p,addr));
        lossless(p,addr,body);
    }
}

pub proof fn checked_stops<H,D,A>(image:Seq<u8>,selected:Seq<u8>,hash_rows:Seq<file::Reply>,
    load_rows:Seq<file::Reply>,mode:file::Mode,digest:spec_fn(Seq<u8>)->D,
    before:Seq<owner::Step>,q:int,ticket:bool,later:Seq<owner::Step>,ticks:Seq<reads::Tick<H>>,
    user:Seq<u8>,stop:bool,addr:j::Address,policy:spec_fn(View<H>)->Option<A>,test:spec_fn(View<H>)->bool)
    requires file::faithful(image,hash_rows,file::Mode::HashBySize),file::faithful(image,load_rows,mode),
        file::pass(hash_rows,file::Mode::HashBySize,image.len()).phase is Done,
        file::pass(load_rows,mode,image.len()).phase is Done,
        digest(file::pass(hash_rows,file::Mode::HashBySize,image.len()).bytes)==digest(selected),
        q>=0,owner::run(before).bit.is_none(),
        checked::worker_binding(before,bf16_weights(file::pass(load_rows,mode,image.len()).bytes),user,stop),
        ({
            let f=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
            checked::decoder_returns(reads::run(ticks,f).cuts,f)
        }),
    ensures ({
        let f=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
        let h=reads::run(ticks,f).history;
        let body=reads::body(Some(qwen::evaluator(bf16_weights(selected))(user,stop)));
        &&& host(pack(h,addr))==reads::public_events(ticks)
        &&& (image!=selected && digest(image)==digest(selected)) ||
            forall|k:nat|k<=h.len() ==> ({
                let summary=(#[trigger] pack(h,addr).take(k as int));
                let rebuilt=restore(summary,body);
                let full=bind(h,addr).take(k as int);
                &&& rebuilt==full && policy(rebuilt)==policy(full) && test(rebuilt)==test(full)
                &&& host(summary)==reads::public_rows(h.take(k as int))
            })
    })
{
    let f=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
    let h=reads::run(ticks,f).history;
    reads::stopped_reads(ticks,f);
    assert(reads::collected(h).is_prefix_of(reads::body(f)));
    lossless(h,addr,reads::body(f));
    reads::checked_prefix(image,selected,hash_rows,load_rows,mode,digest,before,q,ticket,later,ticks,user,stop);
    let body=reads::body(Some(qwen::evaluator(bf16_weights(selected))(user,stop)));
    if reads::collected(h).is_prefix_of(body) {all_stops(h,addr,body,policy,test);}
}

// Average over the original trials, preserving each address and authorized
// body and applying the same final test. An exception can be charged to the
// selected-image digest witness from checked_stops. No independence is needed.
pub proof fn test_mass<H>(n:nat,w:spec_fn(nat)->real,h:spec_fn(nat)->fifo::History<Option<H>>,
    addr:spec_fn(nat)->j::Address,body:spec_fn(nat)->Seq<u8>,bad:spec_fn(nat)->bool,test:spec_fn(View<H>)->bool)
    requires forall|i:nat|i<n ==> #[trigger] w(i)>=0real &&
        (!bad(i) ==> reads::collected(h(i)).is_prefix_of(body(i))),
    ensures ({
        let full=|i:nat|test(bind(h(i),addr(i)));
        let reduced=|i:nat|test(restore(pack(h(i),addr(i)),body(i)));
        let gap=crate::read_risk::event_mass(n,w,full)-crate::read_risk::event_mass(n,w,reduced);
        let exception=crate::read_risk::event_mass(n,w,bad);
        -exception<=gap<=exception
    })
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        test_mass(k,w,h,addr,body,bad,test);
        assert(w(k)>=0real);
        if !bad(k) {lossless(h(k),addr(k),body(k));}
    }
}

} // verus!
