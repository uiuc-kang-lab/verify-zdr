use vstd::prelude::*;
use alloc::vec::Vec;
use crate::effects;

verus! {

/// A committed endpoint byte, indexed in its own connection and direction.
#[derive(Clone, Copy)]
pub struct Byte {
    pub id:usize, pub to_service:bool, pub write:bool, pub offset:usize, pub value:u8,
}

pub open spec fn matches(e:Byte,id:usize,d:bool,w:bool)->bool {
    e.id==id && e.to_service==d && e.write==w
}
pub open spec fn stream(t:Seq<Byte>,id:usize,d:bool,w:bool)->Seq<u8>
    decreases t.len(),
{
    if t.len()==0 { Seq::empty() } else {
        let before=stream(t.drop_last(),id,d,w);
        if matches(t.last(),id,d,w) {before.push(t.last().value)} else {before}
    }
}
pub open spec fn writes(t:Seq<Byte>,id:usize,d:bool)->Seq<u8> {stream(t,id,d,true)}
pub open spec fn reads(t:Seq<Byte>,id:usize,d:bool)->Seq<u8> {stream(t,id,d,false)}

pub open spec fn step(t:Seq<Byte>,e:Byte)->bool {
    &&& e.offset==stream(t,e.id,e.to_service,e.write).len()
    &&& !e.write ==> e.offset<writes(t,e.id,e.to_service).len()
         && e.value==writes(t,e.id,e.to_service)[e.offset as int]
}
pub open spec fn legal(t:Seq<Byte>)->bool decreases t.len() {
    t.len()==0 || (legal(t.drop_last()) && step(t.drop_last(),t.last()))
}
proof fn extend_stream(t:Seq<Byte>,e:Byte,id:usize,d:bool,w:bool)
    ensures stream(t.push(e),id,d,w)==if matches(e,id,d,w) {stream(t,id,d,w).push(e.value)} else {stream(t,id,d,w)},
{
    assert(t.push(e).drop_last() =~= t);
}
proof fn cut_step(t:Seq<Byte>,i:int,id:usize,d:bool,w:bool)
    requires 0<=i<t.len(),
    ensures stream(t.take(i+1),id,d,w)==if matches(t[i],id,d,w) {stream(t.take(i),id,d,w).push(t[i].value)} else {stream(t.take(i),id,d,w)},
{
    assert(t.take(i+1) =~= t.take(i).push(t[i]));
    extend_stream(t.take(i),t[i],id,d,w);
}
pub proof fn prefix_history(t:Seq<Byte>,i:int,id:usize,d:bool,w:bool)
    requires 0<=i<=t.len(),
    ensures effects::prefix(stream(t.take(i),id,d,w),stream(t,id,d,w)),
        legal(t) ==> legal(t.take(i)),
    decreases t.len()-i,
{
    if i==t.len() {assert(t.take(i) =~= t); let x=stream(t,id,d,w); assert(x.take(x.len() as int) =~= x);}
    else {
        let a=t.drop_last();
        prefix_history(a,i,id,d,w);
        assert(a.take(i) =~= t.take(i));
        let before=stream(a,id,d,w);let cut=stream(t.take(i),id,d,w);
        if matches(t.last(),id,d,w) {
            assert(before.push(t.last().value).take(cut.len() as int) =~= cut);
        }
    }
}
pub proof fn directional(t:Seq<Byte>,id:usize,d:bool)
    requires legal(t),
    ensures effects::prefix(reads(t,id,d),writes(t,id,d)),
    decreases t.len(),
{
    if t.len()>0 {
        let a=t.drop_last();let e=t.last();directional(a,id,d);
        assert(a.push(e) =~= t);extend_stream(a,e,id,d,false);extend_stream(a,e,id,d,true);
        let r=reads(a,id,d);let s=writes(a,id,d);
        if matches(e,id,d,true) { assert(s.push(e.value).take(r.len() as int) =~= r); }
        if matches(e,id,d,false) { assert(s.take(r.len() as int+1) =~= r.push(e.value)); }
    } else {assert(writes(t,id,d).take(0) =~= reads(t,id,d));}
}

/// Identify the unique earlier write occurrence for every read byte, even
/// when other streams, or earlier bytes of this stream, carry equal values.
pub open spec fn origin(t:Seq<Byte>,read:int,write:int)->bool {
    &&& 0<=write<read<t.len() && !t[read].write
    &&& matches(t[write],t[read].id,t[read].to_service,true)
    &&& t[write].offset==t[read].offset && t[write].value==t[read].value
}
proof fn event_at(t:Seq<Byte>,i:int)
    requires legal(t),0<=i<t.len(),
    ensures step(t.take(i),t[i]),
{
    prefix_history(t,i+1,t[i].id,t[i].to_service,true);
    assert(t.take(i+1).drop_last() =~= t.take(i));
}
proof fn nth_write(t:Seq<Byte>,id:usize,d:bool,n:int)
    requires legal(t),0<=n<writes(t,id,d).len(),
    ensures exists|j:int| 0<=j<t.len() && matches(#[trigger] t[j],id,d,true)
        && t[j].offset==n && t[j].value==writes(t,id,d)[n],
    decreases t.len(),
{
    let a=t.drop_last();let e=t.last();
    if n<writes(a,id,d).len() {
        nth_write(a,id,d,n);
        let j=choose|j:int| 0<=j<a.len() && matches(#[trigger] a[j],id,d,true)
            && a[j].offset==n && a[j].value==writes(a,id,d)[n];
        assert(t[j]==a[j]);
    } else {assert(matches(t[t.len()-1],id,d,true));}
}
proof fn ordered_writes(t:Seq<Byte>,i:int,j:int)
    requires legal(t),0<=i<j<t.len(),t[i].write,matches(t[j],t[i].id,t[i].to_service,true),
    ensures t[i].offset<t[j].offset,
{
    let id=t[i].id;let d=t[i].to_service;
    event_at(t,i);event_at(t,j);
    cut_step(t,i,id,d,true);
    prefix_history(t.take(j),i+1,id,d,true);
    assert(t.take(j).take(i+1) =~= t.take(i+1));
}
pub proof fn read_origin(t:Seq<Byte>,i:int)
    requires legal(t),0<=i<t.len(),!t[i].write,
    ensures exists|j:int| #[trigger] origin(t,i,j)
        && forall|k:int| #[trigger] origin(t,i,k) ==> k==j,
{
    let e=t[i];let before=t.take(i);let id=e.id;let d=e.to_service;
    event_at(t,i);prefix_history(t,i,id,d,true);
    nth_write(before,id,d,e.offset as int);
    let j=choose|j:int| 0<=j<before.len() && matches(#[trigger] before[j],id,d,true)
        && before[j].offset==e.offset && before[j].value==writes(before,id,d)[e.offset as int];
    assert(t[j]==before[j]);
    assert(origin(t,i,j));
    assert forall|k:int| #[trigger] origin(t,i,k) implies k==j by {
        if k<j {ordered_writes(t,k,j);} else if j<k {ordered_writes(t,j,k);}
    }
}

pub open spec fn drained(t:Seq<Byte>,id:usize)->bool {
    writes(t,id,true)==reads(t,id,true) && writes(t,id,false)==reads(t,id,false)
}
pub open spec fn delta(t:Seq<Byte>,id:usize,d:bool,w:bool,start:int,end:int)->Seq<u8> {
    stream(t.take(end),id,d,w).skip(stream(t.take(start),id,d,w).len() as int)
}
proof fn direction_between(t:Seq<Byte>,id:usize,d:bool,start:int,end:int)
    requires legal(t),0<=start<=end<=t.len(),drained(t.take(start),id),
    ensures effects::prefix(delta(t,id,d,false,start,end),delta(t,id,d,true,start,end)),
{
    prefix_history(t,end,id,d,false);
    let a=t.take(end);
    prefix_history(a,start,id,d,false);prefix_history(a,start,id,d,true);
    directional(a,id,d);
    assert(a.take(start) =~= t.take(start));
    let r=delta(t,id,d,false,start,end);let w=delta(t,id,d,true,start,end);
    assert(w.take(r.len() as int) =~= r);
}
pub proof fn peer_prefixes(t:Seq<Byte>,id:usize,start:int,end:int)
    requires legal(t),0<=start<=end<=t.len(),drained(t.take(start),id),
    ensures effects::prefix(delta(t,id,true,false,start,end),delta(t,id,true,true,start,end)),
        effects::prefix(delta(t,id,false,false,start,end),delta(t,id,false,true,start,end)),
{
    direction_between(t,id,true,start,end);direction_between(t,id,false,start,end);
}

/// Each event returned by this endpoint call carries the original byte and
/// its absolute stream offset. Histories before the call remain untouched.
pub open spec fn batch(old:Seq<Byte>,next:Seq<Byte>,id:usize,d:bool,w:bool,bytes:Seq<u8>)->bool {
    let base=stream(old,id,d,w).len();
    &&& next.len()==old.len()+bytes.len() && next.take(old.len() as int)==old
    &&& forall|i:int| 0<=i<bytes.len() ==> {
        let e=#[trigger] next[old.len()+i]; matches(e,id,d,w) && e.value==bytes[i] && e.offset==base+i
    }
}
pub proof fn batch_projection(initial:Seq<Byte>,t:Seq<Byte>,id:usize,d:bool,w:bool,bytes:Seq<u8>,
        selected:usize,dir:bool,write:bool)
    requires batch(initial,t,id,d,w,bytes),
    ensures stream(t,selected,dir,write)==
        if selected==id && d==dir && w==write {stream(initial,selected,dir,write)+bytes}
        else {stream(initial,selected,dir,write)},
    decreases bytes.len(),
{
    if bytes.len()>0 {
        let a=t.drop_last();let b=bytes.drop_last();let e=t.last();
        assert(t[initial.len()+bytes.len()-1]==e);
        assert(a.take(initial.len() as int) =~= initial);
        assert forall|i:int| 0<=i<b.len() implies {
            let x=#[trigger] a[initial.len()+i]; matches(x,id,d,w) && x.value==b[i]
                && x.offset==stream(initial,id,d,w).len()+i
        } by {assert(a[initial.len()+i]==t[initial.len()+i]);}
        batch_projection(initial,a,id,d,w,b,selected,dir,write);
        assert(a.push(e) =~= t);extend_stream(a,e,selected,dir,write);
        let before=stream(initial,selected,dir,write);
        if selected==id && d==dir && w==write {assert((before+b).push(e.value) =~= before+bytes);}
    } else {
        assert(initial =~= t);assert(stream(initial,selected,dir,write)+bytes =~= stream(initial,selected,dir,write));
    }
}
proof fn empty_batch(t:Seq<Byte>,id:usize,d:bool,w:bool)
    ensures batch(t,t,id,d,w,Seq::empty()),
{ assert(t.take(t.len() as int) =~= t); }
proof fn record(t:Seq<Byte>,initial:Seq<Byte>,id:usize,d:bool,w:bool,b:Seq<u8>,e:Byte)
    requires legal(t),step(t,e),batch(initial,t,id,d,w,b),matches(e,id,d,w),
        e.offset==stream(initial,id,d,w).len()+b.len(),
    ensures legal(t.push(e)),batch(initial,t.push(e),id,d,w,b.push(e.value)),
{
    assert(t.push(e).drop_last() =~= t);
    assert(t.push(e).take(initial.len() as int) =~= initial);
    assert forall|i:int| 0<=i<b.len()+1 implies {
        let x=#[trigger] t.push(e)[initial.len()+i]; matches(x,id,d,w) && x.value==b.push(e.value)[i]
            && x.offset==stream(initial,id,d,w).len()+i
    } by {if i<b.len() {assert(t[initial.len()+i]==t.push(e)[initial.len()+i]);}}
}

fn count(t:&Vec<Byte>,id:usize,d:bool,w:bool)->(n:usize)
    ensures n==stream(t@,id,d,w).len(),n<=t.len(),
{
    let mut i=0usize;let mut n=0usize;
    while i<t.len()
        invariant i<=t.len(),n<=i,n==stream(t@.take(i as int),id,d,w).len(),
        decreases t.len()-i,
    {
        let e=t[i];proof {cut_step(t@,i as int,id,d,w);}
        if e.id==id && e.to_service==d && e.write==w {n+=1;}
        i+=1;
    }
    proof {assert(t@.take(i as int) =~= t@);}
    n
}

/// Scan for this connection's nth committed write, independent of its value.
fn source_byte(t:&Vec<Byte>,id:usize,d:bool,offset:usize)->(value:Option<u8>)
    ensures match value {Some(b)=>offset<writes(t@,id,d).len() && b==writes(t@,id,d)[offset as int],None=>offset>=writes(t@,id,d).len()},
{
    let mut i=0usize;let mut n=0usize;
    while i<t.len()
        invariant i<=t.len(),n<=i,n<=offset,n==writes(t@.take(i as int),id,d).len(),
        decreases t.len()-i,
    {
        let e=t[i];proof {cut_step(t@,i as int,id,d,true);}
        if e.id==id && e.to_service==d && e.write {
            if n==offset {
                proof {prefix_history(t@,i as int+1,id,d,true);
                    assert(writes(t@,id,d)[offset as int]==writes(t@.take(i as int+1),id,d)[offset as int]);}
                return Some(e.value);
            }
            n+=1;
        }
        i+=1;
    }
    proof {assert(t@.take(i as int) =~= t@);}
    None
}

pub struct Relay { journal:Vec<Byte> }
impl Relay {
    pub closed spec fn history(&self)->Seq<Byte> { self.journal@ }
    pub fn new()->(r:Self) ensures r.history()==Seq::<Byte>::empty(),legal(r.history()) {
        Self{journal:Vec::new()}
    }
    /// Commit up to budget bytes from this actual write argument.
    pub fn send(&mut self,id:usize,d:bool,src:&[u8],budget:usize)->(n:usize)
        requires legal(old(self).history()),
        ensures n<=budget,n<=src.len(),legal(final(self).history()),
            batch(old(self).history(),final(self).history(),id,d,true,src@.take(n as int)),
            n==src.len() || n==budget || final(self).history().len()==usize::MAX,
    {
        let ghost start=self.journal@;let base=count(&self.journal,id,d,true);
        let mut n=0usize;
        proof {empty_batch(start,id,d,true);assert(src@.take(0) =~= Seq::empty());}
        while n<src.len() && n<budget && self.journal.len()<usize::MAX
            invariant n<=src.len(),n<=budget,legal(self.journal@),base==writes(start,id,d).len(),
                base+n==writes(self.journal@,id,d).len(),base<=start.len(),
                batch(start,self.journal@,id,d,true,src@.take(n as int)),
            decreases src.len()-n,
        {
            let e=Byte{id,to_service:d,write:true,offset:base+n,value:src[n]};
            proof {let t=self.journal@;assert(src@.take(n as int+1) =~= src@.take(n as int).push(e.value));
                record(t,start,id,d,true,src@.take(n as int),e);extend_stream(t,e,id,d,true);}
            self.journal.push(e);n+=1;
        }
        n
    }
    /// Commit up to budget bytes to this read's actual destination buffer.
    pub fn receive(&mut self,id:usize,d:bool,dst:&mut[u8],budget:usize)->(n:usize)
        requires legal(old(self).history()),
        ensures n<=budget,n<=final(dst).len(),final(dst).len()==old(dst).len(),legal(final(self).history()),
            batch(old(self).history(),final(self).history(),id,d,false,final(dst)@.take(n as int)),
            final(dst)@.skip(n as int)==old(dst)@.skip(n as int),
            n==final(dst).len() || n==budget || final(self).history().len()==usize::MAX
                || reads(final(self).history(),id,d).len()==writes(final(self).history(),id,d).len(),
    {
        let ghost start=self.journal@;let base=count(&self.journal,id,d,false);
        let mut n=0usize;
        proof {empty_batch(start,id,d,false);assert(dst@.take(0) =~= Seq::empty());assert(dst@.skip(0) =~= dst@);}
        while n<dst.len() && n<budget && self.journal.len()<usize::MAX
            invariant n<=dst.len(),n<=budget,dst.len()==old(dst).len(),legal(self.journal@),start==old(self).history(),
                base==reads(start,id,d).len(),base+n==reads(self.journal@,id,d).len(),base<=start.len(),
                batch(start,self.journal@,id,d,false,dst@.take(n as int)),dst@.skip(n as int)==old(dst)@.skip(n as int),
            decreases dst.len()-n,
        {
            let offset=base+n;
            let value=match source_byte(&self.journal,id,d,offset) {Some(x)=>x,None=>{proof {directional(self.journal@,id,d);} return n;}};
            let e=Byte{id,to_service:d,write:false,offset,value};
            proof {let t=self.journal@;record(t,start,id,d,false,dst@.take(n as int),e);extend_stream(t,e,id,d,false);}
            let ghost before=dst@;dst[n]=value;
            proof {assert(dst@.take(n as int+1) =~= before.take(n as int).push(value));
                assert(dst@.skip(n as int+1) =~= before.skip(n as int).skip(1));
                assert(old(dst)@.skip(n as int+1) =~= old(dst)@.skip(n as int).skip(1));}
            self.journal.push(e);n+=1;
        }
        n
    }
}

}
