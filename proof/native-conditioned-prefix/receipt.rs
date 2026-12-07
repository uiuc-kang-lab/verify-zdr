// The acquisition port retains admitted items on the pre-existing Watch.
pub mod native_receipt {
use super::*;
use online_prefix::{Band,Cursor,Rows,rows,width,pick,perm};
use online_law::layout;
use application_prefix::{self as ap,Word,branching::support};
use stopped_public_observer::{Cut,Rule,Watch,PublicRule,Item,Transfer,step,cut};
verus! {
#[derive(Copy,Clone,PartialEq,Eq)]
pub struct Node {pub id:usize,pub mass:u32}
pub open spec fn child(b:Band)->Node{Node{id:b.child,mass:b.width}}
pub open spec fn index(bs:Seq<Band>,x:Item<u32>)->Option<int> decreases bs.len() {
    if bs.len()==0 {None} else if bs[0].width>0 && bs[0].edge()==Some(x) {Some(0)}
    else {match index(bs.skip(1),x){None=>None,Some(j)=>Some(j+1)}}
}
pub fn lookup(bs:&[Band],x:&Item<u32>)->(found:Option<usize>)
    ensures match found {None=>index(bs@,*x).is_none(),Some(i)=>i<bs.len() &&
        index(bs@,*x)==Some(i as int) && bs@[i as int].width>0 && bs@[i as int].edge()==Some(*x)},
{
    let mut i=bs.len();let mut found:Option<usize>=None;
    while i>0 invariant i<=bs.len(),
        match found {None=>index(bs@.skip(i as int),*x).is_none(),Some(j)=>
            i<=j<bs.len() && index(bs@.skip(i as int),*x)==Some(j as int-i)
            && bs@[j as int].width>0 && bs@[j as int].edge()==Some(*x)},
        decreases i,
    {
        i-=1;let b=bs[i];assert(bs@.skip(i as int)[0]==b);
        assert(bs@.skip(i as int).skip(1) =~= bs@.skip(i as int+1));
        if b.width>0 && b.present && b.token==x.token && b.terminal==x.terminal{found=Some(i);}
    }
    assert(bs@.skip(0) =~= bs@);found
}
pub open spec fn allowed(t:&Transfer)->bool{
    t.kind<2 && t.phase<5 && t.source<5 && t.destination<5 && t.bytes.len()<65536
}
pub open spec fn pack(k:u8,p:u8,s:u8,d:u8,n:u16)->u32 {
    ((k as u32)<<25)|((p as u32)<<22)|((s as u32)<<19)|((d as u32)<<16)|(n as u32)
}
pub open spec fn atom(t:&Transfer)->u32 {pack(t.kind,t.phase,t.source,t.destination,t.bytes.len() as u16)}
pub fn encode(t:&Transfer)->(answer:Option<u32>)
    ensures answer==if allowed(t){Some(atom(t))}else{None},
{
    if t.kind>=2 || t.phase>=5 || t.source>=5 || t.destination>=5 || t.bytes.len()>=65536{return None;}
    Some(((t.kind as u32)<<25)|((t.phase as u32)<<22)|((t.source as u32)<<19)|
        ((t.destination as u32)<<16)|(t.bytes.len() as u32))
}
pub proof fn unpack(k:u8,p:u8,s:u8,d:u8,n:u16)
    requires k<2,p<5,s<5,d<5,
    ensures ({let x=pack(k,p,s,d,n);(x>>25)==k as u32 && (x>>22)&7==p as u32 &&
        (x>>19)&7==s as u32 && (x>>16)&7==d as u32 && (x&65535)==n as u32}),
{
    reveal(pack);
    assert(((((k as u32)<<25)|((p as u32)<<22)|((s as u32)<<19)|((d as u32)<<16)|(n as u32))>>25)==k as u32)
        by(bit_vector) requires k<2u8,p<5u8,s<5u8,d<5u8;
    let x=pack(k,p,s,d,n);
    assert((x>>22)&7==p as u32 && (x>>19)&7==s as u32 && (x>>16)&7==d as u32 && (x&65535)==n as u32)
        by(bit_vector) requires x==(((k as u32)<<25)|((p as u32)<<22)|((s as u32)<<19)|((d as u32)<<16)|(n as u32)),
            k<2u8,p<5u8,s<5u8,d<5u8;
}
pub proof fn faithful(a:&Transfer,b:&Transfer)
    requires allowed(a),allowed(b),
    ensures (atom(a)==atom(b))==(a.kind==b.kind && a.phase==b.phase && a.source==b.source &&
        a.destination==b.destination && a.bytes.len()==b.bytes.len()),
{
    unpack(a.kind,a.phase,a.source,a.destination,a.bytes.len() as u16);
    unpack(b.kind,b.phase,b.source,b.destination,b.bytes.len() as u16);
}
pub enum Seen {Accepted(usize),Stopped,Unsupported,OffTable}
pub fn admit<K,R:PublicRule<K,u32>>(table:&[Vec<Band>],pos:&mut Node,watch:&mut Watch<K,u32,R>,raw:&Transfer)->(result:Seen)
    ensures final(watch).key()==old(watch).key(),final(watch).policy()==old(watch).policy(),
        ({let c=old(watch).view();let n=*old(pos);let x=Item{token:atom(raw),terminal:false};
        match result {
            Seen::Accepted(j)=>!c.done() && allowed(raw) && n.id<table.len() && j<table@[n.id as int].len()
                && index(table@[n.id as int]@,x)==Some(j as int)
                && ({let b=table@[n.id as int]@[j as int];b.width>0 && b.edge()==Some(x) && *final(pos)==child(b)})
                && final(watch).view()==step(old(watch).key(),old(watch).policy(),c,x),
            _=>*final(pos)==n && final(watch).view()==c && match result {
                Seen::Stopped=>c.done(),Seen::Unsupported=>!c.done() && !allowed(raw),
                Seen::OffTable=>!c.done() && allowed(raw) && (n.id>=table.len() || index(table@[n.id as int]@,x).is_none()),_=>false},
        }}),
{
    let (_,rule,end)=watch.results();if rule||end{return Seen::Stopped;}
    let code=match encode(raw){None=>return Seen::Unsupported,Some(value)=>value};
    if pos.id>=table.len(){return Seen::OffTable;}
    let x=Item{token:code,terminal:false};
    let row=&table[pos.id];let j=match lookup(row,&x){None=>return Seen::OffTable,Some(i)=>i};
    let b=row[j];*pos=Node{id:b.child,mass:b.width};watch.observe(x);Seen::Accepted(j)
}
// For the acquired public prefix, the approved band has exactly the new conditional mass.
pub proof fn progress<K>(t:Rows,l:Law<Word<u32>>,p:Node,h:Word<u32>,s:K,r:Rule<K,u32>,d:nat,j:int,x:Item<u32>)
    requires p.mass>0,d>0,!cut(s,r,h).done(),layout(t,l,p.id as nat,p.mass as nat,h,s,r,d),
        0<=j<t[p.id as int].len(),t[p.id as int][j].edge()==Some(x),
    ensures ({let b=t[p.id as int][j];b.width==ap::whole(l,h.push(x)) &&
        layout(t,l,b.child as nat,b.width as nat,h.push(x),s,r,(d-1) as nat)}),
{
    let bs=t[p.id as int];assert(bs[j].edge()==Some(x));assert(bs[j].width==ap::cell(l,h,Some(x),ap::any()));
    prefix_cell(l,h,x);
}
proof fn prefix_cell<E>(l:Law<Word<E>>,h:Word<E>,x:Item<E>)
    ensures ap::whole(l,h.push(x))==ap::cell(l,h,Some(x),ap::any()),decreases l.len(),
{
    if l.len()>0 {
        let (word,_)=l.last();prefix_cell(l.drop_last(),h,x);
        if h.push(x).is_prefix_of(word){
            assert(word[h.len() as int]==h.push(x)[h.len() as int]);
            assert forall|i:int|0<=i<h.len() implies #[trigger]h[i]==word[i] by {assert(h[i]==h.push(x)[i]);}
        }
        if h.is_prefix_of(word) && ap::next(h,word)==Some(x){
            assert forall|i:int|0<=i<h.push(x).len() implies #[trigger]h.push(x)[i]==word[i] by {}
        }
    }
}
}
}
