// Each call consumes at most one new bit and emits at most one public item.
pub mod online_prefix {
use super::*;
use stopped_public_observer::{Cut,Item,Rule,Watch,PublicRule,step};
verus! {
#[derive(Copy,Clone)]
pub struct Band {pub width:u32,pub child:usize,pub token:u32,pub terminal:bool,pub present:bool}
impl Band {
    pub open spec fn edge(self)->Option<Item<u32>> {
        if self.present {Some(Item{token:self.token,terminal:self.terminal})} else {None}
    }
}
pub type Rows=Seq<Seq<Band>>;
pub open spec fn rows(table:Seq<Vec<Band>>)->Rows {table.map(|_,v:Vec<Band>|v@)}
pub open spec fn width(bs:Seq<Band>)->nat decreases bs.len() {
    if bs.len()==0 {0} else {bs[0].width as nat+width(bs.skip(1))}
}
pub open spec fn pick(bs:Seq<Band>,rank:nat)->(Option<(Band,nat)>,nat) decreases bs.len() {
    if bs.len()==0 {(None,0)} else if rank<bs[0].width {(Some((bs[0],rank)),1)}
    else {let p=pick(bs.skip(1),(rank-bs[0].width) as nat);(p.0,1+p.1)}
}
pub open spec fn perm(width:nat,rank:nat,flip:bool)->nat {
    if flip {(width-1-rank) as nat} else {rank}
}
pub fn select(bs:&[Band],rank:u32)->(out:(Option<(Band,u32)>,usize))
    ensures ({let p=pick(bs@,rank as nat);out.1==p.1 && out.1<=bs.len()
        && match out.0 {None=>p.0.is_none(), Some((b,j))=>p.0==Some((b,j as nat))}}),
{
    let mut rest=rank;
    assert(bs@.skip(0) =~= bs@);
    for i in 0..bs.len()
        invariant pick(bs@,rank as nat).0==pick(bs@.skip(i as int),rest as nat).0,
            pick(bs@,rank as nat).1==i+pick(bs@.skip(i as int),rest as nat).1,
    {
        let b=bs[i];
        assert(bs@.skip(i as int)[0]==b);
        if rest<b.width {return (Some((b,rest)),i+1);}
        rest-=b.width;
        assert(bs@.skip(i as int).skip(1) =~= bs@.skip(i as int+1));
    }
    (None,bs.len())
}
#[derive(PartialEq,Eq,Copy,Clone)]
pub enum End {Stopped,Exhausted,Horizon,Invalid}
pub struct Report {pub cut:Cut<u32>,pub end:End,pub queries:nat,pub probes:nat}
pub open spec fn halt(c:Cut<u32>,end:End)->Report {Report{cut:c,end,queries:0,probes:0}}
pub open spec fn charged(r:Report,n:nat)->Report {
    Report{cut:r.cut,end:r.end,queries:r.queries+1,probes:r.probes+n}
}
pub open spec fn walk<K>(t:Rows,id:nat,w:nat,j:nat,bits:Seq<bool>,s:K,rule:Rule<K,u32>,c:Cut<u32>)->Report
    decreases bits.len(),
{
    if c.done() {halt(c,End::Stopped)} else if bits.len()==0 {halt(c,End::Horizon)}
    else if id>=t.len() || j>=w {halt(c,End::Invalid)}
    else {let p=pick(t[id as int],perm(w,j,bits[0])); match p.0 {
        None=>charged(halt(c,End::Invalid),p.1),
        Some((b,k))=>match b.edge() {
            None=>charged(halt(c,End::Exhausted),p.1),
            Some(x)=>charged(walk(t,b.child as nat,b.width as nat,k,bits.skip(1),s,rule,step(s,rule,c,x)),p.1),
        }
    }}
}
// A caller can provide one bit at a time and carry this state into its next call.
pub struct Cursor {pub id:usize,pub width:u32,pub rank:u32}
pub enum Turn { Item(Item<u32>), End(End) }
impl Cursor {
    pub fn ready(&self,node_count:usize)->(ok:bool)
        ensures ok==(self.id<node_count && self.rank<self.width),
    { self.id<node_count && self.rank<self.width }
    pub fn advance(&mut self,table:&[Vec<Band>],flip:bool)->(out:(Turn,usize))
        requires old(self).id<table.len(),old(self).rank<old(self).width,
        ensures ({let p=pick(table@[old(self).id as int]@,perm(old(self).width as nat,old(self).rank as nat,flip));
            &&& out.1==p.1 && out.1<=table@[old(self).id as int].len()
            &&& match p.0 {
                None=>out.0==Turn::End(End::Invalid),
                Some((b,k))=>match b.edge(){None=>out.0==Turn::End(End::Exhausted),
                    Some(x)=>out.0==Turn::Item(x) && final(self).id==b.child &&
                        final(self).width==b.width && final(self).rank==k}
            }}),
    {
        let j=if flip{self.width-1-self.rank}else{self.rank};
        let (selected,n)=select(&table[self.id],j);
        let (b,k)=match selected {None=>return (Turn::End(End::Invalid),n),Some(v)=>v};
        if !b.present{return (Turn::End(End::Exhausted),n);}
        self.id=b.child;self.width=b.width;self.rank=k;
        (Turn::Item(Item{token:b.token,terminal:b.terminal}),n)
    }
}
pub struct Counts {pub end:End,pub queries:usize,pub probes:u64}
pub fn run<K,R:PublicRule<K,u32>>(table:&[Vec<Band>],bound:u32,start_id:usize,start_width:u32,start_rank:u32,
    bits:&[bool],watch:&mut Watch<K,u32,R>)->(result:Counts)
    requires bits.len()<=u32::MAX, forall|i:int|0<=i<table.len() ==> (#[trigger] table@[i]).len()<=bound,
    ensures ({let r=walk(rows(table@),start_id as nat,start_width as nat,start_rank as nat,bits@,old(watch).key(),old(watch).policy(),old(watch).view());
        &&& result.end==r.end && final(watch).view()==r.cut
        &&& result.queries==r.queries && result.probes==r.probes && result.queries<=bits.len()
        &&& result.probes<=result.queries*(bound as nat)
        &&& final(watch).key()==old(watch).key() && final(watch).policy()==old(watch).policy()}),
{
    let mut cursor=Cursor{id:start_id,width:start_width,rank:start_rank};
    let ghost t=rows(table@);
    let ghost s=watch.key();let ghost rule=watch.policy();
    let ghost goal=walk(t,cursor.id as nat,cursor.width as nat,cursor.rank as nat,bits@,s,rule,watch.view());
    let mut i:usize=0;let mut probes:u64=0;
    assert(bits@.skip(0) =~= bits@);
    loop invariant
        i<=bits.len()<=u32::MAX,probes<=i*(bound as nat),
        goal==walk(rows(table@),start_id as nat,start_width as nat,start_rank as nat,bits@,old(watch).key(),old(watch).policy(),old(watch).view()),
        s==old(watch).key(),rule==old(watch).policy(),
        t==rows(table@),s==watch.key() && rule==watch.policy(),
        forall|k:int|0<=k<table.len() ==> (#[trigger]table@[k]).len()<=bound,
        ({let rem=walk(t,cursor.id as nat,cursor.width as nat,cursor.rank as nat,bits@.skip(i as int),s,rule,watch.view());
          goal.cut==rem.cut && goal.end==rem.end && goal.queries==i+rem.queries && goal.probes==probes+rem.probes}),
        decreases bits.len()-i,
    {
        let (_,stop,terminal)=watch.results();
        let ghost tail=bits@.skip(i as int);
        let ghost before=watch.view();
        if stop || terminal {return Counts{end:End::Stopped,queries:i,probes};}
        if i==bits.len(){return Counts{end:End::Horizon,queries:i,probes};}
        if !cursor.ready(table.len()){return Counts{end:End::Invalid,queries:i,probes};}
        let flip=bits[i];assert(tail[0]==flip);
        let ghost node=cursor.id;
        let (turn,checks)=cursor.advance(table,flip);
        assert(t[node as int]==table@[node as int]@);
        assert(probes+checks<=(i+1)*(bound as nat)) by(nonlinear_arith)
            requires probes<=i*(bound as nat),checks<=bound;
        assert((i+1)*(bound as nat)<=u64::MAX) by(nonlinear_arith)
            requires i+1<=u32::MAX,bound<=u32::MAX;
        i+=1;probes+=checks as u64;
        match turn {
            Turn::End(end)=>return Counts{end,queries:i,probes},
            Turn::Item(x)=>watch.observe(x),
        }
        assert(bits@.skip(i as int) =~= tail.skip(1));
    }
}
// The fixed-width source yields exactly q full copies of every root rank. Its final
// incomplete block is an explicit entropy rejection, before any public event.
pub fn initial(sample:u32,total:u32)->(r:Option<u32>)
    ensures total==0 ==> r.is_none(),
        total>0 ==> r==(if (sample as nat)<(0x100000000nat/(total as nat))*(total as nat)
            {Some((sample%total) as u32)}else{None}),
{
    if total==0 {return None;}
    let n=total as u64;let q=0x100000000u64/n;
    proof{vstd::arithmetic::div_mod::lemma_fundamental_div_mod(0x100000000int,n as int);}
    if (sample as u64)<q*n {Some(sample%total)} else {None}
}
pub struct StopAt {pub depth:usize,pub token:u32}
pub struct Last;
impl PublicRule<StopAt,u32> for Last {
    open spec fn test(&self,s:StopAt,h:Seq<Item<u32>>)->bool{
        h.len()>=s.depth || (h.len()>0 && h.last().token==s.token)
    }
    fn decide(&self,s:&StopAt,h:&[Item<u32>])->(r:bool){
        if h.len()>=s.depth{return true;}
        if h.len()==0{return false;}
        h[h.len()-1].token==s.token
    }
}
}
}
