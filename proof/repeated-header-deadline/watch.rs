// Environment-side streaming evaluator of the unchanged stock stopped test.
use vstd::prelude::*;
use crate::{joint::Address,stopped_cuts as cuts,stopped_reading as reading,stopped_tester as tester};
verus! {
const CAP:usize=8576; // one above the largest accepted stream
pub struct Attempt {
    addr:Address,bits:u16,k:usize,head:[u8;4],total:usize,marked:Option<usize>,stream:Ghost<Seq<u8>>,
}
pub open spec fn cap(n:nat,lim:nat)->nat{if n<lim{n}else{lim}}
impl Attempt {
    pub closed spec fn addr(&self)->Address{self.addr}
    pub closed spec fn bits(&self)->u16{self.bits}
    pub closed spec fn width(&self)->usize{self.k}
    pub closed spec fn data(&self)->Seq<u8>{self.stream@}
    pub closed spec fn marked(&self)->Option<usize>{self.marked}
    pub closed spec fn total(&self)->usize{self.total}
    pub closed spec fn valid(&self)->bool{
        &&& self.bits<8192 && self.k<=4
        &&& self.total==cap(self.data().len(),8576)
        &&& forall|i:int|0<=i<4 && 88+i<self.data().len() ==> #[trigger] self.head@[i]==self.data()[88+i]
        &&& self.marked matches Some(j) ==> j<=self.total
    }
    pub fn new(addr:Address,bits:u16,k:usize)->(v:Option<Self>)
        ensures v.is_some()==(bits<8192 && k<=4),
            v matches Some(a) ==> a.valid() && a.data()==Seq::<u8>::empty() && a.addr()==addr && a.bits()==bits
                && a.width()==k && a.marked().is_none(),
    {
        if bits>=8192 || k>4{return None;}
        let head=[0u8;4];
        Some(Attempt{addr,bits,k,head,total:0,marked:None,stream:Ghost(Seq::empty())})
    }
    pub fn push(&mut self,addr:Address,bytes:&[u8])
        requires old(self).valid(),
        ensures final(self).valid(),final(self).data()==old(self).data()+if addr==old(self).addr(){bytes@}else{Seq::empty()},
            final(self).addr()==old(self).addr(),final(self).bits()==old(self).bits(),final(self).width()==old(self).width(),
            final(self).marked()==old(self).marked(),
    {
        if addr!=self.addr{return;}
        let ghost before=self.data();
        let mut j=0usize;
        while j<4
            invariant j<=4,self.total==cap(before.len(),8576),
                forall|i:int|0<=i<j && 88+i<before.len()+bytes@.len() ==> #[trigger] self.head@[i]==(before+bytes@)[88+i],
                forall|i:int|j<=i<4 && 88+i<before.len() ==> #[trigger] self.head@[i]==before[88+i],
            decreases 4-j,
        {
            let target=88+j;
            if self.total<=target && target-self.total<bytes.len(){
                assert(self.total==before.len());
                self.head[j]=bytes[target-self.total];
            }
            assert(88+j<before.len()+bytes@.len() ==> self.head@[j as int]==(before+bytes@)[88+j]);
            j+=1;
        }
        let room=CAP-self.total;
        if bytes.len()>=room{self.total=CAP;}else{self.total+=bytes.len();}
        self.stream=Ghost(before+bytes@);
    }
    pub fn from_prefix(addr:Address,bits:u16,k:usize,prior:&[u8])->(v:Option<Self>)
        ensures v.is_some()==(bits<8192 && k<=4),
            v matches Some(a) ==> a.valid() && a.data()==prior@ && a.addr()==addr && a.bits()==bits && a.width()==k && a.marked().is_none(),
    {match Self::new(addr,bits,k){None=>None,Some(mut a)=>{a.push(addr,prior);Some(a)}}}
    /// First addressed mark wins. A late retry or a sibling cannot replace it.
    pub fn mark(&mut self,addr:Address)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).data()==old(self).data(),final(self).bits()==old(self).bits(),
            final(self).addr()==old(self).addr(),final(self).width()==old(self).width(),
            final(self).marked()==if addr==old(self).addr() && old(self).marked().is_none()
                {Some(old(self).total())}else{old(self).marked()},
    {if self.addr==addr && self.marked.is_none(){self.marked=Some(self.total);}}
    pub fn vote(&self)->(yes:bool)
        requires self.valid(),
        ensures yes==reading::vote((self.bits()>>8) as u8,self.bits() as u8,self.width() as int,
            tester::at_cut(self.data(),self.marked(),self.width() as int)),
    {
        let bits=self.bits;let k=self.k;let x=(bits>>8) as u8;let y=bits as u8;
        assert(x<32 && bits as int==256*(x as int)+y as int) by(bit_vector)
            requires bits<8192u16,x==(bits>>8) as u8,y==bits as u8;
        proof{cuts::family(x,y);}
        let end=match self.marked{Some(j)=>j,None=>return false};
        if self.total!=384+bits as usize || end<88+k{return false;}
        let ghost g=self.data().subrange(88,end as int).take(k as int);
        proof{
            assert(g =~= self.data().subrange(88,88+k as int));
            cuts::fibers(x,y,k as int,Some(g));
        }
        (k<1 || self.head[0]==0) && (k<2 || self.head[1]==0)
            && (k<3 || self.head[2]==1+x) && (k<4 || self.head[3]==y)
    }
}
/// A saturated physical mark has the identical decision to the original
/// addressed tape. Once the counter saturates all menu lengths reject.
pub proof fn recorded<S,K,T,P,U,A>(w:crate::joint::World<S,(K,T),P,U,A>,host:crate::joint::Host<P,A>,
    s:crate::comparison::St<S,P>,show:crate::online::Show<P>,v:crate::online::Trial<K,T,P,U>,b:bool,t:Attempt)
    requires t.valid(),({
        let a=crate::experiment::arm(v,b);
        let z=crate::comparison::phases(w,host,s,a);
        let p=crate::online::directed(crate::joint::host_history(z.0.1),v.address,show);
        &&& t.addr()==v.address && t.bits()<8192 && a.x==(t.bits()>>8) as u8 && a.y==t.bits() as u8 && t.width()==v.k
        &&& t.data()==crate::online::directed(crate::joint::host_history(z.1.1),v.address,show)
        &&& t.marked()==if a.mark{Some(cap(p.len(),8576) as usize)}else{None}
    }),
    ensures reading::vote((t.bits()>>8) as u8,t.bits() as u8,t.width() as int,tester::at_cut(t.data(),t.marked(),t.width() as int))
        ==crate::comparison::recorded(w,host,s,show,v,b),
{
    let a=crate::experiment::arm(v,b);let z=crate::comparison::phases(w,host,s,a);
    let p=crate::online::directed(crate::joint::host_history(z.0.1),v.address,show);
    let bits=t.bits();let x=(bits>>8) as u8;let y=bits as u8;
    assert(x<32 && 256*(x as int)+y as int==bits as int) by(bit_vector)
        requires bits<8192u16,x==(bits>>8) as u8,y==bits as u8;
    cuts::family(x,y);
    if p.len()>8576 {
        if a.mark{assert(t.total()>=8576 && t.data().len()>=8576);}
    }
}
pub struct Counter{left:u32,needed:u32}
impl Counter {
    pub closed spec fn left(&self)->u32{self.left}
    pub closed spec fn needed(&self)->u32{self.needed}
    pub fn new(rounds:u32,needed:u32)->(c:Self)
        ensures c.left()==rounds,c.needed()==needed,
    {Counter{left:rounds,needed}}
    pub fn verdict(&self)->(b:Option<bool>)
        ensures b==if self.needed()==0{Some(true)}else if self.needed()>self.left(){Some(false)}else{None},
    {if self.needed==0{Some(true)}else if self.needed>self.left{Some(false)}else{None}}
    pub fn stop(&self)->(yes:bool) ensures yes==(self.needed()==0),{self.needed==0}
    pub fn record(&mut self,a:Attempt)
        requires a.valid(),
        ensures ({
            let active=0<old(self).needed()<=old(self).left();
            let pass=reading::vote((a.bits()>>8) as u8,a.bits() as u8,a.width() as int,tester::at_cut(a.data(),a.marked(),a.width() as int));
            &&& final(self).left()==if active{old(self).left()-1}else{old(self).left() as int}
            &&& final(self).needed()==if active && pass{old(self).needed()-1}else{old(self).needed() as int}
        }),
    {if self.verdict().is_none(){self.left-=1;if a.vote(){self.needed-=1;}}}
}
}
