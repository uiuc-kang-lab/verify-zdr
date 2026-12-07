//! Charge an adaptive, stoppable packet receiver to the one-use stock game.
use super::{after,Notice,Receiver,Route};
use confined_boundary::{effects::{self,Io},noise_nk::Primitives};
use roster::{blocks,duplex,selected,traffic,wire_source};
use vstd::prelude::*;

verus! {
pub trait Host:Sized{
    spec fn choice(&self)->Option<Notice>;
    spec fn successor(&self,n:Notice,bytes:Option<Seq<u8>>)->Self;
    spec fn accepts(&self)->bool;
    fn next(&self)->(n:Option<Notice>) ensures n==self.choice();
    fn deliver(&mut self,n:Notice,bytes:Option<Vec<u8>>)
        ensures *final(self)==old(self).successor(n,match bytes{Some(v)=>Some(v@),None=>None});
    fn vote(&self)->(v:bool) ensures v==self.accepts();
}

pub open spec fn outcome(route:Route,f:duplex::Frame,pos:usize,n:Notice)->(usize,Option<Seq<u8>>){
    let end=after(route,pos,n);
    match f{
        Some(w) if w.len()==61474 && end>pos=>(end,Some(w.subrange(pos as int,end as int))),
        _=>(pos,None),
    }
}
pub open spec fn walk<H:Host>(h:H,route:Route,f:duplex::Frame,pos:usize,fuel:nat)->bool decreases fuel{
    if fuel==0{h.accepts()}else{match h.choice(){
        None=>h.accepts(),Some(n)=>{
            let (end,bytes)=outcome(route,f,pos,n);
            walk(h.successor(n,bytes),route,f,end,(fuel-1) as nat)
        },
    }}
}
pub fn drive<I:Io,H:Host>(r:&mut Receiver<I>,h:&mut H,budget:usize)->(v:bool)
    requires old(r).valid(),
    ensures v==walk(*old(h),old(r).route(),Some(old(r).wire()),old(r).offset(),budget as nat),
        v==final(h).accepts(),final(r).valid(),final(r).wire()==old(r).wire(),final(r).stream()==old(r).stream(),
{
    let mut fuel=budget;
    let ghost result=walk(*h,r.route(),Some(r.wire()),r.offset(),fuel as nat);
    while fuel>0
        invariant r.valid(),r.wire()==old(r).wire(),r.route()==old(r).route(),r.stream()==old(r).stream(),
            result==walk(*old(h),old(r).route(),Some(old(r).wire()),old(r).offset(),budget as nat),
            result==walk(*h,r.route(),Some(r.wire()),r.offset(),fuel as nat),
        decreases fuel,
    {
        let Some(n)=h.next() else{return h.vote();};
        let ghost pos=r.offset();
        let payload=r.packet(n.0,n.1,n.2);
        proof{assert(outcome(r.route(),Some(r.wire()),pos,n)==(r.offset(),match payload{Some(v)=>Some(v@),None=>None}));}
        h.deliver(n,payload);fuel-=1;
    }
    h.vote()
}
pub type Context<H>=(H,Route,nat);
pub open spec fn test<H:Host>()->spec_fn(Context<H>,duplex::Frame)->bool{
    |c:Context<H>,f:duplex::Frame|walk(c.0,c.1,f,0,c.2)
}
pub proof fn bound<H:Host>(rows:traffic::Local<selected::Row<Context<H>>>,keys:duplex::Keys)
    requires forall|i:int|0<=i<rows.len() ==> match #[trigger] rows[i].0.1{Some(s)=>s.valid(),None=>true},
    ensures ({
        let v=selected::test(test::<H>());let a=selected::ask::<Context<H>>(true);let b=selected::ask::<Context<H>>(false);
        let h=duplex::horizon();
        let original=traffic::real(rows,keys,a,v,h,false);let fixed=traffic::real(rows,keys,b,v,h,false);
        let ref_a=traffic::ideal(rows,keys,a,v,h,false);let ref_b=traffic::ideal(rows,keys,b,v,h,false);
        &&& ref_a==ref_b && traffic::dist(original,fixed)<=traffic::dist(original,ref_a)+traffic::dist(fixed,ref_b)
    }),
{selected::selected(rows,keys,test::<H>());}

// Match the game frame to the frozen bytes returned by the qualified reserve.
pub proof fn reserved_game<P:Primitives,I:Io>(r:Receiver<I>,s:selected::Send,key:Seq<u8>,table:blocks::Table)
    requires r.valid(),s.valid(),!s.known(),s.alternate()==super::super::super::operand(),
        r.wire()==effects::frame(P::seal_model(key,0,seq![],s.alternate())),
        P::seal_model(key,0,seq![],s.alternate())==wire_source::seal(key,s.alternate()),
        forall|c:u32| (#[trigger] table(0,c))@==blocks::real_block(key,0,c),
    ensures duplex::frame(Some(s),false,table)==Some(r.wire()),
{duplex::issued_frame(s,false,table,key);}
}
