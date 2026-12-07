pub mod enrollment {
use super::*;
use application_prefix::Word;
use common_driver::Driver;
use generated_commit::{Setup, Start};
use literal_decoder::{Book, LiteralRule, Outcome};
use literal_observation::Full;
use stopped_public_observer::{Item,Transfer,cut};
use observer::Route;
use ring_driver::Gate;
verus! {

// A single value holds the admitted representative. It never retains the raw draw.
// The setup can be installed before the public first flight or any future read.
pub struct Ticket<'a> { table:&'a Driver, value:u32 }
impl<'a> Ticket<'a> {
    pub closed spec fn plan(&self)->Driver { *self.table }
    pub closed spec fn rank(&self)->u32 { self.value }
    pub open spec fn accepted(&self)->bool {
        self.plan().total>0 && online_entropy::rank(common_driver::WORDS as nat,self.plan().total as nat,
                                                    self.rank() as nat)==Some(self.rank() as nat)
    }
    pub fn new(table:&'a Driver,draw:u128)->(t:Self)
        ensures t.plan()==*table,
            table.total>0 ==> t.accepted() && t.rank() as nat==draw as nat%table.total as nat,
            table.total==0 ==> !t.accepted() && t.rank()==0,
    {
        let value=if table.total==0 {0} else {total_rank::rank(draw,table.total)};
        Self{table,value}
    }
    pub fn prepare(&self,s:[u8;32],e:[u8;32],binding:[u8;32],route:Route,dest:u8)->(cfg:Setup<'a>)
        requires !route.to_service,dest==1 || dest==3, self.plan().total>0 ==> self.accepted(),
        ensures cfg.ready(),cfg.context()==(route,dest,self.plan()),cfg.ticket()==self.rank(),
            cfg.admitted()==(self.plan().total>0),
            forall|f:Seq<u8>|#[trigger] cfg.wire(f)==(s@,e@,binding@,f),
    {
        Setup::new(self.table,s,e,binding,route,dest,self.value)
    }
    // Uses the original byte-bearing observer and its exact cutoff on the supplied history.
    pub fn observe<R:LiteralRule>(&self,book:&Book,prior:&[Item<Transfer>],rule:&R,bits:&[bool])->(o:Outcome)
        requires self.plan().shape(),bits.len()<=u32::MAX, self.plan().total>0 ==> self.accepted(),
        ensures ({let d=self.plan();let r=|_:(),h:Word<Full>|rule.test(h);
            let base=cut((),r,literal_observation::raw(prior@));let fill=literal_decoder::compiled(book);
            let coarse=literal_observation::coarse(fill,r,base);
            if d.total==0 {o matches Outcome::Rejected(p) && literal_observation::raw(p@)==literal_observation::raw(prior@)}
            else {let path=online_prefix::walk(d.table(),0,d.total as nat,self.rank() as nat,bits@,(),coarse,
                                                cut((),coarse,Seq::empty()));
                o matches Outcome::Answer(data,end) && end==path.end &&
                  data.state()==literal_observation::replay(fill,r,base,path.cut.seen)}
        }),
    {
        literal_decoder::observe(self.table,book,prior,rule,self.value,bits)
    }
}
// Install both live capabilities before either the protected/public first flight or future feedback.
pub fn install<'a>(table:&'a Driver,draw:u128,s:[u8;32],e:[u8;32],b:[u8;32],route:Route,dest:u8)
    ->(pair:(Ticket<'a>,Setup<'a>))
    requires !route.to_service,dest==1 || dest==3,
    ensures ({let (t,cfg)=pair;
        &&& t.plan()==*table && cfg.ready() && cfg.context()==(route,dest,*table)
        &&& forall|first:Seq<u8>|#[trigger] cfg.wire(first)==(s@,e@,b@,first)
        &&& cfg.ticket()==t.rank() && cfg.admitted()==(table.total>0)
        &&& table.total>0 ==> t.accepted() && t.rank() as nat==draw as nat%table.total as nat
        &&& table.total==0 ==> !t.accepted() && t.rank()==0
    }),
{
    let ticket=Ticket::new(table,draw);
    let setup=ticket.prepare(s,e,b,route,dest);
    (ticket,setup)
}
// When the setup is ready, positive mass removes only rank refusal.
// The original gate, Noise rejection and full generated return stay in the same order.
pub fn receive<'a,P:noise_nk::Primitives,G:Gate>(cfg:Setup<'a>,p:&mut P,g:&G,first:&[u8])->(out:Start<'a>)
    requires cfg.ready(), cfg.admitted()==(cfg.context().2.total>0),
        cfg.context().2.total>0 ==> online_entropy::rank(common_driver::WORDS as nat,cfg.context().2.total as nat,
                            cfg.ticket() as nat)==Some(cfg.ticket() as nat),
    ensures ({let (s,e,b,f)=cfg.wire(first@);let made=generated_flight::make::<P>(s,e,b,f);
        let mass=cfg.context().2.total;
        &&& (out is Stopped)==g.state().done()
        &&& (out is NoFlight)==(!g.state().done() && made.is_none())
        &&& (out is NoRank)==(!g.state().done() && made.is_some() && mass==0)
        &&& (out is Live)==(!g.state().done() && made.is_some() && mass>0)
        &&& out matches Start::Live(w) ==> w.wire()==generated_flight::framed(made.unwrap()) &&
            w.offset()==0 && (w.owner(),w.destination(),w.plan())==cfg.context() &&
            w.location()==(0usize,mass,cfg.ticket())
    }),
{
    cfg.receive(p,g,first)
}

// Covers any joint test whose continuation sees the common rank and fixed side inputs only.
pub proof fn one_draw(t:nat,joint:spec_fn(nat)->bool)
    requires 0<t<=u32::MAX,
    ensures ({let n=total_rank::space();let j=n%t;let f=|k:nat|if joint(k){1nat}else{0nat};
        let actual=online_law::count(n,|x:nat|f(x%t));let uniform=online_law::count(t,f);
        &&& actual==(n/t)*uniform+online_law::count(j,f)
        &&& -(j*(t-j))<=t*actual-n*uniform<=j*(t-j)
        &&& 0x4000000000000000000000000nat*j*(t-j)<t*n
    }),
{
    let f=|k:nat|if joint(k){1nat}else{0nat};
    total_rank::residues(total_rank::space(),t,f);
    total_rank::uniform_limit(t);
}
}
}
