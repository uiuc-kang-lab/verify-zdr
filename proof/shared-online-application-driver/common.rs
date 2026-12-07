// A provisioned sampler has no hidden arm, source state or final test argument.
pub mod common_driver {
use super::*;
use online_prefix::{Band,Counts,Rows,walk};
use online_law::{count,layout,score};
use stopped_public_observer::{Cut,Rule,Watch,PublicRule,cut};
use application_prefix::{self as ap,Word,TestCut};
use stopped_public_law::yes;
verus! {
pub const WORDS:u64 = 0x100000000u64;
pub struct Driver { pub levels:Vec<Vec<Band>>, pub bound:u32, pub total:u32 }

impl Driver {
    pub open spec fn shape(&self)->bool {
        forall|i:int| 0<=i<self.levels.len() ==> (#[trigger] self.levels@[i]).len()<=self.bound
    }
    pub open spec fn table(&self)->Rows { online_prefix::rows(self.levels@) }
    /// Keep the public observation made before this call even if the rank is rejected.
    pub fn observe<P,R:PublicRule<(),u32>>(&self, prefix:Vec<P>, draw:u32, bits:&[bool], rule:R)
      ->(out:(Vec<P>,Option<(Watch<(),u32,R>,Counts)>))
      requires self.shape(), bits.len()<=u32::MAX,
      ensures out.0==prefix, ({
         let root=online_entropy::rank(WORDS as nat,self.total as nat,draw as nat);
         match root {None=>out.1.is_none(),Some(j)=>{
             let r=|s:(),h:Word<u32>|rule.test(s,h);
             let p=walk(self.table(),0,self.total as nat,j,bits@,(),r,cut((),r,Seq::empty()));
             &&& out.1.is_some()
             &&& ({let (w,c)=out.1.unwrap();w.view()==p.cut && c.end==p.end
                   && c.queries==p.queries && c.probes==p.probes
                   && c.queries<=bits.len() && c.probes<=c.queries*(self.bound as nat)})
         }}
      }),
    {
        let out=online_entropy::sample_and_run(&self.levels,self.bound,self.total,draw,bits,(),rule);
        (prefix,out)
    }
}
pub open spec fn returned(t:Rows, mass:nat,bits:Seq<bool>,r:Rule<(),u32>,f:TestCut<u32>,missing:bool)->nat {
    count(WORDS as nat, |x:nat| match online_entropy::rank(WORDS as nat,mass,x) {
        Some(j)=>score(walk(t,0,mass,j,bits,(),r,cut((),r,Seq::empty())),f),
        None=>if missing {1nat} else {0nat},
    })
}
pub proof fn append(l:Law<Word<u32>>,r:Law<Word<u32>>,f:spec_fn(Word<u32>)->bool)
    ensures weight(l+r)==weight(l)+weight(r),yes(l+r,f)==yes(l,f)+yes(r,f),decreases r.len(),
{
    if r.len()==0 { assert(l+r =~= l); }
    else {
        assert((l+r).drop_last() =~= l+r.drop_last()); assert((l+r).last()==r.last());
        append(l,r.drop_last(),f);
    }
}
/// A released table can use a common small integral scaling, even when the
/// unscaled packet populations have many more tickets than a 32-bit initializer.
pub open spec fn supported(t:Rows,base:Law<Word<u32>>,l:Law<Word<u32>>,r:Law<Word<u32>>,
                          rule:Rule<(),u32>,bits:Seq<bool>)->bool {
    let s=Seq::empty();let mass=weight(base);
    &&& 0<mass<=u32::MAX as nat
    &&& layout(t,base,0,mass,s,(),rule,bits.len())
    &&& ap::branching::enough(base,s,bits.len())
    &&& ap::branching::shared_next(base,l+r,(),rule,s,branching_root::longest(base)+1)
}
pub proof fn mixture(t:Rows,base:Law<Word<u32>>,l:Law<Word<u32>>,r:Law<Word<u32>>,
                     rule:Rule<(),u32>,bits:Seq<bool>,f:TestCut<u32>,missing:bool)
    requires weight(l)==weight(r)>0,supported(t,base,l,r,rule,bits),
    ensures ({
        let mass=weight(base); let w=weight(l);let n=WORDS as nat;
        let vote=|x:Word<u32>|f(cut((),rule,x));
        let z=yes(base,vote);let joined=yes(l,vote)+yes(r,vote);
        &&& (2*w)*z==mass*joined
        &&& returned(t,mass,bits,rule,f,missing)==(n/mass)*z+(n%mass)*(if missing {1nat}else{0nat})
    }),
{
    let vote=|x:Word<u32>|f(cut((),rule,x));
    append(l,r,vote);
    branching_root::normalize(base,l+r,(),rule,f);
    ap::root_votes(base,vote);ap::root_votes(l+r,vote);
    assert(ap::left_vote(base,(),rule,Seq::empty(),f)==yes(base,vote));
    assert(ap::left_vote(l+r,(),rule,Seq::empty(),f)==yes(l+r,vote));
    assert(weight(l+r)*yes(base,vote)==weight(base)*yes(l+r,vote));
    assert(weight(l+r)==2*weight(l));
    assert(yes(l+r,vote)==yes(l,vote)+yes(r,vote));
    online_entropy::fixed_word(t,base,(),rule,bits,f,missing);
    let z=yes(base,vote);let n=WORDS as nat;let mass=weight(base);let m=if missing{1nat}else{0nat};
    let run=|j:nat|score(walk(t,0,mass,j,bits,(),rule,cut((),rule,Seq::empty())),f);
    let out=|x:nat|match online_entropy::rank(n,mass,x){Some(j)=>run(j),None=>m};
    assert(count(n,out)==(n/mass)*z+(n%mass)*m);
    let inline=|x:nat|match online_entropy::rank(n,mass,x){
        Some(j)=>score(walk(t,0,mass,j,bits,(),rule,cut((),rule,Seq::empty())),f),
        None=>if missing{1nat}else{0nat}};
    assert(inline =~= out);
    assert(returned(t,mass,bits,rule,f,missing)==count(n,inline));
}
pub struct Install {pub t:Rows,pub base:Law<Word<u32>>}
pub open spec fn realizes(c:Install,pair:(Law<Word<u32>>,Law<Word<u32>>),rule:Rule<(),u32>,
                          bits:Seq<bool>,f:TestCut<u32>,missing:bool)->bool {
    let v=|x:Word<u32>|f(cut((),rule,x)); let mass=weight(c.base); let n=WORDS as nat;
    &&& 2*weight(pair.0)*yes(c.base,v)==mass*(yes(pair.0,v)+yes(pair.1,v))
    &&& returned(c.t,mass,bits,rule,f,missing)==(n/mass)*yes(c.base,v)+(n%mass)*(if missing {1nat}else{0nat})
}
/// The compiler is a function of public provisioning only. For a fixed public
/// choice, the same law and bit-selection program must serve all admitted cases.
pub proof fn uniform<P,H>(public:P,compiler:spec_fn(P)->Install,
             cases:spec_fn(H)->(Law<Word<u32>>,Law<Word<u32>>), supported_case:spec_fn(H)->bool,
             rule:Rule<(),u32>,bits:Seq<bool>)
    requires forall|h:H| #[trigger]supported_case(h) ==> {
        let (l,r)=cases(h);let c=compiler(public);
        &&& weight(l)==weight(r)>0 && supported(c.t,c.base,l,r,rule,bits)},
    ensures forall|h:H,f:TestCut<u32>,missing:bool| supported_case(h) ==>
        #[trigger]realizes(compiler(public),cases(h),rule,bits,f,missing),
{
    assert forall|h:H,f:TestCut<u32>,missing:bool| supported_case(h) implies
        #[trigger]realizes(compiler(public),cases(h),rule,bits,f,missing) by {
        let (l,r)=cases(h);let c=compiler(public);
        mixture(c.t,c.base,l,r,rule,bits,f,missing);
    }
}
}
}
