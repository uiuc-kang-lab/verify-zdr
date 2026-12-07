use vstd::prelude::*;
verus! {

// Data instructions use their machine word and the architectural PC operand
// (zero for instructions which do not read PC). Tests use only condition bits.
pub enum Op {
    Data(int, nat, nat),
    Cond(int, nat, nat),
    Call(nat, nat),
    Jump(nat),
    Ret,
}
#[verifier::reject_recursive_types(S)]
pub struct Core<S> {
    pub data: spec_fn(int,nat,S)->S,
    pub taken: spec_fn(int,S)->bool,
    pub link: spec_fn(nat,S)->S,
    pub lr: spec_fn(S)->nat,
}
pub open spec fn step<S>(op:Op, c:Core<S>, s:S)->(nat,S) {
    match op {
        Op::Data(word,arg,next)=>(next,(c.data)(word,arg,s)),
        Op::Cond(test,yes,no)=>(if (c.taken)(test,s){yes}else{no},s),
        Op::Call(dest,link)=>(dest,(c.link)(link,s)),
        Op::Jump(dest)=>(dest,s),
        Op::Ret=>((c.lr)(s),s),
    }
}
pub open spec fn translated(op:Op,f:spec_fn(nat)->nat)->Op {
    match op {
        Op::Data(w,a,n)=>Op::Data(w,a,f(n)),
        Op::Cond(t,y,n)=>Op::Cond(t,f(y),f(n)),
        // BL writes its concrete fallthrough address into the common LR.
        Op::Call(d,l)=>Op::Call(f(d),l),
        Op::Jump(d)=>Op::Jump(f(d)),
        Op::Ret=>Op::Ret,
    }
}
pub open spec fn run<S>(image:spec_fn(nat)->Op,c:Core<S>,pc:nat,s:S,n:nat)->(nat,S)
    decreases n
{
    if n==0 {(pc,s)} else {let (next,t)=step(image(pc),c,s); run(image,c,next,t,(n-1) as nat)}
}
// A reachable RET must target a fixed continuation. This includes the
// outer caller when execution stops at its return. Earlier states may loop.
pub open spec fn admitted<S>(stock:spec_fn(nat)->Op, domain:Set<nat>,
    f:spec_fn(nat)->nat,c:Core<S>,pc:nat,s:S,n:nat)->bool
    decreases n
{
    if n==0 {true} else {
        let op=stock(pc);
        let (next,t)=step(op,c,s);
        domain.contains(pc)
        && (op is Ret ==> f((c.lr)(s))==(c.lr)(s))
        && admitted(stock,domain,f,c,next,t,(n-1) as nat)
    }
}
pub proof fn transfer<S>(stock:spec_fn(nat)->Op,revised:spec_fn(nat)->Op,f:spec_fn(nat)->nat,
    c:Core<S>,domain:Set<nat>,pc:nat,s:S,n:nat)
    requires admitted(stock,domain,f,c,pc,s,n),
             forall|p:nat| domain.contains(p) ==> #[trigger] revised(f(p))==translated(stock(p),f)
    ensures ({
        let (end,t)=run(stock,c,pc,s,n);
        run(revised,c,f(pc),s,n)==(f(end),t)
    })
    decreases n
{
    if n>0 {
        let op=stock(pc);
        let (next,t)=step(op,c,s);
        match op {
            Op::Data(_,_,_)=>{}, Op::Cond(_,_,_)=>{}, Op::Call(_,_)=>{}, Op::Jump(_)=>{}, Op::Ret=>{},
        }
        assert(step(revised(f(pc)),c,s)==(f(next),t));
        transfer(stock,revised,f,c,domain,next,t,(n-1) as nat);
    }
}

// The observation can read the 32 public object bytes in a returned payload.
pub proof fn same_output<S,V>(stock:spec_fn(nat)->Op,revised:spec_fn(nat)->Op,f:spec_fn(nat)->nat,
    c:Core<S>,domain:Set<nat>,pc:nat,s:S,n:nat,ret:nat,read_output:spec_fn(S)->V,expected:V)
    requires admitted(stock,domain,f,c,pc,s,n),
        forall|p:nat| domain.contains(p) ==> #[trigger] revised(f(p))==translated(stock(p),f),
        run(stock,c,pc,s,n).0==ret, f(ret)==ret,
        read_output(run(stock,c,pc,s,n).1)==expected
    ensures run(revised,c,f(pc),s,n).0==ret,
        read_output(run(revised,c,f(pc),s,n).1)==expected
{
    transfer(stock,revised,f,c,domain,pc,s,n);
}
}
