//! Relational pricing for any return of the deployed memcpy/memset resolvers.
use super::*;
use crate::retirement_budget as budget;
use vstd::prelude::*;
#[path="tokenizer_public_libc_table.rs"]
pub mod code;
verus! {
pub type Regs=spec_fn(nat)->u64;
pub type Access=(bool,u64,nat);
pub struct Row {pub pc:u64,pub next_pc:u64,pub regs:Regs,pub accesses:Seq<Access>}
pub struct Effect {pub regs:Regs,pub accesses:Seq<Access>}
// Evaluate the data effects of the actual instruction on its audited public
// inputs. Fixed public tuning and the reached transaction state are parameters
// of this common semantics. It cannot inspect an arm's nonpublic register file.
pub struct Loader {
    pub copy:u64,pub fill:u64,pub sp:int,pub out:int,pub rsp:spec_fn(nat)->u64,pub return_to:spec_fn(nat)->u64,
    pub effect:spec_fn(nat,nat,u64,Regs)->Effect,
    pub repeat_iterations:bool,
}
pub open spec fn keep(pc:u64,r:Regs)->Regs {
    |i:nat| if i<17 && ((code::mask(pc)>>(i as u32))&1)==1 {r(i)} else {0}
}
pub open spec fn fall(pc:u64,n:nat)->u64 decreases n {
    let q=(pc+1) as u64;
    if n==0 || code::boundary(q) {q} else {fall(q,(n-1) as nat)}
}
pub open spec fn target(pc:u64,r:Regs,iterations:bool)->u64 {
    let next=if code::repeat(pc) && iterations && r(7)>1 {pc} else {fall(pc,14)};let cf=r(12)!=0;let zf=r(13)!=0;let sf=r(14)!=0;let of=r(15)!=0;
    match code::branch(pc) {
        code::Branch::Normal=>next,code::Branch::Indirect(i)=>r(i as nat),code::Branch::JMP(t)=>t,
        code::Branch::JA(t)=>if !cf && !zf {t} else {next},code::Branch::JAE(t)=>if !cf {t} else {next},
        code::Branch::JB(t)=>if cf {t} else {next},code::Branch::JBE(t)=>if cf || zf {t} else {next},
        code::Branch::JE(t)=>if zf {t} else {next},code::Branch::JNE(t)=>if !zf {t} else {next},
        code::Branch::JG(t)=>if !zf && sf==of {t} else {next},
        code::Branch::JGE(t)=>if sf==of {t} else {next},code::Branch::JL(t)=>if sf!=of {t} else {next},
    }
}
pub open spec fn entry(l:Loader,i:nat)->u64 {if code::copying(i) {l.copy} else {l.fill}}
pub open spec fn input(l:Loader,i:nat)->Regs {
    let a=code::args(i,l.sp,l.out);
    |j:nat| match j as u64 {0=>entry(l,i),1=>a.0 as u64,2=>a.1 as u64,3=>a.2 as u64,4=>(l.rsp)(i),_=>0}
}
pub open spec fn walk(l:Loader,i:nat,k:nat,rows:Seq<Row>)->bool decreases rows.len() {
    if rows.len()==0 {false} else {
        let x=rows.first();let p=keep(x.pc,x.regs);let e=(l.effect)(i,k,x.pc,p);
        &&& code::boundary(x.pc) && (x.regs)(0)==x.pc && x.accesses==e.accesses
        &&& if code::returns(x.pc) {rows.len()==1 && x.next_pc==(l.return_to)(i)} else {
            let y=rows[1];rows.len()>1 && y.pc==x.next_pc && y.pc==target(x.pc,p,l.repeat_iterations) &&
                keep(y.pc,y.regs)==keep(y.pc,e.regs) && walk(l,i,k+1,rows.skip(1))
        }
    }
}
// Construct a shared evaluator by selecting one admissible representative of
// the masked machine state. The choice contains no cost, trace or length.
pub type Allowed<H>=spec_fn(nat,nat,u64,Regs,H)->bool;
pub type X86<H>=spec_fn(nat,nat,u64,Regs,H)->Effect;
pub open spec fn same_effect(pc:u64,public:Regs,iterations:bool,a:Effect,b:Effect)->bool {
    a.accesses==b.accesses && (!code::returns(pc) ==>
        keep(target(pc,public,iterations),a.regs)==keep(target(pc,public,iterations),b.regs))
}
// Instruction-local data dependency obligation of the native fixed-point audit:
// equal live inputs determine addresses and the successor's live outputs.
pub open spec fn audited<H>(legal:Allowed<H>,insn:X86<H>,iterations:bool)->bool {
    forall|i:nat,k:nat,pc:u64,r:Regs,s:Regs,x:H,y:H|
        code::boundary(pc) && #[trigger] legal(i,k,pc,r,x) && #[trigger] legal(i,k,pc,s,y) &&
            keep(pc,r)==keep(pc,s) ==> same_effect(pc,keep(pc,r),iterations,insn(i,k,pc,r,x),insn(i,k,pc,s,y))
}
pub open spec fn representative<H>(legal:Allowed<H>,i:nat,k:nat,pc:u64,public:Regs)->(Regs,H) {
    choose|z:(Regs,H)|legal(i,k,pc,z.0,z.1) && keep(pc,z.0)==public
}
pub open spec fn derived<H>(abi:Loader,legal:Allowed<H>,insn:X86<H>)->Loader {
    Loader{effect:|i,k,pc,public|{
        let z=representative(legal,i,k,pc,public);insn(i,k,pc,z.0,z.1)
    },..abi}
}
pub proof fn factor<H>(abi:Loader,legal:Allowed<H>,insn:X86<H>,i:nat,k:nat,pc:u64,r:Regs,x:H)
    requires audited(legal,insn,abi.repeat_iterations),code::boundary(pc),legal(i,k,pc,r,x),
    ensures same_effect(pc,keep(pc,r),abi.repeat_iterations,insn(i,k,pc,r,x),
        (derived(abi,legal,insn).effect)(i,k,pc,keep(pc,r))),
{
    let p=keep(pc,r);let ex=(r,x);
    assert(exists|z:(Regs,H)| legal(i,k,pc,z.0,z.1) && keep(pc,z.0)==p) by {
        assert(legal(i,k,pc,ex.0,ex.1) && keep(pc,ex.0)==p);
    }
    let z=representative(legal,i,k,pc,p);assert(legal(i,k,pc,z.0,z.1));
}
pub open spec fn native_walk<H>(abi:Loader,legal:Allowed<H>,insn:X86<H>,i:nat,k:nat,
    rs:Seq<Row>,hidden:Seq<H>)->bool decreases rs.len(),
{
    if rs.len()==0 || rs.len()!=hidden.len() {false} else {
        let x=rs.first();let p=keep(x.pc,x.regs);let e=insn(i,k,x.pc,x.regs,hidden.first());
        &&& code::boundary(x.pc) && (x.regs)(0)==x.pc && legal(i,k,x.pc,x.regs,hidden.first())
        &&& x.accesses==e.accesses
        &&& if code::returns(x.pc) {rs.len()==1 && x.next_pc==(abi.return_to)(i)} else {
            let y=rs[1];rs.len()>1 && y.pc==x.next_pc && y.pc==target(x.pc,p,abi.repeat_iterations)
                && y.regs==e.regs && native_walk(abi,legal,insn,i,k+1,rs.skip(1),hidden.skip(1))
        }
    }
}
pub proof fn native<H>(abi:Loader,legal:Allowed<H>,insn:X86<H>,i:nat,k:nat,rs:Seq<Row>,hidden:Seq<H>)
    requires audited(legal,insn,abi.repeat_iterations),native_walk(abi,legal,insn,i,k,rs,hidden),
    ensures walk(derived(abi,legal,insn),i,k,rs),
    decreases rs.len(),
{
    let x=rs.first();factor(abi,legal,insn,i,k,x.pc,x.regs,hidden.first());
    if !code::returns(x.pc) {native(abi,legal,insn,i,k+1,rs.skip(1),hidden.skip(1));}
}
pub open spec fn incoming(l:Loader,i:nat,rows:Seq<Row>)->bool {
    let x=rows.first();let arg=code::args(i,l.sp,l.out);
    &&& i<800 && code::copy(l.copy) && code::fill(l.fill)
    &&& 0<=arg.0 && arg.0+arg.2<=u64::MAX as int+1 && 0<=arg.1<=u64::MAX
    &&& arg.0+arg.2<=(l.rsp)(i) || (l.rsp)(i) as int+8<=arg.0
    &&& code::copying(i) ==> arg.1+arg.2<=u64::MAX as int+1 &&
        (arg.1+arg.2<=arg.0 || arg.0+arg.2<=arg.1)
    &&& rows.len()>0 && x.pc==entry(l,i) && keep(x.pc,x.regs)==keep(x.pc,input(l,i))
}
pub open spec fn starts(l:Loader,i:nat,rows:Seq<Row>)->bool {incoming(l,i,rows) && walk(l,i,0,rows)}
pub open spec fn view(r:Seq<Row>)->Seq<(u64,Seq<Access>)> {r.map(|_,x:Row|(x.pc,x.accesses))}
pub proof fn lockstep(l:Loader,i:nat,k:nat,x:Seq<Row>,y:Seq<Row>)
    requires walk(l,i,k,x),walk(l,i,k,y),x.first().pc==y.first().pc,
        keep(x.first().pc,x.first().regs)==keep(y.first().pc,y.first().regs),
    ensures view(x)==view(y),x.len()==y.len(),
    decreases x.len(),
{
    if !code::returns(x.first().pc) {lockstep(l,i,k+1,x.skip(1),y.skip(1));}
    assert(view(x) =~= seq![view(x)[0]]+view(x.skip(1)));
    assert(view(y) =~= seq![view(y)[0]]+view(y.skip(1)));
}
// A reached second call may stop without a RET. A single ordinarily
// returning reference supplies the bound and determines every observed prefix.
pub open spec fn partial(l:Loader,i:nat,k:nat,z:Seq<Row>)->bool decreases z.len() {
    if z.len()==0 {true} else {
        let x=z.first();let p=keep(x.pc,x.regs);let e=(l.effect)(i,k,x.pc,p);
        &&& code::boundary(x.pc) && (x.regs)(0)==x.pc && x.accesses==e.accesses
        &&& if code::returns(x.pc) {z.len()==1 && x.next_pc==(l.return_to)(i)} else {
            &&& x.next_pc==target(x.pc,p,l.repeat_iterations)
            &&& z.len()>1 ==> z[1].pc==x.next_pc && keep(z[1].pc,z[1].regs)==keep(z[1].pc,e.regs)
            &&& partial(l,i,k+1,z.skip(1))
        }
    }
}
pub proof fn prefix(l:Loader,i:nat,k:nat,x:Seq<Row>,z:Seq<Row>)
    requires walk(l,i,k,x),partial(l,i,k,z),z.len()>0 ==> x.first().pc==z.first().pc
        && keep(x.first().pc,x.first().regs)==keep(z.first().pc,z.first().regs),
    ensures z.len()<=x.len(),view(z)==view(x).take(z.len() as int),
        z.len()>0 && code::returns(z.last().pc) ==> z.len()==x.len(),
    decreases z.len(),
{
    if z.len()>0 {
        if !code::returns(x.first().pc) {
            prefix(l,i,k+1,x.skip(1),z.skip(1));
            if z.len()>1 {assert(z.skip(1).last()==z.last());}
            else {assert(z.last()==z.first());}
            assert(view(z.skip(1)) =~= view(z).skip(1));
            assert(view(x.skip(1)).take(z.len()-1) =~= view(x).take(z.len() as int).skip(1));
        }
        assert(z.len()<=x.len());
        assert(z[0]==z.first() && x[0]==x.first());
        assert(view(z)[0]==view(x)[0]);
        assert forall|j:int| 0<=j<z.len() implies (#[trigger] view(z)[j])==view(x)[j] by {
            if j>0 {
                assert(view(z.skip(1))[j-1]==view(z)[j]);
                assert(view(x.skip(1))[j-1]==view(x)[j]);
                assert(view(z.skip(1))[j-1]==view(x.skip(1)).take(z.len()-1)[j-1]);
            }
        }
        assert(view(z) =~= view(x).take(z.len() as int));
    } else {assert(view(z) =~= view(x).take(0));}
}
pub struct Body {pub parts:Seq<Segment>,pub calls:Seq<Seq<Row>>,pub trailer:Seq<u64>}
pub open spec fn app(q:Seq<u64>)->bool {forall|j:int| 0<=j<q.len() ==> !code::boundary(#[trigger] q[j])}
pub open spec fn physical_rows(reg:Registry,b:Capture,s:Body)->bool {
    let pc=auth::raw(reg,b);
    &&& rows(reg,b) && pc==stream(s.parts)+s.trailer && pc.len()>0 && pc.first()==START && pc.last()==RETURN
    &&& forall|j:int| 0<=j<pc.len() ==> {
        let addr=#[trigger] pc[j];(addr==START ==> j==0) && (addr==RETURN ==> j+1==pc.len())
    }
    &&& s.calls.len()==800 && s.parts.len()==800 && app(s.trailer)
    &&& app_count(s.parts)+s.trailer.len()==game::TOKENIZER_NONLIBC
    &&& forall|i:int| 0<=i<800 ==> {
        let xs=#[trigger] s.calls[i];let p=s.parts[i];
        &&& app(p.application)
        &&& p.libc==xs.map(|_,r:Row|r.pc)
    }
}
pub open spec fn observed(l:Loader,reg:Registry,b:Capture,s:Body)->bool {
    physical_rows(reg,b,s) && forall|i:int| 0<=i<800 ==> starts(l,i as nat,#[trigger] s.calls[i])
}
pub open spec fn machine<H>(abi:Loader,legal:Allowed<H>,insn:X86<H>,reg:Registry,b:Capture,s:Body,
    hidden:Seq<Seq<H>>)->bool {
    &&& physical_rows(reg,b,s) && hidden.len()==800
    &&& forall|i:int| 0<=i<800 ==> incoming(abi,i as nat,#[trigger] s.calls[i]) &&
        native_walk(abi,legal,insn,i as nat,0,s.calls[i],hidden[i])
}
pub proof fn refinement<H>(abi:Loader,legal:Allowed<H>,insn:X86<H>,reg:Registry,b:Capture,s:Body,
    hidden:Seq<Seq<H>>)
    requires audited(legal,insn,abi.repeat_iterations),machine(abi,legal,insn,reg,b,s,hidden),
    ensures observed(derived(abi,legal,insn),reg,b,s),
{
    let l=derived(abi,legal,insn);
    assert forall|i:int| 0<=i<800 implies starts(l,i as nat,#[trigger] s.calls[i]) by {
        assert(input(l,i as nat) =~= input(abi,i as nat));
        native(abi,legal,insn,i as nat,0,s.calls[i],hidden[i]);
    }
}
pub open spec fn prices(s:Body)->game::LibcCosts {|i:nat|s.calls[i as int].len()}
proof fn size(s:Body,n:nat)
    requires n<=s.parts.len(),n<=s.calls.len(),forall|i:int| 0<=i<n ==> (#[trigger] s.parts[i]).libc.len()==s.calls[i].len(),
    ensures stream(s.parts.take(n as int)).len()==app_count(s.parts.take(n as int))+game::tokenizer_libc(prices(s),n),
    decreases n,
{
    if n>0 {size(s,(n-1) as nat);let p=s.parts.take(n as int);
        assert(p.drop_last() =~= s.parts.take(n-1));assert(p.last()==s.parts[n-1]);}
}
pub proof fn paired(l:Loader,ar:Registry,a:Capture,x:Body,br:Registry,b:Capture,y:Body)
    requires observed(l,ar,a,x),observed(l,br,b,y),
    ensures local(ar,a)==game::tokenizer_total(prices(x)),
        local(br,b)==game::tokenizer_total(prices(x)),
        forall|i:int| 0<=i<800 ==> view(#[trigger] x.calls[i])==view(y.calls[i]),
{
    assert forall|i:int| 0<=i<800 implies view(#[trigger] x.calls[i])==view(y.calls[i]) by {
        lockstep(l,i as nat,0,x.calls[i],y.calls[i]);
    }
    assert forall|i:int| 0<=i<800 implies (#[trigger] x.parts[i]).libc.len()==x.calls[i].len() by {}
    assert forall|i:int| 0<=i<800 implies (#[trigger] y.parts[i]).libc.len()==x.calls[i].len() by {
        assert(view(x.calls[i]).len()==view(y.calls[i]).len());
    }
    size(x,800);
    let z=Body{calls:x.calls,..y};size(z,800);
    assert(x.parts.take(800) =~= x.parts);assert(y.parts.take(800) =~= y.parts);
    count_rows(ar,a.runs,a.client.unwrap().thread,a.client.unwrap().pcs);
    count_rows(br,b.runs,b.client.unwrap().thread,b.client.unwrap().pcs);
}
pub proof fn native_capacity<H>(abi:Loader,legal:Allowed<H>,insn:X86<H>,ar:Registry,a:Capture,x:Body,
    hx:Seq<Seq<H>>,br:Registry,b:Capture,y:Body,hy:Seq<Seq<H>>)
    requires audited(legal,insn,abi.repeat_iterations),machine(abi,legal,insn,ar,a,x,hx),machine(abi,legal,insn,br,b,y,hy),
    ensures local(ar,a)==game::tokenizer_total(prices(x)),local(ar,a)==local(br,b),
{
    refinement(abi,legal,insn,ar,a,x,hx);refinement(abi,legal,insn,br,b,y,hy);
    paired(derived(abi,legal,insn),ar,a,x,br,b,y);
}
// No shared numeric price is required as input: one accepted ordinary arm
// supplies the reference fee vector and the other arm derives its capacity.
pub proof fn grants(l:Loader,ar:Registry,a:Capture,x:Body,br:Registry,b:Capture,y:Body,
    u:Capture,v:Capture,q:nat,ka:int,kb:int)
    requires observed(l,ar,a,x),observed(l,br,b,y),
        grant::physical_prefix(a,u,ka),grant::physical_prefix(b,v,kb),rows(ar,u),rows(br,v),
        grant::funded(u,auth::raw(ar,a).len(),q),grant::funded(v,auth::raw(br,b).len(),q),
    ensures local(ar,u)==budget::allowance(q,game::tokenizer_total(prices(x))),local(ar,u)==local(br,v),
        amount(ar,u.runs,None) as int-amount(br,v.runs,None) as int==
            auth::outside(ar,u.runs,u.client.unwrap().thread,None) as int-auth::outside(br,v.runs,v.client.unwrap().thread,None) as int,
{
    paired(l,ar,a,x,br,b,y);
    count_rows(ar,a.runs,a.client.unwrap().thread,a.client.unwrap().pcs);
    count_rows(br,b.runs,b.client.unwrap().thread,b.client.unwrap().pcs);
    grant::charge(ar,u,auth::raw(ar,a).len(),q);grant::charge(br,v,auth::raw(br,b).len(),q);
}
pub proof fn adaptive(l:Loader,ar:Registry,a:Capture,x:Body,br:Registry,b:Capture,y:Body,
    aa:Seq<Capture>,bb:Seq<Capture>,host:grant::Policy,other:grant::Other,h:grant::History,fuel:nat)
    requires observed(l,ar,a,x),observed(l,br,b,y),
        grant::legal(ar,a.client.unwrap().thread,auth::raw(ar,a).len(),host,other,h,aa,fuel),
        grant::legal(br,b.client.unwrap().thread,auth::raw(br,b).len(),host,other,h,bb,fuel),
    ensures grant::actual(ar,h,aa)==grant::actual(br,h,bb),
{
    paired(l,ar,a,x,br,b,y);
    count_rows(ar,a.runs,a.client.unwrap().thread,a.client.unwrap().pcs);
    count_rows(br,b.runs,b.client.unwrap().thread,b.client.unwrap().pcs);
    grant::adaptive(ar,a.client.unwrap().thread,aa,br,b.client.unwrap().thread,bb,
        game::tokenizer_total(prices(x)),host,other,h,fuel);
}

}
