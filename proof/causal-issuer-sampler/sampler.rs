// Executable public lookup and inverse-CDF sampling, plus its exact typed view.
pub mod public_issuer_sampler {
use super::*;
use issuance_coupling::{self as ic,Log};
use issuance_refinement::{self as ir,Return,SetupPrefix};
use multi_context::Request;
use public_context::{Claim,Issuer,Mode,PublicHistory};
verus! {

pub enum Response { Denied, Missing, Malformed, Evidence(Vec<u8>) }
impl Response {
    pub open spec fn value(&self)->Return {
        match self { Self::Denied=>Return::Denied, Self::Missing=>Return::Missing,
            Self::Malformed=>Return::Malformed, Self::Evidence(v)=>Return::Evidence(v@) }
    }
    fn copy(&self)->(r:Self) ensures r.value()==self.value() {
        match self {Self::Denied=>Self::Denied, Self::Missing=>Self::Missing, Self::Malformed=>Self::Malformed,
            Self::Evidence(v)=>{let mut out=Vec::new();out.extend_from_slice(v.as_slice());assert(out@ =~= v@);Self::Evidence(out)}}
    }
}
pub struct Event {pub claim:Claim,pub result:Response}
pub struct Band {pub tickets:u16,pub result:Response}
pub struct Row {pub prefix:Vec<Event>,pub claim:Claim,pub bands:Vec<Band>}
pub struct Table {pub rows:Vec<Row>}
pub open spec fn log(events:Seq<Event>)->Log {
    events.map(|_:int,e:Event|(e.claim,e.result.value()))
}

fn equal_bytes(x:&[u8],y:&[u8])->(b:bool) ensures b==(x@==y@) {
    if x.len()!=y.len(){return false;}
    for i in 0..x.len() invariant x.len()==y.len(),forall|j:int|0<=j<i ==> x@[j]==y@[j] {
        if x[i]!=y[i]{return false;}
    }
    assert(x@ =~= y@);true
}
fn digest(x:&[u8;32],y:&[u8;32])->(b:bool) ensures b==(*x==*y) {
    let b=confined_boundary::same_digest(x,y);if b {assert(*x =~= *y);} b
}
fn same_claim(a:&Claim,b:&Claim)->(ok:bool) ensures ok==(*a==*b) {
    if a.context!=b.context || a.request!=b.request || a.response!=b.response
        || !digest(&a.challenge,&b.challenge) || !digest(&a.key,&b.key) || !digest(&a.binding,&b.binding) {return false;}
    for i in 0..4usize invariant forall|j:int|0<=j<i ==> a.deployment@[j]==b.deployment@[j] {
        if !digest(&a.deployment[i],&b.deployment[i]){return false;}
    }
    assert(a.deployment =~= b.deployment);true
}
fn same_result(a:&Response,b:&Response)->(ok:bool) ensures ok==(a.value()==b.value()) {
    match (a,b) {
        (Response::Denied,Response::Denied)|(Response::Malformed,Response::Malformed)|(Response::Missing,Response::Missing)=>true,
        (Response::Evidence(x),Response::Evidence(y))=>equal_bytes(x,y),
        _=>false,
    }
}
fn same_log(a:&[Event],b:&[Event])->(same:bool) ensures same==(log(a@)==log(b@)) {
    assert(log(a@).len()==a.len() && log(b@).len()==b.len());
    if a.len()!=b.len(){return false;}
    for i in 0..a.len() invariant a.len()==b.len(),
        forall|j:int|0<=j<i ==> #[trigger]log(a@)[j]==log(b@)[j] {
        let x=&a[i];let y=&b[i];
        assert(log(a@)[i as int]==(x.claim,x.result.value()) && log(b@)[i as int]==(y.claim,y.result.value()));
        if !same_claim(&x.claim,&y.claim) || !same_result(&x.result,&y.result){return false;}
    }
    assert(log(a@) =~= log(b@));true
}
pub open spec fn fits(r:Row,h:Log,q:Option<Claim>)->bool {
    log(r.prefix@)==h && (q.is_none() || q==Some(r.claim))
}
pub open spec fn index(rows:Seq<Row>,h:Log,q:Option<Claim>)->Option<int> decreases rows.len() {
    if rows.len()==0 {None} else if fits(rows.last(),h,q) {Some(rows.len() as int-1)}
    else {index(rows.drop_last(),h,q)}
}
pub open spec fn option_view(q:Option<&Claim>)->Option<Claim> { match q {None=>None,Some(c)=>Some(*c)} }
impl Table {
    fn lookup(&self,h:&[Event],q:Option<&Claim>)->(out:Option<&Row>)
        ensures (match index(self.rows@,log(h@),option_view(q)) {
            None=>out.is_none(),Some(i)=>0<=i<self.rows.len() && out==Some(&self.rows@[i]) }),
    {
        let mut selected:Option<usize>=None;
        for i in 0..self.rows.len()
            invariant match selected {None=>index(self.rows@.take(i as int),log(h@),option_view(q)).is_none(),
                Some(j)=>j<i && index(self.rows@.take(i as int),log(h@),option_view(q))==Some(j as int) },
        {
            let r=&self.rows[i];
            assert(self.rows@.take(i as int+1).drop_last() =~= self.rows@.take(i as int));
            assert(self.rows@.take(i as int+1).last()==*r);
            if same_log(&r.prefix,h) && match q {None=>true,Some(c)=>same_claim(&r.claim,c)} {selected=Some(i);}
        }
        assert(self.rows@.take(self.rows.len() as int) =~= self.rows@);
        match selected {None=>None,Some(i)=>Some(&self.rows[i])}
    }
    pub open spec fn policy(&self,h:Log)->Option<Claim> {
        match index(self.rows@,h,None) {None=>None,Some(i)=>Some(self.rows@[i].claim)}
    }
    pub fn next(&self,h:&[Event])->(out:Option<Claim>) ensures out==self.policy(log(h@)) {
        match self.lookup(h,None){None=>None,Some(row)=>Some(row.claim)}
    }
    pub open spec fn bands(&self,h:Log,c:Claim)->Seq<Band> {
        match index(self.rows@,h,Some(c)) {None=>Seq::empty(),Some(i)=>self.rows@[i].bands@}
    }
    pub fn draw(&self,h:&[Event],c:&Claim,ticket:u8)->(out:Response)
        ensures out.value()==pick(self.bands(log(h@),*c),ticket as nat),
    {
        match self.lookup(h,Some(c)) {Some(r)=>select(&r.bands,ticket),None=>Response::Missing}
    }
}

// Weights consume adjacent integer intervals, starting at zero. Unallocated
// tickets have the explicit Missing result. Weights beyond the byte alphabet
// have no tickets, as in the executable subtraction loop.
pub open spec fn pick(bs:Seq<Band>,j:nat)->Return decreases bs.len() {
    if bs.len()==0 {Return::Missing} else if j<bs[0].tickets {bs[0].result.value()}
    else {pick(bs.skip(1),(j-bs[0].tickets) as nat)}
}
fn select(bands:&[Band],ticket:u8)->(v:Response)
    ensures v.value()==pick(bands@,ticket as nat),
{
    let mut rank=ticket as u16;
    assert(bands@.skip(0) =~= bands@);
    for i in 0..bands.len()
        invariant pick(bands@,ticket as nat)==pick(bands@.skip(i as int),rank as nat),
    {
        let b=&bands[i];
        assert(bands@.skip(i as int)[0]==*b);
        assert(bands@.skip(i as int).skip(1) =~= bands@.skip(i as int+1));
        if rank<b.tickets {return b.result.copy();}
        rank-=b.tickets;
    }
    Response::Missing
}
pub open spec fn mass(bs:Seq<Band>,r:Return,n:nat)->nat decreases bs.len() {
    if bs.len()==0 {if r==Return::Missing {n}else{0}}
    else {
        let width=if bs[0].tickets<n {bs[0].tickets as nat}else{n};
        (if bs[0].result.value()==r {width}else{0nat})+mass(bs.skip(1),r,(n-width) as nat)
    }
}
pub proof fn extra_ticket(bs:Seq<Band>,r:Return,j:nat)
    ensures mass(bs,r,j+1)==mass(bs,r,j)+(if pick(bs,j)==r {1nat}else{0nat}),
    decreases bs.len(),
{
    if bs.len()>0 && j>=bs[0].tickets {extra_ticket(bs.skip(1),r,(j-bs[0].tickets) as nat);}
}
pub proof fn empty_mass(bs:Seq<Band>,r:Return) ensures mass(bs,r,0)==0,decreases bs.len(),
{if bs.len()>0 {empty_mass(bs.skip(1),r);}}

pub fn reached<I:Issuer>(table:&Table,h:&[Event],mode:Mode,req:&Request,pubhist:&PublicHistory,ticket:u8)
    ->(out:Option<Event>)
    ensures ({
        let q=ir::query::<I>(mode,req.challenge@,req.deployment,req.request,req.response,pubhist.events@,pubhist.rows());
        match q {None=>out.is_none(),Some(c)=>out.is_some() && out.unwrap().claim==c
            && out.unwrap().result.value()==pick(table.bands(log(h@),c),ticket as nat)}
    }),
{
    match ir::prepare::<I>(mode,req,pubhist) {None=>None,Some(c)=>Some(Event{claim:c,result:table.draw(h,&c,ticket)})}
}

// The complete functionality is a public state transformer. It has no private
// callback behavior; this is the issuance component only.
pub open spec fn provider<U>(table:Table)->ic::Provider<Log,U,u8> {
    |h:Log,_u:U,_p:SetupPrefix,q:Option<Claim>,ticket:u8| match q {
        None=>(h,Return::Missing,Seq::empty()),
        Some(c)=>{let r=pick(table.bands(h,c),ticket as nat);(h.push((c,r)),r,Seq::empty())}
    }
}

pub open spec fn run(t:Table,h:Log,tape:Seq<u8>)->Log decreases tape.len() {
    if tape.len()==0 {h} else {match t.policy(h) {
        None=>h,Some(c)=>{let r=pick(t.bands(h,c),tape[0] as nat);run(t,h.push((c,r)),tape.skip(1))}
    }}
}
pub proof fn concatenate(t:Table,h:Log,a:Seq<u8>,b:Seq<u8>)
    ensures run(t,h,a+b)==run(t,run(t,h,a),b),decreases a.len(),
{
    if a.len()==0 {assert(a+b =~= b);}
    else {
        assert((a+b)[0]==a[0]);assert((a+b).skip(1) =~= a.skip(1)+b);
        if let Some(c)=t.policy(h) {
            let r=pick(t.bands(h,c),a[0] as nat);
            concatenate(t,h.push((c,r)),a.skip(1),b);
            assert(run(t,h,a+b)==run(t,h.push((c,r)),a.skip(1)+b));
            assert(run(t,h,a)==run(t,h.push((c,r)),a.skip(1)));
        } else {assert(run(t,h,b)==h);}
    }
}
pub proof fn preserves(t:Table,h:Log,coins:Seq<u8>)
    ensures h.is_prefix_of(run(t,h,coins)),decreases coins.len(),
{
    if coins.len()>0 {
        if let Some(c)=t.policy(h) {
            let r=pick(t.bands(h,c),coins[0] as nat);let extended=h.push((c,r));
            preserves(t,extended,coins.skip(1));
            let final_log=run(t,extended,coins.skip(1));
            assert(final_log.take(h.len() as int) =~= h);
        }
    }
}
pub proof fn causal_prefix(t:Table,h:Log,past:Seq<u8>,future:Seq<u8>)
    ensures run(t,h,past).is_prefix_of(run(t,h,past+future)),
{
    concatenate(t,h,past,future);
    preserves(t,run(t,h,past),future);
}

pub fn play(t:&Table,h:&mut Vec<Event>,coins:&[u8])->(spent:usize)
    requires old(h).len() as int+coins.len()<=usize::MAX,
    ensures log(final(h)@)==run(*t,log(old(h)@),coins@),spent<=coins.len(),
        final(h).len()==old(h).len()+spent,
{
    let ghost target=run(*t,log(h@),coins@);
    assert(coins@.skip(0) =~= coins@);
    for i in 0..coins.len()
        invariant h.len()==old(h).len()+i, old(h).len() as int+coins.len()<=usize::MAX,
            target==run(*t,log(h@),coins@.skip(i as int)),
            target==run(*t,log(old(h)@),coins@),
    {
        let c=match t.next(h){None=>{
            assert(coins@.skip(i as int).len()>0);
            assert(target==log(h@));
            return i;
        },Some(c)=>c};
        let v=t.draw(h,&c,coins[i]);
        let ghost before=log(h@);let ghost result=v.value();
        h.push(Event{claim:c,result:v});
        assert(log(h@) =~= before.push((c,result)));
        assert(coins@.skip(i as int).skip(1) =~= coins@.skip(i as int+1));
    }
    coins.len()
}

} // verus!
}
