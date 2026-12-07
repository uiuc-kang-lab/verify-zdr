use vstd::prelude::*;
use crate::reduction as kdf;
use kdf::{Bytes,Pair,Hmac,Fresh,History,Game};
verus! {
pub type Salt=[u8;32];
pub type Point=[u8;32];
pub enum Lane { A,B }
pub enum Command { Target(Salt), Side(Lane,Point,Salt) }
pub enum Reply { Answer(Pair), Filtered }
pub type Transcript=Seq<(Command,Reply)>;
pub type Policy=spec_fn((Point,Point),Transcript)->Option<Command>;
pub type Observer=spec_fn((Point,Point),Transcript)->bool;
pub type SidePort=spec_fn(Lane,Point,Salt)->Pair;
pub struct Group {
    pub public:spec_fn(nat)->Point, pub dh:spec_fn(nat,Point)->Point,
    pub encode:spec_fn(Point)->Bytes, pub equivalent:spec_fn(Point,Point)->bool,
}
pub struct Secrets {pub a:nat,pub b:nat}
impl Group {
    pub open spec fn names(self,k:Secrets)->(Point,Point) {((self.public)(k.a),(self.public)(k.b))}
    pub open spec fn shared(self,k:Secrets)->Point {(self.dh)(k.a,self.names(k).1)}
    pub open spec fn peer(self,k:Secrets,l:Lane,y:Point)->Point {
        match l {Lane::A=>(self.dh)(k.a,y),Lane::B=>(self.dh)(k.b,y)}
    }
    pub open spec fn valid(self,k:Secrets)->bool {
        &&& self.shared(k)==(self.dh)(k.b,self.names(k).0)
        &&& forall|y:Point| #[trigger] (self.encode)(y).len()==32
        &&& forall|y:Point| #[trigger] (self.equivalent)(y,self.names(k).1)==(self.peer(k,Lane::A,y)==self.shared(k))
        &&& forall|y:Point| #[trigger] (self.equivalent)(y,self.names(k).0)==(self.peer(k,Lane::B,y)==self.shared(k))
    }
}
pub open spec fn full(h:Hmac,s:Salt,z:Bytes)->Pair {kdf::expand(kdf::keyed(h,h(s@,z)))}
pub open spec fn related(h:Hmac,grp:Group,k:Secrets)->SidePort {
    |l:Lane,y:Point,s:Salt| full(h,s,(grp.encode)(grp.peer(k,l,y)))
}
pub enum Mode { Primitive,RouteEquivalent }
pub enum Route { Target(Salt), Related(Lane,Point,Salt), Filtered }
pub open spec fn route(eq:spec_fn(Point,Point)->bool,pubkeys:(Point,Point),q:Command,m:Mode)->Route {
    match q {
       Command::Target(s)=>Route::Target(s),
       Command::Side(l,y,s)=> {
           let other=match l {Lane::A=>pubkeys.1,Lane::B=>pubkeys.0};
           if eq(y,other) {match m {Mode::Primitive=>Route::Filtered,Mode::RouteEquivalent=>Route::Target(s)}}
           else {Route::Related(l,y,s)}
       }
    }
}
pub proof fn filtering(g:Group,k:Secrets,l:Lane,y:Point,s:Salt)
    requires g.valid(k),
    ensures ({
        let side=Command::Side(l,y,s);let equal=g.peer(k,l,y)==g.shared(k);
        &&& route(g.equivalent,g.names(k),side,Mode::Primitive)==if equal {Route::Filtered} else {Route::Related(l,y,s)}
        &&& route(g.equivalent,g.names(k),side,Mode::RouteEquivalent)==if equal {Route::Target(s)} else {Route::Related(l,y,s)}
    }),
{match l {Lane::A=>{assert((g.equivalent)(y,g.names(k).1)==(g.peer(k,l,y)==g.shared(k)));},
         Lane::B=>{assert((g.equivalent)(y,g.names(k).0)==(g.peer(k,l,y)==g.shared(k)));}}}
pub struct State {pub view:Transcript,pub cache:History,pub targets:nat,pub sides:nat,pub evaluated:nat}
pub open spec fn empty()->State {State{view:Seq::empty(),cache:Seq::empty(),targets:0,sides:0,evaluated:0}}
pub struct PublicGame {pub names:(Point,Point),pub eq:spec_fn(Point,Point)->bool,pub mode:Mode,pub t:nat,pub s:nat}
impl PublicGame {
    pub open spec fn classify(self,q:Command)->Route {route(self.eq,self.names,q,self.mode)}
    pub open spec fn allowed(self,z:State,q:Command)->bool {
        (q is Side ==> z.sides<self.s) && (self.classify(q) is Target ==> z.targets<self.t)
    }
    pub open spec fn step(self,z:State,q:Command,o:Fresh,side:SidePort)->State {
        let r=self.classify(q);
        let (reply,cache)=match r {
            Route::Filtered=>(Reply::Filtered,z.cache),
            Route::Related(l,y,s)=>(Reply::Answer(side(l,y,s)),z.cache),
            Route::Target(s)=>match kdf::lookup(z.cache,s@) {
                Some(v)=>(Reply::Answer(v),z.cache),
                None=>{let v=o(z.cache.len(),s@);(Reply::Answer(v),z.cache.push((s@,v)))}
            }
        };
        State{view:z.view.push((q,reply)),cache,targets:z.targets+(if r is Target {1nat}else{0nat}),
              sides:z.sides+(if q is Side {1nat}else{0nat}),evaluated:z.evaluated+(if r is Related {1nat}else{0nat})}
    }
    pub open spec fn run(self,p:Policy,z:State,o:Fresh,side:SidePort,n:nat)->State decreases n {
        if n==0 {z} else {match p(self.names,z.view) {
            None=>z,Some(q)=>if self.allowed(z,q) {self.run(p,self.step(z,q,o,side),o,side,(n-1) as nat)} else {z}
        }}
    }
    pub open spec fn valid(self,z:State)->bool {z.cache.len()<=z.targets<=self.t && z.evaluated<=z.sides<=self.s}
    pub proof fn progress(self,z:State,q:Command,o:Fresh,side:SidePort)
        requires self.valid(z),self.allowed(z,q),
        ensures self.valid(self.step(z,q,o,side)),
            self.step(z,q,o,side).view.len()==z.view.len()+1,
            self.step(z,q,o,side).targets+self.step(z,q,o,side).sides>=1+z.targets+z.sides,
    {match q {Command::Target(_)=>{},Command::Side(l,_,_)=>{match l {Lane::A=>{},Lane::B=>{}}}}}
    pub proof fn budget(self,p:Policy,z:State,o:Fresh,side:SidePort,n:nat)
        requires self.valid(z),
        ensures self.valid(self.run(p,z,o,side,n)),z.view.len()<=self.run(p,z,o,side,n).view.len()<=z.view.len()+n,
        decreases n,
    {if n>0 {if let Some(q)=p(self.names,z.view) {if self.allowed(z,q) {
        self.progress(z,q,o,side);self.budget(p,self.step(z,q,o,side),o,side,(n-1) as nat);
    }}}}
    pub proof fn agrees(self,p:Policy,z:State,a:Fresh,b:Fresh,side:SidePort,n:nat)
        requires self.valid(z),forall|i:nat,x:Bytes| i<self.t ==> #[trigger] a(i,x)==b(i,x),
        ensures self.run(p,z,a,side,n)==self.run(p,z,b,side,n), decreases n,
    {
        if n>0 {if let Some(q)=p(self.names,z.view) {if self.allowed(z,q) {
            self.progress(z,q,a,side);
            if let Route::Target(s)=self.classify(q) {assert(a(z.cache.len(),s@)==b(z.cache.len(),s@));}
            assert(self.step(z,q,a,side)==self.step(z,q,b,side));
            self.agrees(p,self.step(z,q,a,side),a,b,side,(n-1) as nat);
        }}}
    }
}
/// Target encoding reverses the argument order of the noise source interface:
/// salt is public HMAC key and z is the hidden encoded DH value.
pub open spec fn target(h:Hmac,z:Bytes,d:Bytes,g:Game)->Fresh {
    match g {
        Game::Real=>|_:nat,s:Bytes|kdf::expand(kdf::keyed(h,h(s,z))),
        Game::ExtractReal=>kdf::extract(h,|_:nat,s:Bytes|h(s,z)),
        Game::ExtractRF=>kdf::extract(h,|i:nat,_:Bytes|kdf::salt(d,i)),
        Game::Hybrid(j)=>kdf::hybrid(h,d,j),
        Game::ExpandReal(j)=>kdf::expand_tester(h,d,j,kdf::keyed(h,kdf::salt(d,j))),
        Game::ExpandRF(j)=>kdf::expand_tester(h,d,j,kdf::ideal_challenge(kdf::pair(d,j))),
        Game::Ideal=>|i:nat,_:Bytes|kdf::pair(d,i),
    }
}
pub proof fn source<P:crate::noise::Primitives>(s:Salt,z:Bytes,d:Bytes)
    ensures ({
        let h=|k:Bytes,x:Bytes|crate::noise::hmac_model::<P>(k,x);
        target(h,z,d,Game::Real)(0,s@)==(crate::noise::hkdf_first::<P>(s@,z),crate::noise::hkdf_second::<P>(s@,z))
    }),
{}
pub struct Setup {pub group:Group,pub keys:Secrets,pub mode:Mode,pub t:nat,pub s:nat}
impl Setup {
    pub open spec fn public(self)->PublicGame {
        PublicGame{names:self.group.names(self.keys),eq:self.group.equivalent,mode:self.mode,t:self.t,s:self.s}
    }
    pub open spec fn transcript(self,h:Hmac,d:Bytes,g:Game,p:Policy)->Transcript {
        let z=(self.group.encode)(self.group.shared(self.keys));
        self.public().run(p,empty(),target(h,z,d,g),related(h,self.group,self.keys),self.t+self.s).view
    }
    pub proof fn coupling(self,h:Hmac,d:Bytes,p:Policy,e:kdf::Edge)
        requires d.len()==kdf::bytes_needed(self.t),kdf::proper(e,self.t),
        ensures self.transcript(h,d,kdf::ends(e,self.t).0,p)==self.transcript(h,d,kdf::ends(e,self.t).1,p),
    {
        let pubg=self.public();let z=(self.group.encode)(self.group.shared(self.keys));
        let (ga,gb)=kdf::ends(e,self.t);let a=target(h,z,d,ga);let b=target(h,z,d,gb);
        assert forall|i:nat,x:Bytes|i<self.t implies #[trigger] a(i,x)==b(i,x) by {
            match e {
               kdf::Edge::ExpandEnd(j)=>{let u=kdf::pair(d,j);assert(u.0.len()==32);kdf::two_distinct(u);}
               _=>{}
            }
        }
        pubg.agrees(p,empty(),a,b,related(h,self.group,self.keys),self.t+self.s);
    }
}
}

verus! {
pub proof fn sealed_slot(g:PublicGame,p:Policy,h:Hmac,side:SidePort,d:Bytes,f:Bytes,j:nat,o:kdf::Oracle)
    requires j<g.t,forall|i:nat|i<j ==> #[trigger] kdf::pair(d,i)==kdf::pair(f,i),
        forall|i:nat|j<i<g.t ==> #[trigger] kdf::salt(d,i)==kdf::salt(f,i),
    ensures g.run(p,empty(),kdf::expand_tester(h,d,j,o),side,g.t+g.s)==g.run(p,empty(),kdf::expand_tester(h,f,j,o),side,g.t+g.s)
{
    let a=kdf::expand_tester(h,d,j,o);let b=kdf::expand_tester(h,f,j,o);
    assert forall|i:nat,x:Bytes|i<g.t implies #[trigger] a(i,x)==b(i,x) by {
        if i<j {assert(kdf::pair(d,i)==kdf::pair(f,i));}
        else if j<i {assert(kdf::salt(d,i)==kdf::salt(f,i));}
    }
    g.agrees(p,empty(),a,b,side,g.t+g.s);
}
pub proof fn costs(g:PublicGame,p:Policy,h:Hmac,side:SidePort,d:Bytes,j:nat,o:kdf::Oracle)
    requires j<g.t,
    ensures ({
        let n=g.run(p,empty(),kdf::expand_tester(h,d,j,o),side,g.t+g.s);
        &&& n.cache.len()<=g.t && n.evaluated<=g.s && n.view.len()<=g.t+g.s
        &&& crate::accounting::used(n.cache.len(),j,crate::accounting::Meter::Challenge)<=2
        &&& 3*n.evaluated+crate::accounting::used(n.cache.len(),j,crate::accounting::Meter::HmacCalls)<=3*g.s+2*(g.t-j-1)
        &&& crate::accounting::used(n.cache.len(),j,crate::accounting::Meter::DrawBytes)<=32*(g.t+j-1)
        &&& 2*n.cache.len()<=2*g.t
    }),
{
    let f=kdf::expand_tester(h,d,j,o);g.budget(p,empty(),f,side,g.t+g.s);
    let z=g.run(p,empty(),f,side,g.t+g.s);crate::accounting::exact(z.cache.len(),j);
}
}

verus! {
pub proof fn cached(g:PublicGame,z:State,q:Command,s:Salt,r:Pair,o:Fresh,side:SidePort)
    requires g.classify(q)==Route::Target(s),kdf::lookup(z.cache,s@)==Some(r),g.allowed(z,q),
    ensures g.step(z,q,o,side).view.last()==(q,Reply::Answer(r)),g.step(z,q,o,side).cache==z.cache,
{}
pub proof fn side_answer(h:Hmac,g:Group,k:Secrets,l:Lane,y:Point,s:Salt)
    ensures related(h,g,k)(l,y,s)==full(h,s,(g.encode)((g.dh)(match l {Lane::A=>k.a,Lane::B=>k.b},y))),
{}
pub proof fn order(h:Hmac,z:Bytes,s:Salt,d:Bytes)
    ensures target(h,z,d,Game::ExtractReal)(0,s@)==full(h,s,z),
{}
}
