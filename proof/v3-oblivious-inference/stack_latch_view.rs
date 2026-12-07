//! Online address reconstruction for one placed stack-latch epoch.
use vstd::prelude::*;
verus! {

// After six 8-byte pushes main rounds RSP down to 64 and reserves 0x4c0.
pub open spec fn frame(sp:nat)->nat {
    (64*(((sp-48) as nat)/64)-1216) as nat
}
pub proof fn layout(sp:nat)
    requires sp>=48, 64*(((sp-48) as nat)/64)>=1216,
    ensures frame(sp)%64==0, (frame(sp)+448)%64==0,
        frame(sp)+144+304==frame(sp)+448,
        frame(sp)+448+64<=frame(sp)+1216,
{}

// Exact instruction arithmetic on x86-64. This concerns address bits;
// successful stack access and the physical mapping are separate premises.
pub open spec fn slot_word(sp:u64)->u64 {
    (sp.wrapping_sub(48) & 0xffffffffffffffc0u64).wrapping_sub(1216).wrapping_add(448)
}
pub proof fn page_offset(left:u64,right:u64)
    requires left & 0xfffu64 == right & 0xfffu64,
    ensures slot_word(left) & 0xfffu64 == slot_word(right) & 0xfffu64,
        slot_word(left) & 63u64 == 0u64,
{
    assert((left.wrapping_sub(48) & 0xffffffffffffffc0u64).wrapping_sub(1216).wrapping_add(448) & 63u64 == 0u64)
        by(bit_vector);
    assert((left.wrapping_sub(48) & 0xffffffffffffffc0u64).wrapping_sub(1216).wrapping_add(448) & 0xfffu64 ==
        (right.wrapping_sub(48) & 0xffffffffffffffc0u64).wrapping_sub(1216).wrapping_add(448) & 0xfffu64)
        by(bit_vector) requires left & 0xfffu64 == right & 0xfffu64;
}

// The last four bytes below the slot are loaded, and the session field
// 248 bytes above it is stored, on every native path to initialization.
// Express the geometry in physical cache-line numbers. Each frame may
// have an arbitrary mapping at each observation; offsets within pages stay fixed.
pub open spec fn mapped(vline:nat,pfn:spec_fn(nat)->nat)->nat {
    64*pfn(vline/64)+vline%64
}
pub open spec fn predict_line(lo:nat,hi:nat)->nat {
    if hi%64>=3 {(hi-3) as nat} else {lo+1}
}
pub open spec fn reference_pfn(v:nat,early:spec_fn(nat)->nat,late:spec_fn(nat)->nat)->nat {
    if v%64<=60 {late(v/64)} else {early(v/64)}
}
pub proof fn physical_reference(base:nat,early:spec_fn(nat)->nat,late:spec_fn(nat)->nat,
    now:spec_fn(nat)->nat)
    requires base%64==0,
    ensures ({
        let v=(base+448)/64;
        let lo=mapped((base+444)/64,early);
        let hi=mapped((base+696)/64,late);
        let prediction=predict_line(lo,hi);
        &&& (base+444)/64==(base+447)/64 && (base+696)/64==(base+703)/64
        &&& (base+448)%64==0
        &&& (lo%64+1)%64==mapped(v,now)%64
        &&& (hi%64+61)%64==mapped(v,now)%64
        &&& prediction==64*reference_pfn(v,early,late)+v%64
        &&& prediction==mapped(v,now) <==> reference_pfn(v,early,late)==now(v/64)
    }),
{
    let v=(base+448)/64;
    let a=(base+444)/64;let b=(base+696)/64;
    assert(a+1==v && b==v+3);
    assert(mapped(a,early)%64==a%64);
    assert(mapped(b,late)%64==b%64);
    if v%64<=60 {
        assert(b/64==v/64 && b%64==v%64+3);
    } else {
        assert(b%64<3 && a%64+1==v%64 && a/64==v/64);
    }
}

pub struct Physical {
    pub base:nat,pub low_map:spec_fn(nat)->nat,pub high_map:spec_fn(nat)->nat,
    pub current:spec_fn(nat)->nat,
}
pub open spec fn low(p:Physical)->nat {mapped((p.base+444)/64,p.low_map)}
pub open spec fn high(p:Physical)->nat {mapped((p.base+696)/64,p.high_map)}
pub open spec fn actual(p:Physical)->nat {mapped((p.base+448)/64,p.current)}
pub open spec fn movement(p:Physical)->int {
    let v=(p.base+448)/64;
    (p.current)(v/64) as int-reference_pfn(v,p.low_map,p.high_map) as int
}
pub proof fn movement_identity(p:Physical)
    requires p.base%64==0,
    ensures actual(p) as int==predict_line(low(p),high(p)) as int+64*movement(p),
{
    physical_reference(p.base,p.low_map,p.high_map,p.current);
}
// Maps are witnesses to each arm's physical refinement, never simulator inputs.
pub proof fn physical_match(l:Physical,r:Physical)
    requires l.base%64==0,r.base%64==0,
        predict_line(low(l),high(l))==predict_line(low(r),high(r)),
    ensures (actual(l)==actual(r)) <==> (movement(l)==movement(r)),
{
    movement_identity(l);movement_identity(r);
}

// Site tags and metadata are already available in the selected host view.
// Session records the address of main's +0x90 session buffer, not its contents.
// Ordinary can carry arbitrary private-recipient or host data in the metadata.
pub enum Raw { Ordinary, Session(nat), Latch(nat) }
pub enum Code { Ordinary, Session(nat), Latch(Option<nat>) }
pub struct Row<A,O> {pub addr:A,pub observation:O}

pub open spec fn pack(prior:Option<nat>,a:Raw)->(Option<nat>,Code) {
    match a {
        Raw::Ordinary=>(prior,Code::Ordinary),
        Raw::Session(p)=>(Some(p+304),Code::Session(p)),
        Raw::Latch(p)=>(Some(p),Code::Latch(if prior==Some(p) {None} else {Some(p)})),
    }
}
pub open spec fn unpack(prior:Option<nat>,a:Code)->(Option<nat>,Raw) {
    match a {
        Code::Ordinary=>(prior,Raw::Ordinary),
        Code::Session(p)=>(Some(p+304),Raw::Session(p)),
        Code::Latch(value)=>{
            let p=match value {Some(p)=>p,None=>prior.unwrap_or(0)};
            (Some(p),Raw::Latch(p))
        }
    }
}
pub open spec fn encode<O>(prior:Option<nat>,h:Seq<Row<Raw,O>>)->Seq<Row<Code,O>>
    decreases h.len(),
{
    if h.len()==0 {Seq::empty()} else {
        let r=h[0];let (next,a)=pack(prior,r.addr);
        seq![Row{addr:a,observation:r.observation}]+encode(next,h.skip(1))
    }
}
pub open spec fn decode<O>(prior:Option<nat>,h:Seq<Row<Code,O>>)->Seq<Row<Raw,O>>
    decreases h.len(),
{
    if h.len()==0 {Seq::empty()} else {
        let r=h[0];let (next,a)=unpack(prior,r.addr);
        seq![Row{addr:a,observation:r.observation}]+decode(next,h.skip(1))
    }
}
pub proof fn inverse<O>(prior:Option<nat>,h:Seq<Row<Raw,O>>)
    ensures decode(prior,encode(prior,h))==h,
    decreases h.len(),
{
    if h.len()>0 {
        let r=h[0];let (next,a)=pack(prior,r.addr);
        assert(unpack(prior,a)==(next,r.addr)) by {match r.addr {Raw::Latch(_)=>{},_=>{}}}
        let out=encode(prior,h);
        assert(out[0]==Row{addr:a,observation:r.observation});
        assert(out.skip(1) =~= encode(next,h.skip(1)));
        inverse(next,h.skip(1));
        assert(h =~= seq![r]+h.skip(1));
    }
}

pub proof fn length<O>(prior:Option<nat>,h:Seq<Row<Raw,O>>)
    ensures encode(prior,h).len()==h.len(),
    decreases h.len(),
{
    if h.len()>0 { length(pack(prior,h[0].addr).0,h.skip(1)); }
}

pub proof fn prefix<O>(prior:Option<nat>,h:Seq<Row<Raw,O>>,cut:nat)
    requires cut<=h.len(),
    ensures encode(prior,h).take(cut as int)==encode(prior,h.take(cut as int)),
    decreases cut,
{
    if cut==0 {
        assert(h.take(0) =~= Seq::empty());
        assert(encode(prior,h).take(0) =~= Seq::empty());
    } else {
        let (next,a)=pack(prior,h[0].addr);
        let short=h.take(cut as int);
        assert(short[0]==h[0]);
        assert(short.skip(1) =~= h.skip(1).take(cut as int-1));
        prefix(next,h.skip(1),(cut-1) as nat);
        length(next,h.skip(1));
        let r=Row{addr:a,observation:h[0].observation};
        assert((seq![r]+encode(next,h.skip(1))).take(cut as int) =~=
            seq![r]+encode(next,h.skip(1)).take(cut as int-1));
    }
}

// The same decoder works for both laws, even if layouts and stops differ.
// 'choose' may return a distinguishing decision, the next action or a stop.
pub proof fn stopped<O,A>(h:Seq<Row<Raw,O>>,cut:nat,policy:spec_fn(Seq<Row<Raw,O>>)->A)
    requires cut<=h.len(),
    ensures policy(h.take(cut as int))==policy(decode(None,encode(None,h).take(cut as int))),
{ prefix(None,h,cut); inverse(None,h.take(cut as int)); }

// A finite law may assign arbitrary integer masses to stopped histories.
// The same test on reduced histories realizes the original test in both
// laws. The converse is direct by composing any reduced test with encode.
pub struct Sample<O> {pub weight:nat,pub stopped:Seq<Row<Raw,O>>}
pub open spec fn mass<O>(law:Seq<Sample<O>>,test:spec_fn(Seq<Row<Raw,O>>)->bool)->nat
    decreases law.len(),
{
    if law.len()==0 {0} else {
        let r=law.last();
        mass(law.drop_last(),test)+if test(r.stopped) {r.weight} else {0nat}
    }
}
pub open spec fn pull<O>(test:spec_fn(Seq<Row<Code,O>>)->bool)->spec_fn(Seq<Row<Raw,O>>)->bool {
    |h:Seq<Row<Raw,O>>| test(encode(None,h))
}
pub open spec fn lift<O>(test:spec_fn(Seq<Row<Raw,O>>)->bool)->spec_fn(Seq<Row<Code,O>>)->bool {
    |h:Seq<Row<Code,O>>| test(decode(None,h))
}
pub proof fn same_mass<O>(law:Seq<Sample<O>>,test:spec_fn(Seq<Row<Raw,O>>)->bool)
    ensures mass(law,test)==mass(law,pull(lift(test))),
    decreases law.len(),
{
    if law.len()>0 {
        inverse(None,law.last().stopped);
        same_mass(law.drop_last(),test);
    }
}
// 'bound' can normalize using different totals in the two original arms.
pub proof fn same_game<O>(left:Seq<Sample<O>>,right:Seq<Sample<O>>,bound:spec_fn(nat,nat)->bool)
    ensures
        (forall|t:spec_fn(Seq<Row<Raw,O>>)->bool| bound(#[trigger] mass(left,t),mass(right,t))) <==>
        (forall|t:spec_fn(Seq<Row<Code,O>>)->bool| bound(#[trigger] mass(left,pull(t)),mass(right,pull(t)))),
{
    if forall|t:spec_fn(Seq<Row<Code,O>>)->bool| bound(#[trigger] mass(left,pull(t)),mass(right,pull(t))) {
        assert forall|t:spec_fn(Seq<Row<Raw,O>>)->bool| bound(#[trigger] mass(left,t),mass(right,t)) by {
            same_mass(left,t);same_mass(right,t);
            assert(bound(mass(left,pull(lift(t))),mass(right,pull(lift(t)))));
        }
    }
}

pub open spec fn consistent<O>(base:nat,h:Seq<Row<Raw,O>>)->bool {
    forall|i:int| 0<=i<h.len() ==> match (#[trigger] h[i]).addr {
        Raw::Ordinary=>true,Raw::Session(p)=>p==base+144,Raw::Latch(p)=>p==base+448,
    }
}
pub open spec fn literals<O>(h:Seq<Row<Code,O>>)->nat decreases h.len() {
    if h.len()==0 {0} else {
        (match h[0].addr {Code::Latch(Some(_))=>1nat,_=>0nat})+literals(h.skip(1))
    }
}
pub proof fn first_only<O>(base:nat,prior:Option<nat>,h:Seq<Row<Raw,O>>)
    requires consistent(base,h), prior.is_none() || prior==Some(base+448),
    ensures literals(encode(prior,h))<=if prior.is_some() {0nat} else {1nat},
    decreases h.len(),
{
    if h.len()>0 {
        let r=h[0];let (next,a)=pack(prior,r.addr);
        let rest=h.skip(1);
        assert forall|i:int| 0<=i<rest.len() implies (#[trigger] rest[i])==h[i+1] by {};
        assert(consistent(base,rest));
        let out=encode(prior,h);
        assert(out[0]==Row{addr:a,observation:r.observation});
        assert(out.skip(1) =~= encode(next,rest));
        first_only(base,next,rest);
    }
}
// Keep all site identities, session-buffer addresses, and exact metadata.
// A lawful online simulator has to supply only the first latch address
// reached before any observable frame reference. Each arm can have its own base.
pub enum Site { Ordinary, Session(nat), Latch }
pub open spec fn site(a:Raw)->Site {
    match a { Raw::Ordinary=>Site::Ordinary,Raw::Session(p)=>Site::Session(p),Raw::Latch(_)=>Site::Latch }
}
pub open spec fn rest<O>(h:Seq<Row<Raw,O>>)->Seq<Row<Site,O>> {
    Seq::new(h.len(),|i:int| Row{addr:site(h[i].addr),observation:h[i].observation})
}
pub open spec fn first_unresolved<O>(h:Seq<Row<Raw,O>>)->Option<nat> decreases h.len() {
    if h.len()==0 {None} else { match h[0].addr {
        Raw::Ordinary=>first_unresolved(h.skip(1)),Raw::Session(_)=>None,Raw::Latch(p)=>Some(p),
    } }
}
pub proof fn one_address<O>(a:nat,b:nat,l:Seq<Row<Raw,O>>,r:Seq<Row<Raw,O>>)
    requires consistent(a,l),consistent(b,r),rest(l)==rest(r),
        a==b || first_unresolved(l)==first_unresolved(r),
    ensures l==r,
    decreases l.len(),
{
    let ll=rest(l);let rr=rest(r);
    assert(ll.len()==l.len());
    assert(rr.len()==r.len());
    assert(l.len()==r.len());
    if l.len()>0 {
        assert(ll[0]==rr[0]);
        assert(ll[0]==Row{addr:site(l[0].addr),observation:l[0].observation});
        assert(rr[0]==Row{addr:site(r[0].addr),observation:r[0].observation});
        let x=l.skip(1);let y=r.skip(1);
        assert forall|i:int| 0<=i<x.len() implies (#[trigger] x[i])==l[i+1] by {};
        assert forall|i:int| 0<=i<y.len() implies (#[trigger] y[i])==r[i+1] by {};
        assert(rest(x) =~= ll.skip(1));
        assert(rest(y) =~= rr.skip(1));
        assert(site(l[0].addr)==site(r[0].addr));
        match l[0].addr {
            Raw::Session(p)=>{assert(p==a+144);assert(r[0].addr==Raw::Session(p));assert(p==b+144);},
            Raw::Latch(p)=>{
                assert(p==a+448);assert(r[0].addr is Latch);
                if a!=b {assert(first_unresolved(l)==Some(p));assert(r[0].addr==Raw::Latch(p));assert(p==b+448);}
            },
            _=>{},
        }
        one_address(a,b,x,y);
        assert(l =~= seq![l[0]]+x);
        assert(r =~= seq![r[0]]+y);
    }
}
pub struct Pair<O> {pub a:nat,pub b:nat,pub l:Seq<Row<Raw,O>>,pub r:Seq<Row<Raw,O>>}
pub open spec fn lost<O>(row:Pair<O>)->bool {
    rest(row.l)!=rest(row.r) || first_unresolved(row.l)!=first_unresolved(row.r)
}
pub open spec fn count(n:nat,event:spec_fn(nat)->bool)->nat decreases n {
    if n==0 {0} else {count((n-1) as nat,event)+if event((n-1) as nat) {1nat} else {0nat}}
}
// Repeating rows gives arbitrary finite rational coupling weights. Both
// marginals must be the original stopped laws, with a legal online ideal.
pub proof fn application_gap<O>(n:nat,rows:spec_fn(nat)->Pair<O>,test:spec_fn(Seq<Row<Raw,O>>)->bool)
    requires forall|i:nat| i<n ==> ({
        let row=#[trigger] rows(i);consistent(row.a,row.l) && consistent(row.b,row.r)
    }),
    ensures ({
        let l=count(n,|i:nat| test(rows(i).l));
        let r=count(n,|i:nat| test(rows(i).r));
        let k=count(n,|i:nat| lost(rows(i)));
        l<=r+k && r<=l+k
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;let row=rows(i);
        application_gap(i,rows,test);
        if !lost(row) {one_address(row.a,row.b,row.l,row.r);}
    }
}

// Only track accesses whose reference addresses and site identity were
// already observable online. Other sites retain their exact data in O.
// The caller supplies the original complete stopped histories as marginals.
pub type PhysicalHistory<O> = Seq<Row<Option<Physical>,O>>;
pub open spec fn render<O>(row:Row<Option<Physical>,O>,predict:bool)->Row<Option<nat>,O> {
    Row{addr: match row.addr {
        None=>None,Some(p)=>Some(if predict {predict_line(low(p),high(p))} else {actual(p)}),
    },observation:row.observation}
}
pub open spec fn physical_view<O>(h:PhysicalHistory<O>,predict:bool)->Seq<Row<Option<nat>,O>> {
    Seq::new(h.len(),|i:int| render(h[i],predict))
}
pub open spec fn aligned<O>(h:PhysicalHistory<O>)->bool {
    forall|i:int| 0<=i<h.len() ==> match (#[trigger] h[i]).addr {
        None=>true,Some(p)=>p.base%64==0,
    }
}
// For observations of only the line's offset within its 4 KiB page,
// either earlier site's offset suffices, even after an arbitrary remap.
// Select the site only from the already visible prefix.
pub open spec fn offset_view<O>(h:PhysicalHistory<O>,use_high:spec_fn(int)->bool,reconstruct:bool)
    ->Seq<Row<Option<nat>,O>> {
    Seq::new(h.len(),|i:int| {
        let row=h[i];
        Row{addr:match row.addr {
            None=>None,Some(p)=>Some(if !reconstruct {actual(p)%64} else if use_high(i) {
                (high(p)%64+61)%64
            } else {(low(p)%64+1)%64}),
        },observation:row.observation}
    })
}
pub proof fn offset_stopped<O>(h:PhysicalHistory<O>,use_high:spec_fn(int)->bool)
    requires aligned(h),
    ensures offset_view(h,use_high,true)==offset_view(h,use_high,false),
{
    assert forall|i:int| 0<=i<h.len() implies
        offset_view(h,use_high,true)[i]==offset_view(h,use_high,false)[i] by {
        match h[i].addr {
            Some(p)=>physical_reference(p.base,p.low_map,p.high_map,p.current),
            _=>{},
        }
    }
    assert(offset_view(h,use_high,true) =~= offset_view(h,use_high,false));
}

pub open spec fn moved_apart<O>(l:PhysicalHistory<O>,r:PhysicalHistory<O>)->bool {
    exists|i:int| 0<=i<l.len() && i<r.len() && match ((#[trigger] l[i]).addr,r[i].addr) {
        (Some(p),Some(q))=>movement(p)!=movement(q),_=>false,
    }
}
pub proof fn physical_stopped<O>(l:PhysicalHistory<O>,r:PhysicalHistory<O>)
    requires aligned(l),aligned(r),physical_view(l,true)==physical_view(r,true),!moved_apart(l,r),
    ensures physical_view(l,false)==physical_view(r,false),
{
    let a=physical_view(l,true);let b=physical_view(r,true);
    assert(a.len()==l.len());assert(b.len()==r.len());
    assert forall|i:int| 0<=i<l.len() implies physical_view(l,false)[i]==physical_view(r,false)[i] by {
        assert(a[i]==render(l[i],true));
        assert(b[i]==render(r[i],true));
        assert(physical_view(l,false)[i]==render(l[i],false));
        assert(physical_view(r,false)[i]==render(r[i],false));
        assert(a[i]==b[i]);
        match (l[i].addr,r[i].addr) {
            (Some(p),Some(q))=>{
                assert(a[i].addr==Some(predict_line(low(p),high(p))));
                assert(b[i].addr==Some(predict_line(low(q),high(q))));
                assert(movement(p)==movement(q));
                physical_match(p,q);
            },
            _=>{},
        }
    }
    assert(physical_view(l,false) =~= physical_view(r,false));
}
pub proof fn physical_application<O>(n:nat,l:spec_fn(nat)->PhysicalHistory<O>,
    r:spec_fn(nat)->PhysicalHistory<O>,test:spec_fn(Seq<Row<Option<nat>,O>>)->bool)
    requires forall|i:nat| i<n ==> aligned(#[trigger] l(i)) && aligned(#[trigger] r(i)),
    ensures ({
        let a=count(n,|i:nat| test(physical_view(l(i),false)));
        let b=count(n,|i:nat| test(physical_view(r(i),false)));
        let loss=count(n,|i:nat| physical_view(l(i),true)!=physical_view(r(i),true) || moved_apart(l(i),r(i)));
        a<=b+loss && b<=a+loss
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        physical_application(i,l,r,test);
        if physical_view(l(i),true)==physical_view(r(i),true) && !moved_apart(l(i),r(i)) {
            physical_stopped(l(i),r(i));
        }
    }
}

}
