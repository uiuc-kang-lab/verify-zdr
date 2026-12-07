use vstd::prelude::*;
use crate::{blocks, observer, primitive, wire, wire_source};
use crate::blind::Candidate;

verus! {
pub type Bits = Seq<bool>;
pub type Bytes = Seq<u8>;
pub type Reply = (Bytes,nat);

pub open spec fn bit(x:u8, i:int)->bool {
    ((x >> (i as u32)) & 1) == 1
}
pub open spec fn pack(a:bool,b:bool,c:bool,d:bool,e:bool,f:bool,g:bool,h:bool)->u8 {
    (a as u8) | ((b as u8)<<1) | ((c as u8)<<2) | ((d as u8)<<3) |
    ((e as u8)<<4) | ((f as u8)<<5) | ((g as u8)<<6) | ((h as u8)<<7)
}
pub open spec fn octet(t:Bits,j:int)->u8 {
    let o=8*j;
    pack(t[o],t[o+1],t[o+2],t[o+3],t[o+4],t[o+5],t[o+6],t[o+7])
}
proof fn pack_xor(m:u8,a:bool,b:bool,c:bool,d:bool,e:bool,f:bool,g:bool,h:bool)
    ensures pack(a!=bit(m,0),b!=bit(m,1),c!=bit(m,2),d!=bit(m,3),
                 e!=bit(m,4),f!=bit(m,5),g!=bit(m,6),h!=bit(m,7)) == pack(a,b,c,d,e,f,g,h)^m,
            pack(bit(m,0),bit(m,1),bit(m,2),bit(m,3),bit(m,4),bit(m,5),bit(m,6),bit(m,7))==m
{
    assert(pack(a!=bit(m,0),b!=bit(m,1),c!=bit(m,2),d!=bit(m,3),
                e!=bit(m,4),f!=bit(m,5),g!=bit(m,6),h!=bit(m,7)) == pack(a,b,c,d,e,f,g,h)^m) by(bit_vector);
    assert(pack(bit(m,0),bit(m,1),bit(m,2),bit(m,3),bit(m,4),bit(m,5),bit(m,6),bit(m,7))==m) by(bit_vector);
}

// Counter zero is entirely reserved for the authentication key. Transform only
// payload bytes that the caller uses, leaving partial-block padding untouched.
pub open spec fn byte_mask(x:Bytes,j:int)->u8 {
    if 64<=j<64+x.len() {x[j-64]} else {0}
}
pub open spec fn swap(t:Bits,x:Bytes)->Bits {
    Seq::new(t.len(),|i:int|t[i]!=bit(byte_mask(x,i/8),i%8))
}
proof fn octet_swap(t:Bits,x:Bytes,j:int)
    requires 0<=j,8*j+7<t.len(),
    ensures octet(swap(t,x),j)==octet(t,j)^byte_mask(x,j)
{
    let o=8*j; let m=byte_mask(x,j);
    assert forall|k:int| 0<=k<8 implies #[trigger] swap(t,x)[o+k]==(t[o+k]!=bit(m,k)) by {
        assert((o+k)/8==j && (o+k)%8==k) by(nonlinear_arith) requires o==8*j,0<=k<8;
    }
    pack_xor(m,t[o],t[o+1],t[o+2],t[o+3],t[o+4],t[o+5],t[o+6],t[o+7]);
}
pub open spec fn width(q:observer::Query)->nat {512*(1+blocks::blocks64(q.plaintext.len()))}
pub open spec fn tag(k:Bytes,q:observer::Query,body:Bytes)->nat {
    let r=wire_source::le(k.take(16));
    let s=wire_source::le(k.subrange(16,32));
    (primitive::mac(Candidate{nonce:q.nonce,ad:q.ad,text:body,tag:None},r)+s)%wire::modulus()
}
pub open spec fn padded(x:Bytes,i:int,zero:bool)->u8 {if zero {0} else {x[i]}}
pub open spec fn from_bits(t:Bits,q:observer::Query,zero:bool)->Reply {
    let k=Seq::new(64,|i:int|octet(t,i));
    let c=Seq::new(q.plaintext.len(),|i:int|padded(q.plaintext,i,zero)^octet(t,64+i));
    (c,tag(k,q,c))
}
proof fn xor_laws(m:u8,v:u8) ensures v^0u8==v,m^v==0u8^(v^m) {
    assert(v^0u8==v && m^v==0u8^(v^m)) by(bit_vector);
}
pub proof fn paired(t:Bits,q:observer::Query)
    requires width(q)<=t.len(),
    ensures from_bits(t,q,false)==from_bits(swap(t,q.plaintext),q,true)
{
    let x=q.plaintext;let s=swap(t,x);
    assert(8*(64+x.len())<=width(q)) by(nonlinear_arith) requires width(q)==512*(1+(x.len()+63)/64);
    assert(Seq::new(64,|i:int|octet(t,i)) =~= Seq::new(64,|i:int|octet(s,i))) by {
        assert forall|i:int|0<=i<64 implies octet(t,i)==#[trigger] octet(s,i) by {
            octet_swap(t,x,i);
            xor_laws(0,octet(t,i));
        }
    }
    assert(from_bits(t,q,false).0 =~= from_bits(s,q,true).0) by {
        assert forall|i:int|0<=i<x.len() implies from_bits(t,q,false).0[i]==#[trigger] from_bits(s,q,true).0[i] by {
            octet_swap(t,x,64+i);
            let m=x[i];let v=octet(t,64+i);
            xor_laws(m,v);
        }
    }
}
// Each branch is one fresh fair bit. No unknown distribution, single-table
// equality assumption or ideal acceptance term enters this complete count.
pub open spec fn population(h:nat,p:Bits,f:spec_fn(Bits)->nat)->nat decreases h {
    if h==0 {f(p)} else {
        population((h-1) as nat,p.push(false),f)+population((h-1) as nat,p.push(true),f)
    }
}
proof fn extend(p:Bits,x:Bytes,b:bool)
    ensures swap(p.push(b),x)==swap(p,x).push(b!=bit(byte_mask(x,p.len() as int/8),p.len() as int%8))
{assert(swap(p.push(b),x)=~=swap(p,x).push(b!=bit(byte_mask(x,p.len() as int/8),p.len() as int%8)));}
pub proof fn balanced(h:nat,p:Bits,q:observer::Query,f:spec_fn(Reply)->nat)
    requires width(q)<=h+p.len(),
    ensures population(h,p,|t:Bits|f(from_bits(t,q,false)))==
        population(h,swap(p,q.plaintext),|t:Bits|f(from_bits(t,q,true))),
    decreases h,
{
    let x=q.plaintext;
    if h==0 {paired(p,q);} else {
        balanced((h-1) as nat,p.push(false),q,f);
        balanced((h-1) as nat,p.push(true),q,f);
        extend(p,x,false);extend(p,x,true);
        if bit(byte_mask(x,p.len() as int/8),p.len() as int%8) {}
    }
}
// Remote points are indexed by fixed nonce and increasing counter. The exact
// bit feed of any real or random table reproduces the parent's cipher and MAC.
pub open spec fn read_byte(b:blocks::Table,n:nat,j:int)->u8 {
    b(n,(j/64) as u32)[j%64]
}
pub open spec fn tape(b:blocks::Table,q:observer::Query)->Bits {
    Seq::new(width(q),|i:int|bit(read_byte(b,q.nonce,i/8),i%8))
}
proof fn read_octet(b:blocks::Table,q:observer::Query,j:int)
    requires 0<=j,8*j+7<width(q),
    ensures octet(tape(b,q),j)==read_byte(b,q.nonce,j)
{
    let m=read_byte(b,q.nonce,j);
    assert forall|k:int|0<=k<8 implies #[trigger] tape(b,q)[8*j+k]==bit(m,k) by {
        assert((8*j+k)/8==j && (8*j+k)%8==k) by(nonlinear_arith) requires 0<=k<8;
    }
    pack_xor(m,false,false,false,false,false,false,false,false);
}
pub open spec fn table_reply(b:blocks::Table,q:observer::Query,zero:bool)->Reply {
    let body=blocks::cipher(b,observer::Query{plaintext:Seq::new(q.plaintext.len(),|i:int|padded(q.plaintext,i,zero)),..q});
    (body,blocks::auth(b,q.nonce,q.ad,body))
}
pub proof fn actual(b:blocks::Table,q:observer::Query,z:bool)
    requires q.plaintext.len()<=blocks::provider_max(),
    ensures from_bits(tape(b,q),q,z)==table_reply(b,q,z),

{
    let t=tape(b,q);let n=q.plaintext.len();
    assert(8*(64+n)<=width(q) && 1+blocks::blocks64(n)<=4294967296nat)
        by(nonlinear_arith) requires n<=274877906879nat,blocks::blocks64(n)==(n+63)/64,width(q)==512*(1+(n+63)/64);
    assert(Seq::new(64,|i:int|octet(t,i)) =~= b(q.nonce,0)@) by {
        assert forall|i:int|0<=i<64 implies #[trigger] octet(t,i)==b(q.nonce,0)@[i] by {read_octet(b,q,i);}
    }
    assert(from_bits(t,q,z).0 =~= table_reply(b,q,z).0) by {
        assert forall|i:int|0<=i<n implies from_bits(t,q,z).0[i]==#[trigger] table_reply(b,q,z).0[i] by {
            read_octet(b,q,64+i);
            assert((64+i)/64==1+i/64 && (64+i)%64==i%64) by(nonlinear_arith);
        }
    }
}
pub proof fn sender_wire(b:blocks::Table,key:Bytes,q:observer::Query,z:bool)
    requires q.nonce==0,q.ad.len()==0,q.plaintext.len()<=blocks::provider_max(),
        forall|c:u32| (#[trigger] b(0,c))@==blocks::real_block(key,0,c),
    ensures ({
        let msg=Seq::new(q.plaintext.len(),|i:int|padded(q.plaintext,i,z));
        let r=from_bits(tape(b,q),q,z);
        r.0+wire_source::digits(r.1,16)==wire_source::seal(key,msg)
    }),
{
    let msg=Seq::new(q.plaintext.len(),|i:int|padded(q.plaintext,i,z));
    let query=observer::Query{plaintext:msg,..q};
    actual(b,q,z);blocks::ordinary(b,key,query);
}
proof fn unpack(a:bool,b:bool,c:bool,d:bool,e:bool,f:bool,g:bool,h:bool)
    ensures ({let v=pack(a,b,c,d,e,f,g,h);
        bit(v,0)==a && bit(v,1)==b && bit(v,2)==c && bit(v,3)==d &&
        bit(v,4)==e && bit(v,5)==f && bit(v,6)==g && bit(v,7)==h})
{
    assert({let v=pack(a,b,c,d,e,f,g,h);
        bit(v,0)==a && bit(v,1)==b && bit(v,2)==c && bit(v,3)==d &&
        bit(v,4)==e && bit(v,5)==f && bit(v,6)==g && bit(v,7)==h}) by(bit_vector);
}
pub proof fn bijective_octets(t:Bits,i:int)
    requires 0<=i<t.len(),t.len()%8==0,
    ensures bit(octet(t,i/8),i%8)==t[i]
{
    let j=i/8;let o=8*j;let k=i%8;
    assert(i==o+k && 0<=k<8 && o+7<t.len()) by(nonlinear_arith)
        requires i>=0,i<t.len(),t.len()%8==0,j==i/8,k==i%8,o==8*j;
    unpack(t[o],t[o+1],t[o+2],t[o+3],t[o+4],t[o+5],t[o+6],t[o+7]);
    if k==0 {} else if k==1 {} else if k==2 {} else if k==3 {}
    else if k==4 {} else if k==5 {} else if k==6 {}
}
pub proof fn unique_points(q:observer::Query,i:int,j:int)
    requires q.plaintext.len()<=blocks::provider_max(),0<=i<j<1+blocks::blocks64(q.plaintext.len()),
    ensures (q.nonce,i as u32)!=(q.nonce,j as u32)
{
    let n=q.plaintext.len();
    assert(1+(n+63)/64<=4294967296nat) by(nonlinear_arith) requires n<=274877906879nat;
}
pub proof fn resources(q:observer::Query,z:bool,n:nat,a:nat)
    requires q.plaintext.len()<=n,q.ad.len()<=a,n<=blocks::provider_max(),
    ensures ({
        let x=observer::Query{plaintext:Seq::new(q.plaintext.len(),|i:int|padded(q.plaintext,i,z)),..q};
        let op=crate::work::Op::Seal(x);
        &&& crate::work::calls(op).len()<=1+(n+63)/64
        &&& crate::work::metric(op,crate::work::Metric::Mac)<=1+(n+15)/16+(a+15)/16
        &&& crate::work::metric(op,crate::work::Metric::AuthBytes)<=a+n
        &&& crate::work::metric(op,crate::work::Metric::SealReturn)<=n+16
    }),
{}
pub open spec fn dist(a:nat,b:nat)->nat {if a>=b {(a-b) as nat} else {(b-a) as nat}}
proof fn triangle(raw:nat,zero:nat,ref_raw:nat,ref_zero:nat)
    requires ref_raw==ref_zero,
    ensures dist(raw,zero)<=dist(raw,ref_raw)+dist(zero,ref_zero),
{}
pub proof fn two_testers(h:nat,q:observer::Query,f:spec_fn(Reply)->nat,real_raw:nat,real_zero:nat)
    requires width(q)<=h,
    ensures dist(real_raw,real_zero)<=
        dist(real_raw,population(h,Seq::empty(),|t:Bits|f(from_bits(t,q,false))))+
        dist(real_zero,population(h,Seq::empty(),|t:Bits|f(from_bits(t,q,true)))),
{
    balanced(h,Seq::empty(),q,f);
    assert(swap(Seq::empty(),q.plaintext)=~=Seq::<bool>::empty());
}

pub type Local<T> = Seq<(T,nat)>;
pub type Ask<T> = spec_fn(T)->Option<observer::Query>;
pub type Test<T> = spec_fn(T,Option<(observer::Query,Reply)>)->bool;

pub open spec fn sum<T>(d:Local<T>,f:spec_fn(T)->nat)->nat decreases d.len() {
    if d.len()==0 {0} else {sum(d.drop_last(),f)+d.last().1*f(d.last().0)}
}
pub open spec fn units(h:nat)->nat decreases h {
    if h==0 {1} else {2*units((h-1) as nat)}
}
pub open spec fn vote(b:bool)->nat {if b {1} else {0}}
pub open spec fn real_vote<T>(t:T,ask:Ask<T>,test:Test<T>,b:blocks::Table,z:bool)->nat {
    match ask(t) {
        None=>vote(test(t,None)),
        Some(q)=>vote(test(t,Some((q,table_reply(b,q,z))))),
    }
}
pub open spec fn ideal_vote<T>(t:T,ask:Ask<T>,test:Test<T>,h:nat,z:bool)->nat {
    match ask(t) {
        None=>units(h)*vote(test(t,None)),
        Some(q)=>population(h,Seq::empty(),|a:Bits|vote(test(t,Some((q,from_bits(a,q,z)))))),
    }
}
pub open spec fn within<T>(d:Local<T>,ask:Ask<T>,h:nat)->bool {
    forall|i:int|0<=i<d.len() && d[i].1>0 ==> match #[trigger] ask(d[i].0) {
        None=>true,Some(q)=>width(q)<=h && q.plaintext.len()<=blocks::provider_max() && q.nonce<primitive::nonces(),
    }
}
pub open spec fn ideal<T>(d:Local<T>,keys:Local<blocks::Table>,ask:Ask<T>,test:Test<T>,h:nat,z:bool)->nat {
    sum(keys,|_:blocks::Table|1nat)*sum(d,|t:T|ideal_vote(t,ask,test,h,z))
}
pub open spec fn real<T>(d:Local<T>,keys:Local<blocks::Table>,ask:Ask<T>,test:Test<T>,h:nat,z:bool)->nat {
    units(h)*sum(d,|t:T|sum(keys,|b:blocks::Table|real_vote(t,ask,test,b,z)))
}
proof fn one_row<T>(t:T,ask:Ask<T>,test:Test<T>,h:nat)
    requires match ask(t) {None=>true,Some(q)=>width(q)<=h},
    ensures ideal_vote(t,ask,test,h,false)==ideal_vote(t,ask,test,h,true)
{
    hide(from_bits);hide(width);hide(swap);hide(population);
    if let Some(q)=ask(t) {
        let f=|r:Reply|vote(test(t,Some((q,r))));
        balanced(h,Seq::empty(),q,f);
        reveal(swap);assert(swap(Seq::empty(),q.plaintext)=~=Seq::<bool>::empty());
        assert((|a:Bits|f(from_bits(a,q,false))) =~= (|a:Bits|vote(test(t,Some((q,from_bits(a,q,false)))))));
        assert((|a:Bits|f(from_bits(a,q,true))) =~= (|a:Bits|vote(test(t,Some((q,from_bits(a,q,true)))))));
    }
}
proof fn agree<T>(d:Local<T>,l:spec_fn(T)->nat,r:spec_fn(T)->nat)
    requires forall|i:int|0<=i<d.len() && d[i].1>0 ==> #[trigger] l(d[i].0)==r(d[i].0),
    ensures sum(d,l)==sum(d,r), decreases d.len(),
{
    if d.len()>0 {
        let p=d.drop_last();
        assert forall|i:int|0<=i<p.len() && p[i].1>0 implies #[trigger] l(p[i].0)==r(p[i].0) by {assert(p[i]==d[i]);}
        agree(p,l,r);
        let (t,w)=d.last();assert(d[d.len()-1]==(t,w));
        if w>0 {assert(l(d[d.len()-1].0)==r(d[d.len()-1].0));assert(l(t)==r(t));}
        assert(w*l(t)==w*r(t)) by(nonlinear_arith) requires w==0 || l(t)==r(t);
        assert(sum(d,l)==sum(p,l)+w*l(t)); assert(sum(d,r)==sum(p,r)+w*r(t));
    }
}
pub proof fn identical<T>(d:Local<T>,ask:Ask<T>,test:Test<T>,h:nat)
    requires within(d,ask,h),
    ensures sum(d,|t:T|ideal_vote(t,ask,test,h,false))==sum(d,|t:T|ideal_vote(t,ask,test,h,true)),
{
    hide(ideal_vote);hide(width);
    let l=|t:T|ideal_vote(t,ask,test,h,false);
    let r=|t:T|ideal_vote(t,ask,test,h,true);
    assert forall|i:int|0<=i<d.len() && d[i].1>0 implies #[trigger] l(d[i].0)==r(d[i].0) by {
        one_row(d[i].0,ask,test,h);
    }
    agree(d,l,r);
}
// All four experiments use denominator mass(contexts)*mass(keys)*2^h.
// Each challenger key is sampled independently of the caller's prior history.
pub proof fn application<T>(d:Local<T>,keys:Local<blocks::Table>,ask:Ask<T>,test:Test<T>,h:nat)
    requires within(d,ask,h),
    ensures dist(real(d,keys,ask,test,h,false),real(d,keys,ask,test,h,true))<=
        dist(real(d,keys,ask,test,h,false),ideal(d,keys,ask,test,h,false))+
        dist(real(d,keys,ask,test,h,true),ideal(d,keys,ask,test,h,true)),
            ideal(d,keys,ask,test,h,false)==ideal(d,keys,ask,test,h,true),
{
    identical(d,ask,test,h);
    triangle(real(d,keys,ask,test,h,false),real(d,keys,ask,test,h,true),
             ideal(d,keys,ask,test,h,false),ideal(d,keys,ask,test,h,true));
}
}
