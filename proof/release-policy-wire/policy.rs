// Normal package.prepare manifest and package.policy wire representation.
pub mod release_policy_wire {
extern crate alloc;
use self::alloc::vec::Vec;
use vstd::prelude::*;
verus! {
pub struct Fields {
    pub pcrs:[[u8;48];3],
    pub executable:[u8;32],
    pub model:[u8;32],
    pub tokenizer:[u8;32],
}
pub open spec fn field(f:Fields,i:int)->Seq<u8>{
    if i==0{f.executable@}else if i==1{f.model@}else if i==2{f.tokenizer@}
    else if i==3{f.pcrs[0]@}else if i==4{f.pcrs[1]@}else{f.pcrs[2]@}
}
fn field_bytes(f:&Fields,i:usize)->(out:&[u8]) ensures out@==field(*f,i as int),{
    if i==0{&f.executable}else if i==1{&f.model}else if i==2{&f.tokenizer}
    else if i==3{&f.pcrs[0]}else if i==4{&f.pcrs[1]}else{&f.pcrs[2]}
}
pub open spec fn start(i:int)->int{
    if i==0{62}else if i==1{150}else if i==2{242}else if i==3{355}else if i==4{465}else{575}
}
pub open spec fn end(i:int)->int{
    if i==0{126}else if i==1{214}else if i==2{306}else if i==3{451}else if i==4{561}else{671}
}
pub open spec fn digit(v:int)->u8{if v<10{(48+v) as u8}else{(87+v) as u8}}
pub open spec fn hex(xs:Seq<u8>)->Seq<u8>{
    Seq::new(2*xs.len(),|i:int|{let b=xs[i/2] as int;digit(if i%2==0{b/16}else{b%16})})
}
fn ascii(v:u8)->(out:u8) requires v<16,ensures out==digit(v as int),{
    if v<10{48+v}else{87+v}
}
fn append_hex(out:&mut Vec<u8>,src:&[u8])
    ensures final(out)@==old(out)@+hex(src@),
{
    let ghost base=out@;let mut i=0usize;
    while i<src.len()
        invariant i<=src.len(),out@==base+hex(src@.take(i as int)),decreases src.len()-i,
    {
        let b=src[i];let hi=ascii(b/16);let lo=ascii(b%16);out.push(hi);out.push(lo);
        proof{
            let a=src@.take(i as int);let c=src@.take(i+1);
            assert(hex(a).push(hi).push(lo) =~= hex(c)) by{
                assert forall|j:int|0<=j<hex(c).len() implies #[trigger]hex(c)[j]==hex(a).push(hi).push(lo)[j] by{
                    if j<2*i{assert(0<=j/2<i);assert(a[j/2]==c[j/2]);}
                    else{assert(j/2==i && c[j/2]==b);}
                }
            }
            assert(out@ =~= base+hex(c));
        }
        i+=1;
    }
    assert(src@.take(src.len() as int) =~= src@);
}
pub open spec fn lead(i:int)->Seq<u8>{
    if i==0{b"{\n  \"manifest\": {\n    \"version\": 1,\n    \"executable_sha256\": \""@}
    else if i==1{b"\",\n    \"model_sha256\": \""@}
    else if i==2{b"\",\n    \"tokenizer_sha256\": \""@}
    else if i==3{b"\",\n    \"model_bytes\": 1192099840\n  },\n  \"pcr0\": \""@}
    else if i==4{b"\",\n  \"pcr1\": \""@}
    else{b"\",\n  \"pcr2\": \""@}
}
fn literal(i:usize)->(o:&'static [u8]) ensures o@==lead(i as int),{
    if i==0{b"{\n  \"manifest\": {\n    \"version\": 1,\n    \"executable_sha256\": \""}
    else if i==1{b"\",\n    \"model_sha256\": \""}
    else if i==2{b"\",\n    \"tokenizer_sha256\": \""}
    else if i==3{b"\",\n    \"model_bytes\": 1192099840\n  },\n  \"pcr0\": \""}
    else if i==4{b"\",\n  \"pcr1\": \""}
    else{b"\",\n  \"pcr2\": \""}
}
pub open spec fn parts(f:Fields,n:nat)->Seq<u8> decreases n{
    if n==0{Seq::empty()}else{let i=n-1;parts(f,i as nat)+lead(i)+hex(field(f,i))}
}
pub open spec fn wire(f:Fields)->Seq<u8>{parts(f,6)+b"\"\n}\n"@}
pub fn encode(f:&Fields)->(out:Vec<u8>) ensures out@==wire(*f),{
    let mut v=Vec::<u8>::new();let mut i=0usize;
    while i<6 invariant i<=6,v@==parts(*f,i as nat),decreases 6-i,{
        v.extend_from_slice(literal(i));append_hex(&mut v,field_bytes(f,i));i+=1;
    }
    v.extend_from_slice(b"\"\n}\n");v
}
pub fn recognizes(raw:&[u8],f:&Fields)->(ok:bool) ensures ok==(raw@==wire(*f)),{
    let expected=encode(f);if raw.len()!=expected.len(){return false;}
    for i in 0..raw.len() invariant raw.len()==expected.len(),expected@==wire(*f),forall|j:int|0<=j<i ==> #[trigger]raw@[j]==expected@[j],{
        if raw[i]!=expected[i]{return false;}
    }
    assert(raw@ =~= expected@);true
}
proof fn layout(f:Fields,i:int) requires 0<=i<6,
    ensures (if i==0{0int}else{end(i-1)})+lead(i).len()==start(i),start(i)+hex(field(f,i)).len()==end(i),
{
    if i==0{}else if i==1{}else if i==2{}else if i==3{}else if i==4{}else{}
}
proof fn size(f:Fields,n:nat) requires n<=6,ensures parts(f,n).len()==(if n==0{0int}else{end(n-1)}),decreases n,{
    if n>0{size(f,(n-1) as nat);layout(f,n-1);}
}
proof fn within(f:Fields,n:nat,i:int) requires n<=6,0<=i<n,
    ensures parts(f,n).subrange(start(i),end(i))==hex(field(f,i)),decreases n,
{
    let k=n-1;let p=parts(f,k as nat);let a=p+lead(k);let b=hex(field(f,k));
    size(f,k as nat);layout(f,k);layout(f,i);
    if k==i{assert((a+b).subrange(start(i),end(i)) =~= b);}
    else{within(f,k as nat,i);assert(end(i)<=p.len());assert((a+b).subrange(start(i),end(i)) =~= p.subrange(start(i),end(i)));}
}
pub proof fn project(raw:Seq<u8>,f:Fields,i:int)
    requires raw==wire(f),0<=i<6,
    ensures raw.len()==675,raw.subrange(start(i),end(i))==hex(field(f,i)),
{
    size(f,6);within(f,6,i);layout(f,i);
    assert(raw.subrange(start(i),end(i)) =~= parts(f,6).subrange(start(i),end(i)));
}
pub proof fn hex_pair(xs:Seq<u8>,i:int) requires 0<=i<xs.len(),
    ensures hex(xs).len()==2*xs.len(),hex(xs)[2*i]==digit((xs[i] as int)/16),
        hex(xs)[2*i+1]==digit((xs[i] as int)%16),
{
    assert((2*i)/2==i && (2*i+1)/2==i && (2*i)%2==0 && (2*i+1)%2==1);
}
pub proof fn hex_injective(a:Seq<u8>,b:Seq<u8>) requires hex(a)==hex(b),ensures a==b,{
    assert(hex(a).len()==2*a.len() && hex(b).len()==2*b.len());assert(a.len()==b.len());
    assert(a =~= b) by{
        assert forall|i:int|0<=i<a.len() implies #[trigger]a[i]==b[i] by{
            let x=a[i] as int;let y=b[i] as int;hex_pair(a,i);hex_pair(b,i);
            assert(hex(a)[2*i]==hex(b)[2*i] && hex(a)[2*i+1]==hex(b)[2*i+1]);
            assert(digit(x/16)==digit(y/16) && digit(x%16)==digit(y%16));
            assert(x/16==y/16 && x%16==y%16);
        }
    }
}
pub proof fn injective(a:Fields,b:Fields) requires wire(a)==wire(b),ensures a==b,{
    assert forall|i:int|0<=i<6 implies #[trigger]field(a,i)==field(b,i) by{
        project(wire(a),a,i);project(wire(a),b,i);hex_injective(field(a,i),field(b,i));
    }
    assert(a.executable@==b.executable@ && a.model@==b.model@ && a.tokenizer@==b.tokenizer@)
        by{assert(field(a,0)==field(b,0));assert(field(a,1)==field(b,1));assert(field(a,2)==field(b,2));}
    assert(a.pcrs[0]@==b.pcrs[0]@ && a.pcrs[1]@==b.pcrs[1]@ && a.pcrs[2]@==b.pcrs[2]@)
        by{assert(field(a,3)==field(b,3));assert(field(a,4)==field(b,4));assert(field(a,5)==field(b,5));}
    assert(a.executable =~= b.executable);assert(a.model =~= b.model);assert(a.tokenizer =~= b.tokenizer);
    assert(a.pcrs[0] =~= b.pcrs[0]);assert(a.pcrs[1] =~= b.pcrs[1]);assert(a.pcrs[2] =~= b.pcrs[2]);
    assert(a.pcrs =~= b.pcrs) by{
        assert forall|i:int|0<=i<3 implies #[trigger]a.pcrs[i]==b.pcrs[i] by{if i==0{}else if i==1{}else{}}
    }
}
}
}
