use vstd::prelude::*;
use crate::{combination as c, physical_point as raw};
verus! {

pub struct Jacobian { pub x:int, pub y:int, pub z:int }
pub type Point=Option<(int,int)>;
pub open spec fn be(bytes:Seq<u8>)->int decreases bytes.len() {
    if bytes.len()==0 {0} else {256*be(bytes.drop_last())+bytes.last() as int}
}
pub open spec fn bezout(n:int,s:int,w:int,k:int)->bool {s*w==1+k*n}
pub open spec fn reciprocal(n:int,s:int,w:int)->bool {
    0<w<n && exists|k:int| #[trigger] bezout(n,s,w,k)
}
pub open spec fn inverse(n:int,s:int)->int {choose|w:int| reciprocal(n,s,w)}
proof fn unique(n:int,s:int,w:int)
    requires n>1,reciprocal(n,s,w)
    ensures inverse(n,s)==w
{
    let v=inverse(n,s);
    assert(exists|x:int| reciprocal(n,s,x));
    assert(reciprocal(n,s,v));
    let k=choose|k:int| #[trigger] bezout(n,s,w,k);
    let h=choose|h:int| #[trigger] bezout(n,s,v,h);
    assert(v==w+(h*w-k*v)*n) by(nonlinear_arith)
        requires s*w==1+k*n,s*v==1+h*n;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(v,n,h*w-k*v,w);
    vstd::arithmetic::div_mod::lemma_small_mod(v as nat,n as nat);
}
pub open spec fn point(p:int,v:Jacobian)->Point {
    if v.z==0 {None} else {
        let i=inverse(p,v.z);
        Some(((v.x*i*i)%p,(v.y*i*i*i)%p))
    }
}
pub open spec fn representation(p:int,m:raw::Coordinates<Jacobian,Point>)->bool {
    forall|v:Jacobian| #[trigger] (m.ok)(v) ==> 0<=v.x<p && 0<=v.y<p && 0<=v.z<p && (m.view)(v)==point(p,v)
}
// The finite alternatives carry the original Euclidean witnesses at the
// square/coordinate and order reductions. Infinity exits before division.
pub enum Affine {
    Infinity,
    Unit { reduced:int, order_q:int },
    Nonunit { inverse_z:int, square:int, square_q:int, x:int, field_q:int, reduced:int, order_q:int },
}
pub open spec fn follows(p:int,n:int,v:Jacobian,call:Affine)->bool {
    match call {
        Affine::Infinity=>v.z==0,
        Affine::Unit{reduced,order_q}=> v.z==1 && 0<=reduced<n && v.x==order_q*n+reduced,
        Affine::Nonunit{inverse_z,square,square_q,x,field_q,reduced,order_q}=>
            1<v.z<p && reciprocal(p,v.z,inverse_z)
            && 0<=square<p && inverse_z*inverse_z==square_q*p+square
            && 0<=x<p && v.x*square==field_q*p+x
            && 0<=reduced<n && x==order_q*n+reduced,
    }
}
pub open spec fn status(call:Affine,r:int)->int {
    match call {
        Affine::Infinity=>-1,
        Affine::Unit{reduced,..} | Affine::Nonunit{reduced,..}=> if reduced==r {1} else {0},
    }
}
pub open spec fn expected_status(n:int,r:int,k:Point)->int {
    match k {None=>-1,Some((x,_))=>if x%n==r {1} else {0}}
}
proof fn affine(p:int,n:int,v:Jacobian,call:Affine,r:int)
    requires p>1,n>1,0<=v.x<p,follows(p,n,v,call)
    ensures status(call,r)==expected_status(n,r,point(p,v))
{
    match call {
        Affine::Infinity=>{},
        Affine::Unit{reduced,order_q}=>{
            assert(reciprocal(p,1,1)) by {assert(bezout(p,1,1,0));}
            unique(p,1,1);
            vstd::arithmetic::div_mod::lemma_small_mod(v.x as nat,p as nat);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(v.x,n,order_q,reduced);
        },
        Affine::Nonunit{inverse_z,square,square_q,x,field_q,reduced,order_q}=>{
            unique(p,v.z,inverse_z);
            let factor=v.x*square_q+field_q;
            assert(v.x*inverse_z*inverse_z==factor*p+x) by(nonlinear_arith)
                requires inverse_z*inverse_z==square_q*p+square, v.x*square==field_q*p+x,
                         factor==v.x*square_q+field_q;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(v.x*inverse_z*inverse_z,p,factor,x);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x,n,order_q,reduced);
        },
    }
}
pub proof fn native_verified_status(o:c::Group<Point>,m:raw::Coordinates<Jacobian,Point>,unused:Jacobian,
        p:int,n:int,bs:Seq<u8>,r:int,s:int,w:int,u1:int,u2:int,k1:int,k2:int,
        n1:nat,n2:nat,w1:nat,w2:nat,gs:Seq<int>,qs:Seq<int>,l1:nat,l2:nat,call:Affine)
    requires 1<n<p,bs.len()==48,0<r<n,0<s<n, reciprocal(n,s,w),
             c::laws(o), raw::operations(m,o), representation(p,m),
             0<=u1<n,0<=u2<n,be(bs)*w==k1*n+u1,r*w==k2*n+u2,
             c::returned(u1,n1,w1,gs,l1),c::returned(u2,n2,w2,qs,l2),
             follows(p,n,raw::returned_point(m,qs,gs,unused),call)
    ensures ({
        let inv=inverse(n,s);
        let k=(o.basis)((be(bs)*inv)%n,(r*inv)%n);
        &&& point(p,raw::returned_point(m,qs,gs,unused))==k
        &&& status(call,r)==expected_status(n,r,k)
        &&& (status(call,r)==1 <==> exists|x:int,y:int| k==Some((x,y)) && x%n==r)
        &&& (status(call,r)==-1 <==> k.is_none())
    })
{
    let e=be(bs);
    c::ecdsa_point_at_affine_call(o,(m.view)(unused),n,e,r,w,u1,u2,k1,k2,n1,n2,w1,w2,gs,qs,l1,l2);
    c::recoded(u1,n1,w1,gs,l1); c::recoded(u2,n2,w2,qs,l2);
    raw::returned_coordinates(m,o,qs,gs,unused);
    unique(n,s,w);
    let out=raw::returned_point(m,qs,gs,unused);
    affine(p,n,out,call,r);
    let k=point(p,out);
    match k {
        Some((x,y))=>{ if x%n==r {assert(k==Some((x,y)));} },
        None=>{},
    }
}
}
