//! A sibling's reached first-flight payload can stop or resume an earlier partial read.
use vstd::prelude::*;
use roster::{noise,routing as r};
use crate::cursors as c;
verus! {
pub open spec fn probe(i:nat,b:nat)->c::Action{c::Action::Read(r::Read{address:i,budget:b})}
pub open spec fn resume_after(l:c::Log,n:nat,tag:u8)->Option<c::Action>{
    if l.len()==n{Some(probe(1,5))}
    else if l.len()==n+1 && (l.last().1 matches c::Reply::Read(r::Answer::Bytes(b,false)) && b.len()==5 && b[4]==tag){Some(probe(0,1))}
    else{None}
}
pub proof fn switch<P:noise::Primitives>(ss:Seq<c::Input>,bit:bool,u:c::Public,tag:u8,a:Seq<u8>,b:Seq<u8>,vote:spec_fn(c::Log)->bool)
    requires ss.len()>=2,u.cursors.contains_key(0),u.cursors.contains_key(1),
        u.cursors[0]==(r::Cursor{phase:1,offset:11}),u.cursors[1]==(r::Cursor{phase:1,offset:0}),
        c::generated::<P>(ss[0],1)==Some(a),c::generated::<P>(ss[1],1)==Some(b),a.len()>=12,b.len()>=5,
    ensures ({
        let choose=|l:c::Log|resume_after(l,u.log.len(),tag);
        let host=c::Host{choose,vote};let end=c::play::<P>(ss,bit,host,u,2);
        let first=u.log.push((probe(1,5),c::Reply::Read(r::Answer::Bytes(b.take(5),false))));
        &&& end.log==if b[4]==tag{first.push((probe(0,1),c::Reply::Read(r::Answer::Bytes(a.subrange(11,12),false))))}else{first}
        &&& end.cursors[1]==(r::Cursor{phase:1,offset:5})
        &&& end.cursors[0]==(r::Cursor{phase:1,offset:if b[4]==tag{12nat}else{11nat}})
    }),
{
    reveal_with_fuel(c::play,3);let choose=|l:c::Log|resume_after(l,u.log.len(),tag);let host=c::Host{choose,vote};
    let q=probe(1,5);let yes=c::Reply::Read(r::Answer::Bytes(b.take(5),false));
    assert(b.skip(0) =~= b);assert(c::direct::<P>(ss,bit,u,q)==yes);
    let mid=c::next(u,q,yes);assert(mid.cursors[0]==u.cursors[0]);assert(mid.cursors[1]==(r::Cursor{phase:1,offset:5}));
    assert(mid.log.last().1==yes && b.take(5)[4]==b[4]);let next=probe(0,1);
    if b[4]==tag{
        assert(a.skip(11).take(1) =~= a.subrange(11,12));
        let ans=c::Reply::Read(r::Answer::Bytes(a.subrange(11,12),false));assert(c::direct::<P>(ss,bit,mid,next)==ans);
        assert((host.choose)(mid.log)==Some(next));assert(c::play::<P>(ss,bit,host,mid,1)==c::next(mid,next,ans));
    }else{assert((host.choose)(mid.log).is_none());}
    assert(c::play::<P>(ss,bit,host,u,2)==c::play::<P>(ss,bit,host,mid,1));
}
pub open spec fn startup(l:c::Log)->Option<c::Action>{
    if l.len()==0{Some(c::Action::Start(0))}else if l.len()==1{Some(c::Action::Start(1))}
    else if l.len()==2{Some(probe(0,16565))}else if l.len()==3{Some(probe(1,16565))}
    else if l.len()==4{Some(probe(0,11))}else{None}
}
pub proof fn entry<P:noise::Primitives>(ss:Seq<c::Input>,bit:bool,a:Seq<u8>,oa:Seq<u8>,ob:Seq<u8>)
    requires ss.len()>=2,c::generated::<P>(ss[0],0)==Some(oa),c::generated::<P>(ss[1],0)==Some(ob),
        oa.len()<16565,ob.len()<16565,c::generated::<P>(ss[0],1)==Some(a),a.len()>=11,
    ensures ({
        let host=c::Host{choose:|l:c::Log|startup(l),vote:|_:c::Log|false};let u=c::play::<P>(ss,bit,host,c::initial(),5);
        &&& u.cursors.contains_key(0) && u.cursors.contains_key(1)
        &&& u.cursors[0]==(r::Cursor{phase:1,offset:11}) && u.cursors[1]==(r::Cursor{phase:1,offset:0})
        &&& u.log.len()==5 && u.log.last()==(probe(0,11),c::Reply::Read(r::Answer::Bytes(a.take(11),false)))
    }),
{
    let host=c::Host{choose:|l:c::Log|startup(l),vote:|_:c::Log|false};
    let zero=c::initial();let sa=c::Action::Start(0);let sb=c::Action::Start(1);
    let u=c::next(zero,sa,c::Reply::Started);let v=c::next(u,sb,c::Reply::Started);
    assert(c::direct::<P>(ss,bit,zero,sa)==c::Reply::Started && c::direct::<P>(ss,bit,u,sb)==c::Reply::Started);
    assert(oa.skip(0) =~= oa && ob.skip(0) =~= ob && a.skip(0) =~= a);
    let qa=probe(0,16565);let qb=probe(1,16565);
    let ra=c::Reply::Read(r::Answer::Bytes(oa,true));let rb=c::Reply::Read(r::Answer::Bytes(ob,true));
    assert(c::direct::<P>(ss,bit,v,qa)==ra);let p=c::next(v,qa,ra);
    assert(c::direct::<P>(ss,bit,p,qb)==rb);let q=c::next(p,qb,rb);
    let ask=probe(0,11);let ans=c::Reply::Read(r::Answer::Bytes(a.take(11),false));
    assert(c::direct::<P>(ss,bit,q,ask)==ans);let end=c::next(q,ask,ans);
    assert(c::play::<P>(ss,bit,host,end,0)==end);
    assert(c::play::<P>(ss,bit,host,q,1)==end);
    assert(c::play::<P>(ss,bit,host,p,2)==end);
    assert(c::play::<P>(ss,bit,host,v,3)==end);
    assert(c::play::<P>(ss,bit,host,u,4)==end);
    assert(c::play::<P>(ss,bit,host,zero,5)==end);
}
// With the same selected source, phase and offset, a sibling cannot switch the
// underlying issuer's own reply to an otherwise identical addressed demand.
pub proof fn fixed_slot<P:noise::Primitives>(left:Seq<c::Input>,right:Seq<c::Input>,u:c::Public,v:c::Public,q:r::Read,
    bit:bool,other_bit:bool,physical_left:c::Reply,physical_right:c::Reply)
    requires q.address<left.len(),q.address<right.len(),left[q.address as int]==right[q.address as int],
        u.cursors.contains_key(q.address),v.cursors.contains_key(q.address),u.cursors[q.address]==v.cursors[q.address],
        physical_left!=physical_right,
    ensures c::direct::<P>(left,bit,u,c::Action::Read(q))!=physical_left ||
        c::direct::<P>(right,other_bit,v,c::Action::Read(q))!=physical_right,
{}
}
