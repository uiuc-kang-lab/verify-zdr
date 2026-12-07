//! Consume consecutive fair-word blocks from the same bounded simulator tape.
use crate::{fair_word,interval_policy};
use committed_application as committed;
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub struct Cursor<'a> {
    bits:&'a [bool],
    offset:usize,
}

impl<'a> Cursor<'a> {
    pub closed spec fn tape(&self)->Seq<bool> {self.bits@}
    pub closed spec fn position(&self)->nat {self.offset as nat}
    pub open spec fn valid(&self)->bool {self.position()<=self.tape().len()}
    pub open spec fn remaining(&self)->Seq<bool> {self.tape().skip(self.position() as int)}
    pub open spec fn ready(&self)->bool {self.position()+16<=self.tape().len()}

    pub fn new(bits:&'a [bool])->(out:Self)
        ensures out.tape()==bits@,out.position()==0,out.valid(),
    {Cursor{bits,offset:0}}

    pub fn consumed(&self)->(offset:usize)
        ensures offset==self.position(),
    {self.offset}

    /// A short suffix remains pending in its entirety.
    pub(crate) fn next(&mut self)->(out:Option<[bool;16]>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).tape()==old(self).tape(),
            out.is_some()==old(self).ready(),
            out matches Some(block) ==> ({
                &&& block@==old(self).remaining().take(16)
                &&& final(self).position()==old(self).position()+16
                &&& final(self).remaining()==old(self).remaining().skip(16)
            }),
            out.is_none() ==> *final(self)==*old(self),
    {
        let start=self.offset;
        if self.bits.len()-start<16 {return None;}
        let mut block=[false;16];
        let mut i=0usize;
        while i<16
            invariant i<=16,start==self.offset,start as nat+16<=self.bits.len(),
                forall|j:int|0<=j<i ==> #[trigger] block@[j]==self.bits@[start as int+j],
            decreases 16-i,
        {
            block[i]=self.bits[start+i];
            i+=1;
        }
        assert(block@ =~= self.remaining().take(16));
        self.offset=start+16;
        assert(self.remaining() =~= old(self).remaining().skip(16));
        Some(block)
    }
}

/// Compose the two returned word certificates across an intervening schedule
/// which leaves the same cursor in place. The calls may address different seats.
pub proof fn consecutive<'a,K:committed::Checkpoint>(
    first:interval_policy::Chosen<K>,second:interval_policy::Chosen<K>,
    before:&Cursor<'a>,between:&Cursor<'a>,after:&Cursor<'a>,
)
    requires before.ready(),between.ready(),before.tape()==between.tape(),between.tape()==after.tape(),
        between.position()==before.position()+16,after.position()==between.position()+16,
        first.word() as nat==fair_word::value(before.remaining().take(16)),
        second.word() as nat==fair_word::value(between.remaining().take(16)),
    ensures after.position()==before.position()+32,
        after.remaining()==before.remaining().skip(32),
        first.word() as nat==fair_word::value(before.remaining().subrange(0,16)),
        second.word() as nat==fair_word::value(before.remaining().subrange(16,32)),
{
    assert(before.remaining().subrange(0,16) =~= before.remaining().take(16));
    assert(before.remaining().subrange(16,32) =~= between.remaining().take(16));
    assert(before.remaining().skip(32) =~= after.remaining());
}

/// The outer option records whether a full block was available to invoke the
/// application. The inner option records the actual enabled/withheld outcome.
pub fn committed_sample<'p,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,k:usize,upper:u32,cap:u32,cursor:&mut Cursor,
)->(out:Option<(Option<committed::Outcome>,Vec<u8>,bool,Ghost<interval_policy::Chosen<K>>)>)
    requires old(cursor).valid(),old(app).valid(),old(journal).valid::<C>(),
        old(cursor).ready() ==> ({
            &&& old(app).pending(socket).is_some() && 0<k<=4 && 1<=upper<=256 && cap<=61440
            &&& old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap
        }),
    ensures final(app).valid(),final(journal).valid::<C>(),final(cursor).valid(),
        final(cursor).tape()==old(cursor).tape(),out.is_some()==old(cursor).ready(),
        out.is_none() ==> (*final(cursor)==*old(cursor) && *final(app)==*old(app) && *final(journal)==*old(journal)),
        out matches Some(result) ==> ({
            let t=result.3@;let rec=t.record();let c=rec.cut();
            &&& final(cursor).position()==old(cursor).position()+16
            &&& final(cursor).remaining()==old(cursor).remaining().skip(16)
            &&& t.valid::<C>(socket,upper,cap,k) && t.word() as nat==fair_word::value(old(cursor).remaining().take(16))
            &&& rec.result()==result.0 && rec.order()==old(app).seats()[socket as int].account()->Active_0.order()
            &&& rec.before()==old(journal).rows() && final(journal).rows()==rec.before().push(c)
            &&& c.poll==poll && c.registered(committed::response_cut_observer::registration(old(app).seats(),poll))
            &&& result.1@==c.bytes && result.2==c.reply.is_some() && result.0.is_some()==enabled
            &&& !enabled ==> c.work.unwrap().prepared()==old(app).pending(socket)
        }),
{
    let block=match cursor.next(){Some(bits)=>bits,None=>return None};
    Some(fair_word::committed_sample(app,journal,socket,enabled,poll,k,upper,cap,&block))
}

}
