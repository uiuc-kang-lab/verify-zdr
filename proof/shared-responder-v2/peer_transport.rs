//! Deliver a quota from one returned source prefix to one addressed registered peer.
use application_frame::{ReadStatus,Transfer};
use confined_boundary::{effects::measured_prelude::owned::{ExternalClient,ExternalInitiator},noise_nk as nk};
use crate::registered_peer_reader::PeerReader;
use vstd::prelude::*;

verus! {
pub struct PeerTransport<'run,K:nk::Primitives> {
    available:Vec<u8>,
    peer:PeerReader<'run,K>,
}
impl<'run,K:nk::Primitives> PeerTransport<'run,K> {
    pub closed spec fn source(&self)->Seq<u8> {self.available@}
    pub closed spec fn peer(&self)->PeerReader<'run,K> {self.peer}
    pub open spec fn valid(&self)->bool {
        &&& self.peer().valid()
        &&& self.peer().address()==self.peer().origin().address().0
        &&& self.peer().prefix().len()<=self.source().len()<=52
        &&& self.peer().prefix()==self.source().take(self.peer().prefix().len() as int)
    }
    pub fn new(ctx:usize,bytes:Vec<u8>,peer:ExternalInitiator<'run,K>)->(out:Option<Self>)
        requires peer.start().generated(),
        ensures out.is_some()==(ctx==peer.address().0 && bytes.len()<=52),
            out matches Some(t) ==> t.valid() && t.source()==bytes@ && t.peer().origin()==peer
                && t.peer().address()==ctx && t.peer().prefix().len()==0 && t.peer().state()==ReadStatus::Need(4),
    {
        let reader=PeerReader::new(peer);
        if ctx!=reader.context() || bytes.len()>52{return None;}
        assert(bytes@.take(0) =~= reader.prefix());
        Some(Self{available:bytes,peer:reader})
    }
    /// No read return is generated when the addressed receiver has no available byte.
    pub fn read(&mut self,ctx:usize,quota:usize)->(n:usize)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).source()==old(self).source(),
            final(self).peer().origin()==old(self).peer().origin(),
            final(self).peer().address()==old(self).peer().address(),
            n==match old(self).peer().state() {
                ReadStatus::Need(d) if ctx==old(self).peer().address() =>
                    vstd::math::min(vstd::math::min(d as int,quota as int),old(self).source().len()-old(self).peer().prefix().len()) as usize,
                _=>0,
            },
            n==0 ==> *final(self)==*old(self),
            final(self).peer().prefix().len()==old(self).peer().prefix().len()+n,
    {
        if ctx!=self.peer.context(){return 0;}
        let ReadStatus::Need(demand)=self.peer.status() else{return 0;};
        let start=self.peer.received_len();
        let allowed=if demand<quota{demand}else{quota};
        let left=self.available.len()-start;
        let n=if left<allowed{left}else{allowed};
        if n==0{return 0;}
        let part=&self.available[start..start+n];
        let accepted=self.peer.receive(ctx,Transfer::Progress(part));
        assert(accepted);
        assert(self.peer.prefix() =~= self.available@.take((start+n) as int));
        n
    }
    /// Permanently withhold the rest of this prefix when stopping a pending peer read.
    pub fn stop(&mut self,ctx:usize)->(applied:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).source()==old(self).source(),final(self).peer().prefix()==old(self).peer().prefix(),
            final(self).peer().origin()==old(self).peer().origin(),final(self).peer().address()==old(self).peer().address(),
            applied==(ctx==old(self).peer().address() && old(self).peer().state() is Need),
            applied ==> final(self).peer().state()==ReadStatus::Stopped && !final(self).peer().armed(),
            !applied ==> *final(self)==*old(self),
    {self.peer.receive(ctx,Transfer::Stopped)}

    pub fn complete(&mut self,ctx:usize)->(out:Option<([u8;32],[u8;32],ExternalClient<'run,K>)>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).source()==old(self).source(),
            final(self).peer().prefix()==old(self).peer().prefix(),final(self).peer().origin()==old(self).peer().origin(),
            final(self).peer().address()==old(self).peer().address(),out.is_some()==old(self).peer().eligible(ctx),
            old(self).source().len()<52 ==> out.is_none(),
            out matches Some((send,receive,c)) ==> ({
                let p=old(self).peer().origin();let (_,_,first)=p.delivery();
                &&& final(self).peer().state()==ReadStatus::Taken && !final(self).peer().armed()
                &&& old(self).peer().prefix()==old(self).source() && old(self).source().len()==52
                &&& c.ready() && c.originated() && c.address()==p.address()
                &&& c.local().send_key()==send@ && c.local().receive_key()==receive@
                &&& c.link()==(p.start().binding(),seq![first@,old(self).source().skip(4)])
            }),
    {
        let out=self.peer.complete(ctx);
        if out.is_some() {
            proof {
                assert(ctx==old(self).peer().origin().address().0);
                assert(ctx==old(self).peer().address() && old(self).peer().state()==ReadStatus::Ready);
                assert(old(self).peer().prefix().len()==52);
                assert(old(self).source().len()==52);
                assert(old(self).peer().prefix() =~= old(self).source());
            }
        }
        out
    }
}
}
