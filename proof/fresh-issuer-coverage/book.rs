use vstd::prelude::*;
use crate::{coverage::*,issuer::*,setup};
use confined_boundary::{binding_monitor as mon,nitro_client::{Attested,Authority,Initiator},offer,policy,preimage};
verus! {

pub struct Frozen { archive:Ghost<Seq<Issuance>> }
pub struct Session {
    archive:Ghost<Seq<Issuance>>, nonce:[u8;32],
    draw:Ghost<Seq<IssueEvent>>, tip:Ghost<Seq<IssueEvent>>, entries:Ghost<Seq<Return>>,
}
pub fn freeze(Ghost(archive):Ghost<Seq<Issuance>>)->(out:Frozen) ensures out.pre()==archive {
    Frozen{archive:Ghost(archive)}
}
impl Frozen {
    pub closed spec fn pre(&self)->Seq<Issuance>{self.archive@}
    pub fn after_draw<I:Issuer,A:Authority>(self,i:&I,nonce:[u8;32])->(out:Session)
        ensures out.before()==self.pre(),out.nonce()==nonce, out.entries().len()==0,
            out.draw()==i.activity(),out.tip()==i.activity(),out.well::<I,A>(),
    {proof {assert(i.activity().take(i.activity().len() as int) =~= i.activity());}
     Session{archive:self.archive,nonce,draw:Ghost(i.activity()),tip:Ghost(i.activity()),entries:Ghost(Seq::empty())}}
}
proof fn trans(a:Seq<IssueEvent>,b:Seq<IssueEvent>,c:Seq<IssueEvent>)
    requires prefix(a,b),prefix(b,c),ensures prefix(a,c),
{assert(c.take(a.len() as int) =~= b.take(a.len() as int));}
impl Session {
    pub closed spec fn before(&self)->Seq<Issuance>{self.archive@}
    pub closed spec fn nonce(&self)->[u8;32]{self.nonce}
    pub closed spec fn tip(&self)->Seq<IssueEvent>{self.tip@}
    pub closed spec fn draw(&self)->Seq<IssueEvent>{self.draw@}
    pub closed spec fn entries(&self)->Seq<Return>{self.entries@}
    pub open spec fn well<I:Issuer,A:Authority>(&self)->bool {
        timed(self.draw(),self.entries(),self.tip()) &&
        forall|j:int| 0<=j<self.entries().len() ==> #[trigger] self.entries()[j].observed::<I,A>()
    }
    pub fn ask<I:Issuer,A:Authority,N:Initiator>(&mut self,i:&mut I,a:&A,context:usize,
        key:[u8;32],deployment:[[u8;32];4],req:u32,rsp:u32,Ghost(measurement):Ghost<Seq<u8>>)->(out:Formation)
        requires old(self).well::<I,A>(),old(i).activity()==old(self).tip(),
            0<req<=offer::MAX_APPLICATION,0<rsp<=offer::MAX_APPLICATION,
            deployment@[3]==I::digest(preimage::configuration_input(req,rsp)),
        ensures final(self).well::<I,A>(),final(self).before()==old(self).before(),final(self).nonce()==old(self).nonce(),
            final(self).draw()==old(self).draw(),final(self).tip()==final(i).activity(),
            if out is Offered {final(self).entries().len()==old(self).entries().len()+1}
            else {final(self).entries()==old(self).entries()},
    {
        let ghost old_tip=self.tip();let ghost old_entries=self.entries();
        let (out,r)=issue_and_audit::<I,A,N>(i,a,context,self.nonce,key,deployment,req,rsp,Ghost(measurement));
        let ghost now=i.activity();
        self.tip=Ghost(now);
        proof{
            trans(self.draw(),old_tip,now);
            assert forall|j:int| 0<=j<old_entries.len() implies prefix((#[trigger]old_entries[j]).after,now) by {
                trans(old_entries[j].after,old_tip,now);
            }
        }
        if let Formation::Offered(_)=&out {
            let ghost ret=r@.unwrap();
            self.entries=Ghost(old_entries.push(ret));
            proof{
                assert(now.take(now.len() as int) =~= now);
                assert forall|j:int| 0<=j<self.entries().len() implies
                    prefix(self.draw(),(#[trigger]self.entries()[j]).before) && prefix(self.entries()[j].after,now)
                    && self.entries()[j].observed::<I,A>() by {
                    if j<old_entries.len(){assert(self.entries()[j]==old_entries[j]);}
                    else {assert(self.entries()[j]==ret);}
                }
            }
        }
        out
    }
    pub fn approve<I:Issuer,A:Authority,N:Initiator>(self,i:&I,p:&mut Attested<A,N>,expected:policy::Policy,
        bytes:&[u8],Ghost(leaves):Ghost<Set<Seq<u8>>>)->(out:(bool,Ghost<Row>))
        requires self.well::<I,A>(), i.activity()==self.tip(),
        ensures out.0==(out.1@.test.approval is Some),admissible::<I,A,N>(self.before(),out.1@),
            out.1@.test.nonce==self.nonce(),out.1@.test.offer==bytes@,out.1@.at_draw==self.draw(),
            out.1@.at_test==i.activity(),out.1@.returned==self.entries(),
    {
        let ghost h=self.before()+self.entries().map(|_:int,r:Return|r.issue);
        let (b,t)=setup::test_offer(p,expected,&self.nonce,bytes,Ghost(epochs(h)),Ghost(mon::Archive{leaves,signs:signs(h)}));
        (b,Ghost(Row{test:t@,returned:self.entries(),at_draw:self.draw(),at_test:i.activity()}))
    }
}
}
