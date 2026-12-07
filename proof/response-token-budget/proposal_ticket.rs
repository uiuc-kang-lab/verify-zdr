//! Evidence from one invocation of the policy that uses a registered watch and public fallback table.
use super::*;
use crate::{causal_proposal::{self,Binding,Proposal,Words},returned_calibration};

verus! {

pub ghost struct Details<K:committed::Checkpoint,S> {
    pub start:Position<S,Right<K>>, pub end:Position<S,Right<K>>,
    pub record:DecisionRecord<K>, pub row:Row, pub binding:Option<Binding>,
    pub before_words:Seq<u16>, pub after_words:Seq<u16>, pub drawn:Option<u16>,
    pub fallback:Option<WeightedTicket<K,S>>,
}

/// Only submission issues this capture. The inspected details do not provide
/// a constructor for a new capture.
pub ghost struct Call<K:committed::Checkpoint,S> {
    details:Details<K,S>,
}

impl<K:committed::Checkpoint,S> Call<K,S> {
    pub closed spec fn view(self)->Details<K,S> {self.details}
    pub open spec fn certified<C:Primitives>(self,p:&weighted::Policy,s:usize)->bool {
        let t=self.view();let r=t.record;let c=r.cut();
        &&& r.valid::<C>() && r.cap()==p.cap() && r.decision().socket()==s && c.socket==s && c.count==Some(4usize)
        &&& t.row==obs::right(c) && r.before()==t.start.1 && t.end.1==t.start.1.push(c)
        &&& t.drawn.is_some()==t.binding.is_none() && t.fallback.is_some()==t.drawn.is_some()
        &&& t.binding matches Some((o,_,_,_)) ==> (o==r.order() && r.decision().body()==Some(0u32)
            && t.after_words==t.before_words && c.bytes==if c.initial_header(){crate::full_record::header(0)}else{Seq::empty()})
        &&& t.fallback matches Some(ticket) ==> (ticket.sound::<C>(p) && ticket.start()==t.start && ticket.end()==t.end
            && ticket.record()==r && t.drawn==Some(ticket.word()) && t.after_words==t.before_words.push(ticket.word()))
    }
}

/// Preserve both actual session values and both recorder prefixes. Only a
/// branch that drew a word produces a WeightedTicket for that exact word.
pub fn submit<'r,'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>,W:Words>(
    plan:Proposal<'p,'a>,app:&mut committed::Sessions<'r,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,enabled:bool,poll:Option<usize>,words:&mut W,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<Call<K,TargetState<'r,C,G,R,K,P>>>))
    requires plan.ready(),old(app).valid(),old(journal).valid::<C>(),old(app).pending(plan.socket()).is_some(),
        ({
            let order=old(app).seats()[plan.socket() as int].account()->Active_0.order();
            &&& order.ep().response==plan.policy().cap() && plan.attached(order,old(app).log())
        }),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let capture=out.3@;let t=capture.view();let r=t.record;let c=r.cut();
        &&& capture.certified::<C>(plan.policy(),plan.socket())
        &&& t.start==(*old(app),old(journal).rows()) && t.end==(*final(app),final(journal).rows())
        &&& t.before_words==old(words).history() && t.after_words==final(words).history()
        &&& t.binding==plan.binding() && r.order()==old(app).seats()[plan.socket() as int].account()->Active_0.order()
        &&& t.binding matches Some((_,prefix,_,_)) ==> prefix.is_prefix_of(old(app).log())
        &&& r.result()==out.0 && out.0.is_some()==enabled && c.poll==poll && c.bytes==out.1@ && c.reply.is_some()==out.2
        &&& round_law::returned(t.row,plan.socket(),out.1@,poll,out.2)
        &&& c.reply matches Some(v) ==> (v.valid::<C>() && poll==Some(v.order().socket())
            && t.row.1.1==Some((v.order().home(),v.response().produced().bytes())))
    }),
{
    let ghost p=plan.policy();
    let ghost binding=plan.binding();
    let ghost start=(*app,journal.rows());
    let ghost before_words=words.history();
    let (result,bytes,delivered,Ghost(record),Ghost(drawn))=
        causal_proposal::submit(plan,app,journal,enabled,poll,words);
    let ghost end=(*app,journal.rows());
    let ghost fallback=match drawn {
        Some(word)=>Some(WeightedTicket{start,end,record,word,table:p.tickets(),cap:p.cap(),lengths:p.support().lengths()}),
        None=>None,
    };
    let ghost details=Details{start,end,record,row:obs::right(record.cut()),binding,before_words,
        after_words:words.history(),drawn,fallback};
    (result,bytes,delivered,Ghost(Call{details}))
}

pub type Calls<K,S> = spec_fn(nat,nat)->Call<K,S>;

pub open spec fn tickets<K:committed::Checkpoint,S>(calls:Calls<K,S>)->returned_calibration::Target<K,S> {
    |block:nat,word:nat|calls(block,word).view().fallback.unwrap()
}

/// Enumerate genuine fallback calls at the predeclared socket, once per word
/// per block. This requires a complete conditional fallback population; a
/// covered cancellation has no word, and missing calls cannot fill holes.
pub proof fn uniform_fallback<C:Primitives,K:committed::Checkpoint,S>(calls:Calls<K,S>,p:&weighted::Policy,s:usize,q:nat)
    requires forall|j:nat,i:nat|j<q && i<65536 ==> ({
        let t=#[trigger] calls(j,i); t.certified::<C>(p,s) && t.view().drawn==Some(i as u16)
    }),
    ensures returned_calibration::uniform::<C,K,S>(tickets(calls),p,q,s),
{
    let ts=tickets(calls);
    assert forall|j:nat,i:nat|j<q && i<65536 implies ({
        let t=#[trigger] ts(j,i);t.sound::<C>(p) && t.word()==i as u16 && t.record().cut().socket==s
    }) by {
        let captured=calls(j,i);
        assert(captured.view().fallback.is_some());
    }
}

}
