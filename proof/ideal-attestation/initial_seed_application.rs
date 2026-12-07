// The public exporter and the private initializer meet only inside proof state.
pub mod initial_application {
use super::*;
use causal_coin_tree::fair;
use device_prefix::Own;
use device_prefix::endpoints::{End,Prefix};
use multi_context as mc;
use packet_environment::PacketPort;
use packet_reduction::Seed;
use public_context as pc;
use query_driver::Snapshot;
use reached_application::Side;
use reached_driver::Row;
use recorded_setup_export::{self as exp,Document,LabelCodec,PublicRow};
use represented_rows as rows;
use represented_setup::{self as rep,Signature};
use sequential_driver::{self as seq,Draw,Reached};
use setup_population::{self as pop,Plan};
use setup_population_application::{self as actual,Mark,Record};
use trial_sampling::copies;
use unconditioned_runtime::Gate;
verus! {

pub ghost struct Initial<V,G>{pub visible:PublicRow<V>,pub seed:Seed<G>}
pub open spec fn from_document<V,G,C:LabelCodec<V>>(d:&Document,seed:Seed<G>)->Initial<V,G>{
    Initial{visible:exp::public_row::<V,C>(*d),seed}
}
// The normalized version of #313's reconstruction depends only on its public
// decoded values, irrespective of Vec allocation identity in the document.
pub open spec fn rebuilt<V,P:PacketPort>(e:usize,c:usize,i:Initial<V,P::State>)->Row<V,P::State>{
    let a=i.visible.transcript.attempts;
    let (s,q)=unconditioned_packet::replay(Snapshot::empty(e,c),Seq::empty(),reached_driver::commands(exp::orders(a)));
    let g=pc::evolution(P::game(),i.seed,exp::packets(a)).0;
    Row{start:(i.visible.history,s,g),prefix:q,ready:a.len()>0 && a.last().result==mc::ResultCode::Ready}
}
pub proof fn document_replay<V,P:PacketPort,C:LabelCodec<V>>(e:usize,c:usize,d:&Document,seed:Seed<P::State>)
    ensures rebuilt::<V,P>(e,c,from_document::<V,P::State,C>(d,seed))==exp::reconstructed::<V,P,C>(e,c,seed,d),
{}
pub open spec fn signature<V,P:PacketPort>(e:usize,c:usize,i:Initial<V,P::State>,strict:bool)->Signature<V,P::State>{
    let z=rebuilt::<V,P>(e,c,i).start;let t=i.visible.transcript;
    Signature{attempts:t.attempts,end:t.end,history:i.visible.history,handoff:i.visible.handoff,
        residual:if strict || i.visible.handoff{Some((z.1,z.2))}else{None}}
}
// A source binds only public observations and its private pre-execution seed.
// The real implementation retains the reached object from that same call.
pub trait Source<V,F,P:PacketPort,R:Gate<V,F>> {
    type Entropy;
    type Authority:pc::Issuer;
    type Script:mc::Policy;
    type Format:seq::Label<V,F,R>;
    type Codec:LabelCodec<V>;
    spec fn policy()->Self::Script;
    spec fn limit()->usize;
    spec fn initial(x:Self::Entropy)->Seed<P::State>;
    spec fn public(x:Self::Entropy)->PublicRow<V>;
    fn acquire(x:&Self::Entropy)->(out:(Reached<V,P>,Document))
        ensures ({
            let (r,d)=out;
            &&& r.follows::<F,R,Self::Script,Self::Format>(&Self::policy(),Self::limit(),R::config().e,R::config().c)
            &&& mc::sourced::<Self::Authority>(r.record().attempts@)
            &&& r.seed()==Self::initial(*x) && exp::public_row::<V,Self::Codec>(d)==Self::public(*x)
            &&& d.encodes::<V,Self::Codec>(seq::visible(&r.record()),r.row().start.0,R::handoff(r.row().start.0))
        });
}
pub open spec fn input<V,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(x:O::Entropy)->Initial<V,P::State>{
    Initial{visible:O::public(x),seed:O::initial(x)}
}
pub struct Derived<O>{tag:Ghost<O>}
impl<V,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>> Draw<V,F,P,R> for Derived<O>{
    type Entropy=O::Entropy; type Authority=O::Authority;type Script=O::Script;type Format=O::Format;
    open spec fn policy()->Self::Script{O::policy()}
    open spec fn limit()->usize{O::limit()}
    open spec fn project(x:Self::Entropy)->Row<V,P::State>{rebuilt::<V,P>(R::config().e,R::config().c,input::<V,F,P,R,O>(x))}
    fn draw(x:&Self::Entropy)->(out:Reached<V,P>){
        let (r,d)=O::acquire(x);
        proof{
            exp::restore::<V,F,P,R,O::Codec>(&r,&d,R::config().e,R::config().c,O::limit() as nat);
            document_replay::<V,P,O::Codec>(R::config().e,R::config().c,&d,r.seed());
            assert(from_document::<V,P::State,O::Codec>(&d,r.seed())==input::<V,F,P,R,O>(*x));
        }
        r
    }
}
pub open spec fn recorded<V,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(xs:Law<O::Entropy>,rs:Seq<Reached<V,P>>,ds:Seq<Document>)->bool{
    &&& xs.len()==rs.len() && exp::paired::<V,F,P,R,O::Codec>(rs,ds)
    &&& forall|i:int|0<=i<xs.len() ==> ({
        let r=#[trigger]rs[i];let x=xs[i].0;
        &&& r.follows::<F,R,O::Script,O::Format>(&O::policy(),O::limit(),R::config().e,R::config().c)
        &&& mc::sourced::<O::Authority>(r.record().attempts@) && r.seed()==O::initial(x)
        &&& exp::public_row::<V,O::Codec>(ds[i])==O::public(x)
    })
}
// Actual one-pass provider route for all occurrence weights, including zero.
// The output has exactly the existing public document and sealed reached type.
pub fn collect<V,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(xs:&[O::Entropy])->(out:exp::Batch<V,P>)
    ensures forall|weights:Seq<nat>|weights.len()==xs.len() ==> #[trigger]recorded::<V,F,P,R,O>(
        actual::weighted_tickets(xs@,weights),out.reached@,out.documents@),
{
    let mut rs:Vec<Reached<V,P>>=Vec::new();let mut ds:Vec<Document>=Vec::new();let mut k=0;
    while k<xs.len() invariant rs.len()==k,ds.len()==k,k<=xs.len(),
        exp::paired::<V,F,P,R,O::Codec>(rs@,ds@),
        forall|i:int|0<=i<k ==> ({
            let r=#[trigger]rs@[i];let x=xs@[i];
            &&& r.follows::<F,R,O::Script,O::Format>(&O::policy(),O::limit(),R::config().e,R::config().c)
            &&& mc::sourced::<O::Authority>(r.record().attempts@) && r.seed()==O::initial(x)
            &&& exp::public_row::<V,O::Codec>(ds@[i])==O::public(x)
        }),
        decreases xs.len()-k,
    {
        let ghost earlier=rs@;let ghost docs=ds@;let (r,d)=O::acquire(&xs[k]);rs.push(r);ds.push(d);
        proof{
            assert forall|i:int|0<=i<rs.len() implies (#[trigger]ds@[i]).encodes::<V,O::Codec>(
                seq::visible(&rs@[i].record()),rs@[i].row().start.0,R::handoff(rs@[i].row().start.0)) by{
                if i<earlier.len(){assert(earlier[i]==rs@[i] && docs[i]==ds@[i]);}
            }
        } k+=1;
    }
    proof{
        assert forall|weights:Seq<nat>|weights.len()==xs.len() implies #[trigger]recorded::<V,F,P,R,O>(
            actual::weighted_tickets(xs@,weights),rs@,ds@) by{
            let law=actual::weighted_tickets(xs@,weights);
            assert forall|i:int|0<=i<law.len() implies ({
                let r=#[trigger]rs@[i];let x=law[i].0;
                &&& r.follows::<F,R,O::Script,O::Format>(&O::policy(),O::limit(),R::config().e,R::config().c)
                &&& mc::sourced::<O::Authority>(r.record().attempts@) && r.seed()==O::initial(x)
                &&& exp::public_row::<V,O::Codec>(ds@[i])==O::public(x)
            }) by{assert(law[i].0==xs@[i]);}
        }
    }
    exp::Batch{reached:rs,documents:ds}
}
// An executable specialization of the original #313 batch acquisition. Only
// agreement of its observed public output with the selected source remains.
pub fn collect_initializers<V,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(xs:&[O::Entropy],
    tickets:Vec<exp::Ticket<O::Authority,P>>,policy:&O::Script,limit:usize,e:usize,c:usize)->(out:exp::Batch<V,P>)
    requires xs.len()==tickets.len(),*policy==O::policy(),limit==O::limit(),e==R::config().e,c==R::config().c,
        forall|i:int|0<=i<tickets.len() ==> exp::usable(#[trigger]tickets@[i],limit) &&
            O::initial(xs@[i])==(Seed{inner:tickets@[i].port.state(),words:tickets@[i].words@}),
    ensures exp::paired::<V,F,P,R,O::Codec>(out.reached@,out.documents@),out.reached.len()==xs.len(),
        forall|weights:Seq<nat>|weights.len()==xs.len() &&
            (forall|i:int|0<=i<xs.len() ==> exp::public_row::<V,O::Codec>(#[trigger]out.documents@[i])==O::public(xs@[i])) ==>
            #[trigger]recorded::<V,F,P,R,O>(actual::weighted_tickets(xs@,weights),out.reached@,out.documents@),
{
    let ghost inputs=tickets@;
    let batch=exp::collect::<V,F,P,O::Authority,R,O::Script,O::Format,O::Codec>(tickets,policy,limit,e,c);
    proof{
        assert forall|weights:Seq<nat>|weights.len()==xs.len() &&
            (forall|i:int|0<=i<xs.len() ==> exp::public_row::<V,O::Codec>(#[trigger]batch.documents@[i])==O::public(xs@[i]))
            implies #[trigger]recorded::<V,F,P,R,O>(actual::weighted_tickets(xs@,weights),batch.reached@,batch.documents@) by{
            let law=actual::weighted_tickets(xs@,weights);let rs=batch.reached@;let ds=batch.documents@;
            assert forall|i:int|0<=i<law.len() implies ({
                let r=#[trigger]rs[i];let x=law[i].0;
                &&& r.follows::<F,R,O::Script,O::Format>(policy,limit,e,c) && mc::sourced::<O::Authority>(r.record().attempts@)
                &&& r.seed()==O::initial(x) && exp::public_row::<V,O::Codec>(ds[i])==O::public(x)
            }) by{assert(law[i].0==xs@[i]);assert(exp::usable(inputs[i],limit));}
        }
    }
    batch
}
pub proof fn restore_capture<V,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(xs:Law<O::Entropy>,rs:Seq<Reached<V,P>>,ds:Seq<Document>)
    requires recorded::<V,F,P,R,O>(xs,rs,ds),
    ensures actual::captures::<V,F,P,R,Derived<O>>(xs,rs),
        forall|i:int|0<=i<xs.len() ==> #[trigger]rebuilt::<V,P>(R::config().e,R::config().c,input::<V,F,P,R,O>(xs[i].0))==rs[i].row(),
{
    assert forall|i:int|0<=i<xs.len() implies <Derived<O> as Draw<V,F,P,R>>::project(xs[i].0)==
        #[trigger]exp::reconstructed::<V,P,O::Codec>(R::config().e,R::config().c,O::initial(xs[i].0),&ds[i]) by{
        assert(exp::public_row::<V,O::Codec>(ds[i])==O::public(xs[i].0));
        document_replay::<V,P,O::Codec>(R::config().e,R::config().c,&ds[i],O::initial(xs[i].0));
    }
    exp::capture::<V,F,P,R,Derived<O>,O::Codec>(xs,rs,ds,|x:O::Entropy|O::initial(x));
    assert forall|i:int|0<=i<xs.len() implies #[trigger]rebuilt::<V,P>(R::config().e,R::config().c,input::<V,F,P,R,O>(xs[i].0))==rs[i].row() by{
        assert(rs[i].row()==<Derived<O> as Draw<V,F,P,R>>::project(xs[i].0));
    }
}
// Deterministic optional aggregation after reconstruction. All resulting
// protected fields are computed; no table of independently chosen final rows.
pub open spec fn add_row<X>(xs:Law<X>,x:X,m:nat)->Law<X> decreases xs.len(){
    if m==0{xs}else if xs.len()==0{seq![(x,m)]}else if xs.last().0==x{xs.drop_last().push((x,xs.last().1+m))}
    else{add_row(xs.drop_last(),x,m).push(xs.last())}
}
pub open spec fn compact<X>(xs:Law<X>)->Law<X> decreases xs.len(){
    if xs.len()==0{Seq::empty()}else{add_row(compact(xs.drop_last()),xs.last().0,xs.last().1)}
}
proof fn pushed<X>(xs:Law<X>,r:(X,nat),k:X) ensures rows::atom(xs.push(r),k)==rows::atom(xs,k)+if r.0==k{r.1}else{0nat},
{assert(xs.push(r).drop_last() =~= xs);}
proof fn added<X>(xs:Law<X>,x:X,m:nat,k:X)
    ensures rows::atom(add_row(xs,x,m),k)==rows::atom(xs,k)+if x==k{m}else{0nat},decreases xs.len(),
{
    if m>0{if xs.len()==0{let empty=Seq::empty();assert(seq![(x,m)] =~= empty.push((x,m)));pushed(empty,(x,m),k);}
        else{let p=xs.drop_last();if xs.last().0==x{pushed(p,(x,xs.last().1+m),k);}
            else{added(p,x,m,k);pushed(add_row(p,x,m),xs.last(),k);}}}
}
pub proof fn compact_law<X>(xs:Law<X>) ensures rows::histogram(xs,compact(xs)),decreases xs.len(){
    if xs.len()>0{let p=xs.drop_last();let (x,m)=xs.last();compact_law(p);
        assert forall|k:X|#[trigger]rows::atom(xs,k)==#[trigger]rows::atom(compact(xs),k) by{added(compact(p),x,m,k);assert(rows::atom(p,k)==rows::atom(compact(p),k));}
    }
}
pub proof fn mapped<X,Y>(xs:Law<X>,f:spec_fn(X)->Y)
    ensures pushforward(xs,f)==xs.map(|_:int,v:(X,nat)|(f(v.0),v.1)),decreases xs.len(),
{
    if xs.len()>0{let p=xs.drop_last();mapped(p,f);let out=pushforward(xs,f);
        assert(out.drop_last() =~= pushforward(p,f));
        assert(out =~= xs.map(|_:int,v:(X,nat)|(f(v.0),v.1))) by{
            assert forall|i:int|0<=i<xs.len() implies #[trigger]out[i]==(f(xs[i].0),xs[i].1) by{
                if i<p.len(){assert(out[i]==pushforward(p,f)[i]);}else{assert(xs[i]==xs.last());}
            }
        }
    }else{assert(pushforward(xs,f) =~= xs.map(|_:int,v:(X,nat)|(f(v.0),v.1)));}
}
proof fn histogram_map<X,Y>(a:Law<X>,b:Law<X>,f:spec_fn(X)->Y)
    requires rows::histogram(a,b),ensures rows::histogram(pushforward(a,f),pushforward(b,f)),
{
    let x=pushforward(a,f);let y=pushforward(b,f);
    assert forall|k:Y|#[trigger]rows::atom(x,k)==#[trigger]rows::atom(y,k) by{
        let check=|v:Y|if v==k{1nat}else{0nat};let hit=|v:X|check(f(v));
        rows::integrate(a,b,hit);weighted_push(a,f,check);weighted_push(b,f,check);
        atom_test(x,k);atom_test(y,k);
    }
}
proof fn atom_test<X>(xs:Law<X>,k:X) ensures rows::atom(xs,k)==expectation(xs,|x:X|if x==k{1nat}else{0nat}),decreases xs.len(),
{if xs.len()>0{atom_test(xs.drop_last(),k);}}
pub open spec fn table<V,P:PacketPort>(e:usize,c:usize,priors:Law<Initial<V,P::State>>,strict:bool,merge:bool)->Law<Signature<V,P::State>>{
    let raw=pushforward(priors,|i:Initial<V,P::State>|signature::<V,P>(e,c,i,strict));if merge{compact(raw)}else{raw}
}
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
pub ghost struct Evidence<V,P:PacketPort>{
    pub priors:Law<Initial<V,P::State>>,pub documents:Seq<Document>,pub runs:Seq<Reached<V,P>>,
    pub right:Law<Signature<V,P::State>>,pub plan:Plan<Signature<V,P::State>,Signature<V,P::State>,Mark<V>>,
    pub decode:spec_fn(Seq<V>,V)->mc::PublicAttempt,pub reason:spec_fn(Seq<V>)->mc::End,pub strict:bool,pub merge:bool,pub scale:nat,
}
impl<V,P:PacketPort> Evidence<V,P>{
    pub open spec fn view(self,e:usize,c:usize)->rep::Witness<V,P>{
        rep::Witness{runs:self.runs,left:table::<V,P>(e,c,self.priors,self.strict,self.merge),right:self.right,
            plan:self.plan,decode:self.decode,reason:self.reason,strict:self.strict,scale:self.scale}
    }
}
pub open spec fn initial_words<V,P:PacketPort>(w:Evidence<V,P>,n:nat)->bool{
    forall|j:int|0<=j<w.priors.len() && (#[trigger]w.priors[j]).1>0 && w.priors[j].0.visible.handoff && n>0 ==>
        w.priors[j].0.seed.words.len()>=exp::packets(w.priors[j].0.visible.transcript.attempts).len()+n
}
pub proof fn remaining_capacity<V,P:PacketPort>(w:Evidence<V,P>,e:usize,c:usize,n:nat)
    requires initial_words(w,n),ensures rep::word_check(w.view(e,c),n),
{
    let after=|i:Initial<V,P::State>|signature::<V,P>(e,c,i,w.strict);let raw=pushforward(w.priors,after);
    let fail=|k:Signature<V,P::State>|if k.sized(n){0nat}else{1nat};let f=|i:Initial<V,P::State>|fail(after(i));
    assert forall|j:int|0<=j<w.priors.len() && (#[trigger]w.priors[j]).1>0 implies f(w.priors[j].0)==0 by{
        let i=w.priors[j].0;let packets=exp::packets(i.visible.transcript.attempts);
        if i.visible.handoff && n>0{
            assert(i.seed.words.len()>=packets.len()+n);pc::word_clock(P::game(),i.seed,packets);
            assert(rebuilt::<V,P>(e,c,i).start.2.words.len()>=n);
        }
    }
    rows::empty_event(w.priors,f);weighted_push(w.priors,after,fail);
    if w.merge{compact_law(raw);rows::integrate(raw,compact(raw),fail);}
    let left=w.view(e,c).left;rows::empty_event(left,fail);
    assert(expectation(left,fail)==0);
}
pub open spec fn bound_initial<V,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(w:Evidence<V,P>,xs:Law<O::Entropy>)->bool{
    &&& recorded::<V,F,P,R,O>(xs,w.runs,w.documents)
    &&& rows::histogram(w.priors,pushforward(xs,|x:O::Entropy|input::<V,F,P,R,O>(x)))
}
pub proof fn final_histogram<V,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(w:Evidence<V,P>,xs:Law<O::Entropy>)
    requires bound_initial::<V,F,P,R,O>(w,xs),
    ensures actual::captures::<V,F,P,R,Derived<O>>(xs,w.runs),
        rows::histogram(pushforward(actual::records(xs,w.runs),|r:Record<V,P::State>|rep::acquired(r,|h:Seq<V>|R::handoff(h),w.strict)),
            w.view(R::config().e,R::config().c).left),
{
    let rs=w.runs;let ds=w.documents;let records=actual::records(xs,rs);let e=R::config().e;let c=R::config().c;
    let before=|x:O::Entropy|input::<V,F,P,R,O>(x);let after=|i:Initial<V,P::State>|signature::<V,P>(e,c,i,w.strict);
    let src=|r:Record<V,P::State>|rep::acquired(r,|h:Seq<V>|R::handoff(h),w.strict);
    restore_capture::<V,F,P,R,O>(xs,rs,ds);
    let observed=pushforward(records,src);let initial_rows=pushforward(xs,before);
    let replayed=pushforward(initial_rows,after);let supplied=pushforward(w.priors,after);
    mapped(records,src);mapped(xs,before);mapped(initial_rows,after);
    assert(observed =~= replayed) by{
        assert forall|i:int|0<=i<xs.len() implies #[trigger]observed[i]==replayed[i] by{
            let r=rs[i];let d=ds[i];let x=xs[i].0;
            assert(d.encodes::<V,O::Codec>(seq::visible(&r.record()),r.row().start.0,R::handoff(r.row().start.0)));
            assert(exp::public_row::<V,O::Codec>(d)==O::public(x));assert(rebuilt::<V,P>(e,c,before(x))==r.row());
            assert((before(x)).visible.transcript==records[i].0.history);
        }
    }
    histogram_map(w.priors,initial_rows,after);
    if w.merge{compact_law(supplied);}
    let lhs=w.view(e,c).left;
    assert forall|k:Signature<V,P::State>|#[trigger]rows::atom(observed,k)==#[trigger]rows::atom(lhs,k) by{
        assert(rows::atom(supplied,k)==rows::atom(replayed,k));if w.merge{assert(rows::atom(supplied,k)==rows::atom(compact(supplied),k));}
    }
}
pub open spec fn sufficient<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(
    w:Evidence<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<O::Entropy>,budget:nat)->bool{
    let v=w.view(R::config().e,R::config().c);let from_device=|t:End<S,V>|rep::measured(t,p,s,w.decode,w.reason,w.strict);
    let x=copies(v.left,w.scale);let y=copies(w.right,w.scale);let n=1+O::limit() as nat;let h=Seq::empty();
    &&& p.handoff==(|hist:Seq<V>|R::handoff(hist)) && bound_initial::<V,F,P,R,O>(w,xs)
    &&& rows::histogram(pushforward(p.actual(own),|t:End<S,V>|rep::endpoint(from_device(t))),pushforward(w.right,|k:Signature<V,P::State>|rep::endpoint(k)))
    &&& forall|i:int|0<=i<w.right.len() && (#[trigger]w.right[i]).1>0 ==>
        w.right[i].0==rep::decoded(rep::endpoint(w.right[i].0),p.handoff,w.decode,w.reason)
    &&& w.scale>0 && rep::linked(w.plan) && w.plan.valid(h,n,x,y)
    &&& (w.plan.loss(h,n,x,y,true)+w.plan.loss(h,n,x,y,false))*weight(fair(s.h.bits()))<=w.scale*budget
}
pub proof fn represented<S,V,I,M,U,A,B,F,P:PacketPort,R:Gate<V,F>,O:Source<V,F,P,R>>(
    w:Evidence<V,P>,p:Prefix<S,V,I>,own:Own<S,I,V>,s:Side<S,V,M,U,A,B,F,P::State>,xs:Law<O::Entropy>,budget:nat)
    requires sufficient::<S,V,I,M,U,A,B,F,P,R,O>(w,p,own,s,xs,budget),
    ensures rep::sufficient::<S,V,I,M,U,A,B,F,P,R,Derived<O>>(w.view(R::config().e,R::config().c),p,own,s,xs,budget),
{
    final_histogram::<V,F,P,R,O>(w,xs);
    assert((|r:Record<V,P::State>|rep::acquired(r,|h:Seq<V>|R::handoff(h),w.strict)) =~= (|r:Record<V,P::State>|rep::acquired(r,p.handoff,w.strict)));
}
// Matching the two one-dimensional marginals does not match the joint law.
pub proof fn crossed<A,B>(a:A,b:A,x:B,y:B) requires a!=b,x!=y,
    ensures ({
        let u=seq![((a,x),1nat),((b,y),1nat)];let v=seq![((a,y),1nat),((b,x),1nat)];
        let first=|p:(A,B)|p.0;let second=|p:(A,B)|p.1;
        &&& rows::histogram(pushforward(u,first),pushforward(v,first))
        &&& rows::histogram(pushforward(u,second),pushforward(v,second))
        &&& !rows::histogram(u,v)
    }),
{
    let u=seq![((a,x),1nat),((b,y),1nat)];let v=seq![((a,y),1nat),((b,x),1nat)];
    let first=|p:(A,B)|p.0;let second=|p:(A,B)|p.1;
    mapped(u,first);mapped(v,first);mapped(u,second);mapped(v,second);
    assert(pushforward(u,first) =~= pushforward(v,first));
    let one=Seq::<(B,nat)>::empty().push((x,1nat));let two=Seq::<(B,nat)>::empty().push((y,1nat));
    let l=pushforward(u,second);let r=pushforward(v,second);
    assert(l =~= one.push((y,1nat)));assert(r =~= two.push((x,1nat)));
    assert forall|k:B|#[trigger]rows::atom(l,k)==#[trigger]rows::atom(r,k) by{
        pushed(Seq::empty(),(x,1nat),k);pushed(Seq::empty(),(y,1nat),k);pushed(one,(y,1nat),k);pushed(two,(x,1nat),k);
    }
    let ul=Seq::<((A,B),nat)>::empty().push(((a,x),1nat));let vl=Seq::<((A,B),nat)>::empty().push(((a,y),1nat));
    assert(u =~= ul.push(((b,y),1nat)));assert(v =~= vl.push(((b,x),1nat)));
    pushed(Seq::empty(),((a,x),1nat),(a,x));pushed(Seq::empty(),((a,y),1nat),(a,x));
    pushed(ul,((b,y),1nat),(a,x));pushed(vl,((b,x),1nat),(a,x));
    assert(rows::atom(u,(a,x))!=rows::atom(v,(a,x)));
}
pub proof fn closed_merge<V,P:PacketPort>(e:usize,c:usize,i:Initial<V,P::State>,j:Initial<V,P::State>)
    requires i.visible==j.visible,!i.visible.handoff,
    ensures ({
        let law=seq![(i,2nat),(j,3nat),(i,0nat)];
        let sig=signature::<V,P>(e,c,i,false);
        &&& signature::<V,P>(e,c,j,false)==sig
        &&& table::<V,P>(e,c,law,false,true)==seq![(sig,5nat)]
    }),
{
    let sig=signature::<V,P>(e,c,i,false);let law=seq![(i,2nat),(j,3nat),(i,0nat)];
    let after=|k:Initial<V,P::State>|signature::<V,P>(e,c,k,false);
    let out=pushforward(law,after);mapped(law,after);
    let one=seq![(sig,2nat)];let two=one.push((sig,3nat));
    assert(out =~= two.push((sig,0nat)));assert(out.drop_last() =~= two);assert(two.drop_last() =~= one);
    assert(one.drop_last().len()==0);assert(one.last()==(sig,2nat));
    reveal_with_fuel(compact,4);reveal_with_fuel(add_row,3);
    assert(compact(one) =~= one);assert(compact(two) =~= seq![(sig,5nat)]);
}

}
}
