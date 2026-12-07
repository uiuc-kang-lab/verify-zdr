//! Provision row handles only until the first exhausted draw.
use vstd::prelude::*;
use roster::{noise,product::rows,stopped,workers as w};
use crate::{decoding,delayed::Parked,exhaustion as e,factor,hybrid as h,joint_law as l,stops as f,tester};
verus! {
pub open spec fn prefix(ws:w::Workers,t:f::Tape,i:nat)->w::Rows decreases ws.len()-i{
    if i>=ws.len() || i>=t.len(){seq![]}else{
        let p=ws[i as int].law;let(x,y)=t[i as int];
        if l::first(l::bound(p),x).is_none(){seq![]}
        else if l::first(rows::width(p),y).is_none(){seq![]}
        else{seq![decoding::pick(p,x,y)]+prefix(ws,t,i+1)}
    }
}
pub proof fn picked(ws:w::Workers,t:f::Tape,i:nat)
    ensures i+prefix(ws,t,i).len()<=ws.len() || i>ws.len(),
        prefix(ws,t,i).len()>0 ==> i+prefix(ws,t,i).len()<=t.len(),
        forall|j:int|0<=j<prefix(ws,t,i).len() ==> (#[trigger] prefix(ws,t,i)[j]==decoding::pick(ws[i as int+j].law,t[i as int+j].0,t[i as int+j].1)
            && f::pass(ws[i as int+j].law,t[i as int+j].0,t[i as int+j].1)),
        ({let at=(i+prefix(ws,t,i).len()) as int; at<ws.len() && at<t.len() ==> !f::pass(ws[at].law,t[at].0,t[at].1)}),
        e::passed(ws,t,i)==(i+prefix(ws,t,i).len()>=ws.len()),
    decreases ws.len()-i,
{
    reveal_with_fuel(prefix,2);reveal_with_fuel(e::passed,2);
    let v=prefix(ws,t,i);
    if i<ws.len() && i<t.len() && f::pass(ws[i as int].law,t[i as int].0,t[i as int].1){picked(ws,t,i+1);}
    assert forall|j:int|0<=j<v.len() implies {
        let p=ws[i as int+j].law;let(x,y)=t[i as int+j];f::pass(p,x,y) && #[trigger] v[j]==decoding::pick(p,x,y)
    } by {
        assert(i<ws.len() && i<t.len());
        let p=ws[i as int].law;let(x,y)=t[i as int];assert(f::pass(p,x,y));
        let r=prefix(ws,t,i+1);assert(v==seq![decoding::pick(p,x,y)]+r);
        if j>0{assert(v[j]==r[j-1]);picked(ws,t,i+1);assert(r[j-1]==decoding::pick(ws[i as int+j].law,t[i as int+j].0,t[i as int+j].1));}
        else{assert(j==0 && v[j]==decoding::pick(p,x,y));}
    }
    if i+v.len()<ws.len() && i+v.len()<t.len(){
        let j=(i+v.len()) as int;
        assert(!f::pass(ws[j].law,t[j].0,t[j].1));
    }
    assert(e::passed(ws,t,i)==(i+v.len()>=ws.len()));
}
proof fn first_used(n:nat,x:f::Words,y:f::Words)
    requires e::same_used(n,x,y),ensures l::first(n,x)==l::first(n,y),decreases x.len(),
{
    e::counts(n,x);
    if x.len()>0{
        let count=e::used(n,x);assert(count>0);assert(x[0]==x.take(count as int)[0]);assert(y[0]==y.take(count as int)[0]);
        if x[0]>=n{let a=x.skip(1);let b=y.skip(1);let m=e::used(n,a);
            assert(a.take(m as int) =~= x.take(count as int).skip(1));assert(b.take(m as int) =~= y.take(count as int).skip(1));
            first_used(n,a,b);
        }
    }
}
pub proof fn unread(ws:w::Workers,t:f::Tape,other:f::Tape,i:nat)
    requires e::agrees(ws,t,other,i),ensures prefix(ws,t,i)==prefix(ws,other,i),decreases ws.len()-i,
{
    if i<ws.len() && i<t.len(){
        let p=ws[i as int].law;let(x,y)=t[i as int];let(a,b)=other[i as int];first_used(l::bound(p),x,a);
        if l::first(l::bound(p),x).is_some(){first_used(rows::width(p),y,b);
            if l::first(rows::width(p),y).is_some(){unread(ws,t,other,i+1);}
        }
    }
}
proof fn decoding_at(ws:w::Workers,t:f::Tape)
    requires t.len()==ws.len(),
    ensures decoding::selected(ws,t).len()==ws.len(),
        forall|i:int|0<=i<ws.len() ==> #[trigger] decoding::selected(ws,t)[i]==decoding::pick(ws[i].law,t[i].0,t[i].1),
    decreases ws.len(),
{
    if ws.len()>0{
        decoding_at(ws.drop_last(),t.drop_last());
        assert forall|i:int|0<=i<ws.len() implies #[trigger] decoding::selected(ws,t)[i]==decoding::pick(ws[i].law,t[i].0,t[i].1) by{
            if i<ws.len()-1{assert(ws.drop_last()[i]==ws[i] && t.drop_last()[i]==t[i]);}
        }
    }
}
pub proof fn success(ws:w::Workers,t:f::Tape)
    requires ws.len()==t.len(),e::passed(ws,t,0),ensures prefix(ws,t,0)==decoding::selected(ws,t),
{picked(ws,t,0);decoding_at(ws,t);assert(prefix(ws,t,0) =~= decoding::selected(ws,t));}
pub open spec fn inert()->Parked{Parked{history:stopped::History{offer:None,first:None,second:None},keys:None}}
pub open spec fn bank<N:noise::Primitives>(s:h::Roster,t:f::Tape)->Seq<Parked>{
    let v=prefix(h::laws(s),t,0);
    Seq::new(s.len(),|i:int|if i<v.len(){tester::channel::<N>(s[i],v[i],false).state}else{inert()})
}
proof fn channels_at<N:noise::Primitives>(s:h::Roster,v:w::Rows)
    requires s.len()==v.len(),
    ensures h::channels::<N>(s,v,false).len()==s.len(),forall|i:int|0<=i<s.len() ==> #[trigger] h::channels::<N>(s,v,false)[i]==tester::channel::<N>(s[i],v[i],false),
    decreases s.len(),
{
    if s.len()>0{
        channels_at::<N>(s.drop_last(),v.drop_last());
        assert forall|i:int|0<=i<s.len() implies #[trigger] h::channels::<N>(s,v,false)[i]==tester::channel::<N>(s[i],v[i],false) by{
            if i<s.len()-1{assert(v.drop_last()[i]==v[i] && s.drop_last()[i]==s[i]);}
        }
    }
}
pub proof fn missing<N:noise::Primitives>(s:h::Roster,t:f::Tape,j:int)
    requires prefix(h::laws(s),t,0).len()<=j<s.len(),
    ensures bank::<N>(s,t)[j]==inert(),bank::<N>(s,t)[j].keys.is_none(),bank::<N>(s,t)[j].history.offer.is_none(),
{}
pub proof fn width(s:h::Roster)
    ensures h::laws(s).len()==s.len(),decreases s.len(),
{if s.len()>0{width(s.drop_last());}}
pub proof fn installed<N:noise::Primitives>(s:h::Roster,t:f::Tape)
    requires t.len()==s.len(),e::passed(h::laws(s),t,0),
    ensures bank::<N>(s,t)==crate::ideal_sender::retained_epochs(h::channels::<N>(s,decoding::selected(h::laws(s),t),false)),
{
    let ws=h::laws(s);width(s);success(ws,t);picked(ws,t,0);
    let v=prefix(ws,t,0);channels_at::<N>(s,v);
    assert(bank::<N>(s,t) =~= crate::ideal_sender::retained_epochs(h::channels::<N>(s,v,false)));
}
// Native arbitrary-width coordinates are retained in the protected bank. They
// are borrowed from their own first accepted words, never exposed to the host.
pub struct Bank<'a>{entries:Vec<factor::Pick<'a>>}
impl<'a> Bank<'a>{
    pub closed spec fn entries(&self)->Seq<factor::Pick<'a>>{self.entries@}
}
pub open spec fn represents(b:Seq<factor::Pick>,ws:w::Workers,v:w::Rows)->bool{
    b.len()==v.len() && b.len()<=ws.len() && forall|j:int|0<=j<b.len() ==> {
        let k=#[trigger] b[j];v[j]==k.context as nat*rows::width(ws[j].law)+crate::wide::value(k.coordinate@)
    }
}
pub fn prepare<'a>(inputs:&'a [e::Input],Ghost(ws):Ghost<w::Workers>,Ghost(t):Ghost<f::Tape>)->(out:Bank<'a>)
    requires e::valid(ws,t,inputs@),
    ensures represents(out.entries(),ws,prefix(ws,t,0)),
{
    let mut entries=Vec::new();let mut i=0usize;
    proof{picked(ws,t,0);}
    while i<inputs.len()
        invariant i<=inputs.len(),e::valid(ws,t,inputs@),i<=prefix(ws,t,0).len(),i==entries.len(),
            represents(entries@,ws,prefix(ws,t,0).take(i as int)),
        decreases inputs.len()-i,
    {
        let input=&inputs[i];let ghost p=ws[i as int].law;let ghost v=prefix(ws,t,0);
        proof{assert(e::valid(ws,t,inputs@));assert(inputs@[i as int]==*input);picked(ws,t,0);}
        let Some(k)=decoding::physical(input,Ghost(p)) else{
            proof{if i<v.len(){assert(v[i as int]==decoding::pick(p,t[i as int].0,t[i as int].1));assert(f::pass(p,t[i as int].0,t[i as int].1));}assert(i==v.len());assert(v.take(i as int) =~= v);}
            return Bank{entries};
        };
        proof{assert(i<v.len());assert(v[i as int]==decoding::pick(p,t[i as int].0,t[i as int].1));}
        let ghost old=entries@;entries.push(k);
        proof{
            assert forall|j:int|0<=j<entries.len() implies {
                let q=#[trigger] entries@[j];v.take(i as int+1)[j]==q.context as nat*rows::width(ws[j].law)+crate::wide::value(q.coordinate@)
            } by{if j<i{assert(old[j]==entries@[j] && v.take(i as int)[j]==v[j]);}}
        }
        i+=1;
    }
    proof{picked(ws,t,0);assert(prefix(ws,t,0).take(i as int) =~= prefix(ws,t,0));}
    Bank{entries}
}
}
